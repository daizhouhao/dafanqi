/**
 * 翻棋 · 单文件后端   |   浏览器 / Node.js 20+   |   无 npm 依赖
 *
 * 浏览器以普通 script 加载，使用全局 Fanqi。Node 使用 const Fanqi = require('./fanqi.js')。
 * const g = Fanqi.createGame()
 * g.state()                             // 随时获取独立快照
 * g.play({type:'flip',to:[0,0]})         // 红方首翻。返回行动后的快照
 * const ai = await g.computerMove({ms:1200}) // 当前方自动走一步。返回 {analysis, state}
 * const hint = await g.analyze({ms:500}) // 只分析，不行棋。hint.move 可直接交给 play
 * g.undo(2)                              // 撤回两手（默认一手），返回快照
 * g.reset()                              // 重开。g.history() 返回已走棋谱
 *
 * 棋盘 board[行][列]，从左上 [0,0] 到右下 [7,8]。空格 null，暗子 '?'，明子为汉字。
 * turn 为 'red' 或 'blue'。Fanqi.pieces[汉字] 提供 color、rank、count。
 * state().legalMoves 与 g.legalMoves() 都列出全部合法操作。翻棋 from 为 null。
 * {type:'move'|'capture',from:[行,列],to:[行,列]}。炮吃子必落在目标格。
 * state().mandatoryFlip 表示只能翻棋。remaining 含暗子，hidden 是未翻棋子库存。
 * status 为 'playing'|'won'|'draw'。终局 winner 为胜方或 null，reason 为
 * 'elimination'（吃光）、'no_moves'（无棋可动且无暗子）、'perpetual_chase'（长抓负）、
 * 'threefold'（三次重复和棋）。最近两个循环内，只有一方每手都新造出合法吃子威胁时，
 * 该方负。现成的吃子机会、单纯跟走或防守不算新威胁。
 * 同一局面的判据是相同棋盘和相同行棋方，不区分同名棋子的个体。
 * 每次翻棋从未翻库存中按数量无放回抽取，首翻限红。悔棋后该次抽取作废。
 * 人和电脑共用同一套规则，没有暗子位置表。双方都可以主动翻棋。
 *
 * g.analyzeSync({ms}) 为阻塞版。异步版在独立 Worker 中计算。
 * 分析结果 {move, exact, utility, score, depth, nodes, elapsedMs, revision}。
 * 内嵌算法对 ≤4 枚（含暗子）调用残局求解。它以三次重复均和棋为前提，
 * 深层估值与证明只供选招参考，不作为长抓规则下的确定结论。
 * method='repetition' 表示当前一步已按实战规则算出重复终局，utility 为该步结果。
 * method='chaseAvoidance' 表示为了避开立即长抓负而换招。
 * method='endgame' 与 'search' 分别使用原残局表与限时搜索。score 为参考估值，
 * 不代表胜率或必胜。exact 只用于已确定的最优结果，optimalMove 也涵盖唯一合法走法。
 * winWithin=1 表示一步获胜。proofNodes 与 cacheHits 是内嵌算法的运行统计。
 * nodes 在普通搜索中计搜索节点，在残局中计本次构造的表项槽位（可复用）。
 * ms 为思考预算，默认 1200，允许 1..30000。精确残局不截断，Worker 启动另计。
 * depth 为完成的搜索迭代层级，翻棋扩展与吃子延伸使各分支实际长度不同。
 * g.cancel() 取消异步分析，g.release() 同时释放线程，下次分析自动重建。
 * 重开、走棋、悔棋会自动取消。捕获 AbortError 即可。
 * g.play(move, expectedRevision) 可选传入版本号以拒绝过期操作，非法操作抛出异常。
 *
 * 复盘用 Fanqi.fromPosition({board, turn:'red', hidden:{'卒':1}}) 自定义局面，
 * 默认已完成首翻，从该局面重新累计重复次数。完整存档用 g.save() 和 Fanqi.load(data)。
 * 以下 API 和末尾的引擎源码同属本文件。内嵌 WebAssembly 与源码对应，运行无需编译。
 */
(function (root) {
  'use strict';
  const N = 72, DOWN = 15, names = Array.from('.将士象车马炮卒帅仕相俥馬砲兵?');
  const stock = [0, 1,2,2,2,2,2,5, 1,2,2,2,2,2,5, 0];
  const sides = ['red', 'blue'];
  const pieces = Object.freeze(Object.fromEntries(names.slice(1,15).map((name,i) =>
    [name, Object.freeze({color: sides[+(i>=7)], rank: i%7+1, count: stock[i+1]})])));
  const start = Uint8Array.from({length:N}, (_,i) =>
    i%9 !== 4 && (Math.floor(i/9)+i%9)%2 === 0 ? DOWN : 0);
  function check(ok, message) { if (!ok) throw new Error(message); }
  function copy(x) { return x == null ? x : JSON.parse(JSON.stringify(x)); }
  function coord(i) { return [Math.floor(i/9), i%9]; }
  function index(p) {
    check(Array.isArray(p) && p.length===2 && p.every(Number.isInteger) &&
      p[0]>=0 && p[0]<8 && p[1]>=0 && p[1]<9, '坐标超出棋盘');
    return 9*p[0]+p[1];
  }
  function counts(bag) {
    return Object.fromEntries(names.slice(1,15).map((name,i)=>[name,bag[i+1]]));
  }
  function draw(bag, first) {
    // 拒绝采样避免取余偏差。随机抽取只发生在执行翻棋时。
    const total=bag.slice(1,first?8:15).reduce((a,b)=>a+b,0);
    check(total>0,'没有可翻的棋子');
    const a=new Uint32Array(1), top=Math.floor(4294967296/total)*total;
    do { root.crypto.getRandomValues(a); } while(a[0]>=top);
    let r=a[0]%total;
    for(let i=1;i<=14;i++) if((r-=bag[i])<0) return i;
    throw new Error('库存异常');
  }
  function parsePosition(data) {
    if(data===undefined) return {b:start.slice(),bag:Uint8Array.from(stock),side:0,first:true};
    const {board,turn='red',hidden={},firstFlip=false}=data;
    check(Array.isArray(board) && board.length===8 &&
      Array.from(board).every(row=>Array.isArray(row)&&row.length===9),'棋盘必须为 8 行 9 列');
    check(sides.includes(turn) && typeof firstFlip==='boolean','行棋方或首翻标记无效');
    const b=new Uint8Array(N), bag=new Uint8Array(16), used=new Uint8Array(16);
    for(let i=0;i<N;i++){
      const p=board[Math.floor(i/9)][i%9], t=p===null?0:names.indexOf(p);
      check(p===null || t>0,'棋子应为汉字、? 或 null');
      b[i]=t; used[t]++;
    }
    check(hidden && typeof hidden==='object' && !Array.isArray(hidden),'暗子库存无效');
    for(const [name,n] of Object.entries(hidden)){
      const t=names.indexOf(name);
      check(t>0 && t<15 && Number.isInteger(n) && n>=0 && n<=stock[t],'暗子库存无效');
      bag[t]=n;
    }
    check(bag.reduce((x,y)=>x+y,0)===used[DOWN],'暗子库存与盘面不符');
    for(let i=1;i<=14;i++) check(used[i]+bag[i]<=stock[i],'棋子数量超过初始库存');
    check(b.some(Boolean),'棋盘不能全空');
    if(firstFlip) check(turn==='red' && b.every((t,i)=>t===start[i]),'首翻必须从初始棋盘开始');
    return {b,bag,side:sides.indexOf(turn),first:firstFlip};
  }
  function publicPosition(p) {
    const board=Array.from({length:8},(_,r)=>Array.from(p.b.slice(9*r,9*r+9),t=>t?names[t]:null));
    return {board,turn:sides[p.side],hidden:counts(p.bag),firstFlip:p.first};
  }

  // 状态只经固定长度的公开局面和可逆历史传给引擎，不把 JS 对象指针交给搜索器。
  let moduleCache, rules;
  function engineModule() {
    if (!moduleCache) {
      const bytes=Uint8Array.from(atob(WASM), c=>c.charCodeAt(0));
      moduleCache=new WebAssembly.Module(bytes);
    }
    return moduleCache;
  }
  function instantiate(mod) {
    return new WebAssembly.Instance(mod,{env:{now_ms:()=>performance.now()}}).exports;
  }
  function encode(p) {
    const s=new Uint8Array(91);
    s.set(p.b);s.set(p.bag,72);s[88]=p.side;s[90]=Number(p.first);
    return s;
  }
  function decodeMove(code,board) {
    const a=Math.floor(code/72), b=code%72;
    return {type:a===b?'flip':board[b]?'capture':'move',from:a===b?null:coord(a),to:coord(b)};
  }
  function generate(p) {
    if (!rules) rules=instantiate(engineModule());
    const base=rules.buffer(),mem=rules.memory.buffer;
    new Uint8Array(mem,base,91).set(encode(p));
    const n=rules.legal(base,base+128);
    return Array.from(new Int32Array(mem,base+128,n),c=>decodeMove(c,p.b));
  }
  function createsCaptureThreat(before, after, move) {
    // Compare the same attacking piece even when it has changed squares.
    // Include stationary cannons whose screen was moved by another piece.
    const previousCaptures=new Set(before.moves.filter(m=>m.type==='capture')
      .map(m=>index(m.from)*N+index(m.to)));
    const captures=generate({...after,side:before.side});
    const from=index(move.from), to=index(move.to);
    return captures.some(m=>{
      if(m.type!=='capture')return false;
      const attacker=index(m.from);
      return !previousCaptures.has((attacker===to?from:attacker)*N+index(m.to));
    });
  }
  // runSearch 与 instantiate 也在纯计算 Worker 内使用。单个同步实例永不并发访问。
  function runSearch(task,engine) {
    const t0=performance.now(), e=engine||instantiate(task.mod), s=e.buffer();
    const out=s+128;
    let h=s+1024;
    if(task.past.byteLength>7168) {
      if(!runSearch.history) runSearch.history=new WeakMap();
      if(!runSearch.history.has(e)) runSearch.history.set(e,e.memory.buffer.byteLength);
      h=runSearch.history.get(e);
      const extra=h+task.past.byteLength-e.memory.buffer.byteLength;
      if(extra>0) e.memory.grow(Math.ceil(extra/65536));
    }
    const mem=e.memory.buffer;
    new Uint8Array(mem,s,91).set(task.input);
    new Uint8Array(mem,h,task.past.length).set(task.past);
    const values=new Int32Array(mem,out,12);
    values.fill(0);
    const count=task.past.length/73;
    const code=task.exact ? e.solve(s,h,count,out) : e.search(s,task.ms,h,count,out);
    if(code<0) throw new Error('引擎找不到合法操作');
    return {code,value:values[0],nodes:values[1],depth:values[2],proof:values[5],
      extra:values[3],hits:values[4],proofNodes:values[6],endgameNodes:values[7],elapsedMs:Math.round(performance.now()-t0)};
  }
  // 同一盘棋复用计算线程和已求出的残局表。取消时终止正在计算的线程，
  // 不允许上一请求的结果跨过悔棋、读档或重开。空闲线程自动释放。
  function workerService(){
    const node=typeof process!=='undefined' && process.versions?.node && typeof require==='function';
    let worker=null, timer=null, ticket=null;
    const script=instantiate.toString()+'\n'+runSearch.toString()+'\n'+
      "let engine; function solve(t){ if(!engine)engine=instantiate(t.mod); return runSearch(t,engine); }\n"+
      (node ? "const port=require('node:worker_threads').parentPort; port.on('message',task=>port.postMessage(solve(task)))":
      "self.onmessage=e=>self.postMessage(solve(e.data))");
    function close(){
      clearTimeout(timer);
      if(worker){const old=worker;worker=null;old.terminate();}
    }
    function stop(){
      const x=ticket;ticket=null;close();
      if(x)x.reject(aborted());
    }
    function open(){
      let w;
      if(node) w=new (require('node:worker_threads').Worker)(script,{eval:true});
      else{
        const url=URL.createObjectURL(new Blob([script],{type:'text/javascript'}));
        try{ w=new Worker(url); }finally{ URL.revokeObjectURL(url); }
      }
      worker=w;
      function done(raw){
        if(w!==worker||!ticket)return;
        const x=ticket;ticket=null;
        timer=setTimeout(close,90000);
        if(node){timer.unref();w.unref();}
        x.resolve(raw);
      }
      function fail(error){
        if(w!==worker)return;
        const x=ticket;ticket=null;close();
        if(x)x.reject(error);
      }
      if(node){
        w.on('message',done);w.on('error',fail);
        w.on('exit',n=>fail(new Error('计算进程退出 '+n)));
      }else{
        w.onmessage=e=>done(e.data);
        w.onerror=e=>fail(new Error(e.message||'Worker 无法运行，可改用 analyzeSync'));
        w.onmessageerror=()=>fail(new Error('无法读取 Worker 返回的结果'));
      }
    }
    return {
      stop,
      start(task){
        if(ticket)stop();
        clearTimeout(timer);
        const promise=new Promise((resolve,reject)=>{
          try{
            if(!worker)open();
            ticket={resolve,reject};
            if(node)worker.ref();
            worker.postMessage(task);
          }catch(error){ticket=null;close();reject(error);}
        });
        return {promise,cancel:stop};
      }
    };
  }
  function aborted(){
    const e=new Error('分析已取消或局面已改变');e.name='AbortError';return e;
  }
  function makeGame(initial, replay=[]) {
    const positions=[], log=[];
    let revision=0, job=null,service=null;
    const current=()=>positions[positions.length-1];
    function repetition(p, history=positions) {
      p.times=1;
      let oldest=-1;
      for(let i=history.length-1;i>=p.start;i--){
        if(history[i].key!==p.key)continue;
        if(++p.times===3){oldest=i;break;}
      }
      if(oldest<0)return null;
      // Only the latest two cycles count. Captures and reveals reset the window,
      // so each turn in this interval is an ordinary move.
      const chasing=[true,true];
      for(let i=oldest;i<history.length;i++){
        const before=history[i];
        const after=i+1===history.length?p:history[i+1];
        if(chasing[before.side]&&!createsCaptureThreat(before,after,after.arrival)){
          chasing[before.side]=false;
          if(!chasing[1-before.side])break;
        }
      }
      return chasing[0]===chasing[1]
        ? {reason:'threefold',winner:null}
        : {reason:'perpetual_chase',winner:chasing[0]?'blue':'red'};
    }
    function append(p, move) {
      p.key=String.fromCharCode(...p.b,p.side);
      // 翻棋减少暗子数，吃子减少棋子总数，其前的局面不可能再出现。
      p.start=move?.type==='move'?current().start:positions.length;
      p.arrival=move;
      const repeated=repetition(p);
      p.remaining=p.bag.slice();
      for(const t of p.b) if(t && t!==DOWN) p.remaining[t]++;
      p.moves=generate(p);
      p.winner=p.reason=null;
      if(!p.remaining.slice(1,8).some(Boolean) || !p.remaining.slice(8,15).some(Boolean)) {
        p.winner=p.remaining.slice(1,8).some(Boolean)?'red':'blue';
        p.reason='elimination';
      } else if(!p.moves.length) {
        p.winner=sides[1-p.side];p.reason='no_moves';
      } else if(repeated) Object.assign(p,repeated);
      if(p.reason) p.moves=[];
      positions.push(p);
    }
    function state() {
      const p=current();
      return {...publicPosition(p), revision, ply:log.length, lastMove:copy(log.at(-1)??null),
        status:p.winner?'won':p.reason?'draw':'playing', winner:p.winner, reason:p.reason,
        remaining:counts(p.remaining), repetition:p.times, legalMoves:copy(p.moves),
        mandatoryFlip:p.moves.length>0 && p.moves.every(m=>m.type==='flip')};
    }
    function cancel() {
      if(job) { job.cancel(); job=null; }
    }
    function act(m,expected,recorded) {
      if(expected!==undefined && expected!==revision) throw aborted();
      const p=current();
      check(!p.reason,'本局已经结束');
      check(m && ['move','capture','flip'].includes(m.type),'未知操作类型');
      const b=index(m.to);
      if(m.type==='flip') check(m.from==null,'翻棋不需要起点');
      const a=m.type==='flip'?b:index(m.from);
      const action=p.moves.find(x=>x.type===m.type && index(x.to)===b && (!x.from||index(x.from)===a));
      check(action,'非法操作');
      const q={b:p.b.slice(),bag:p.bag.slice(),side:1-p.side,first:false};
      const entry={...action,player:sides[p.side],captured:null};
      if(a===b) {
        const t=recorded?names.indexOf(recorded.piece):draw(q.bag,p.first);
        check(t>0 && t<15 && q.bag[t]>0 && (!p.first || t<=7),'存档翻棋结果不合法');
        q.b[b]=t;q.bag[t]--;
      } else {
        if(p.b[b]) entry.captured=names[p.b[b]];
        q.b[b]=p.b[a];q.b[a]=0;
      }
      entry.piece=names[q.b[b]];
      if(recorded) check(recorded.piece===entry.piece && recorded.player===entry.player &&
        recorded.captured===entry.captured,'存档与走法不符');
      cancel();
      append(q,action);
      log.push(entry);revision++;
    }
    function taskFor(ms) {
      const p=current();
      check(!p.reason,'本局已经结束');
      check(Number.isInteger(ms) && ms>=1 && ms<=30000,'ms 应为 1 到 30000 的整数');
      const past=new Uint8Array(73*(log.length-p.start));
      for(let i=p.start;i<log.length;i++) {
        const offset=(i-p.start)*73;
        past.set(positions[i].b,offset);past[offset+72]=positions[i].side;
      }
      return {mod:engineModule(),input:encode(p),past,exact:p.b.filter(Boolean).length<=4,ms,revision};
    }
    function quietPosition(p, move) {
      const board=p.b.slice();
      const from=index(move.from),to=index(move.to);
      board[to]=board[from];
      board[from]=0;
      const side=1-p.side;
      return {b:board,bag:p.bag,side,first:false,start:p.start,arrival:move,
        key:String.fromCharCode(...board,side)};
    }
    function opponentCanCompleteChase(p, candidate) {
      if(candidate.outcome||candidate.move.type!=='move'||positions.length-p.start<7)return false;
      const after=quietPosition(p,candidate.move);
      after.moves=generate(after);
      const history=[...positions,after];
      return after.moves.some(reply=>reply.type==='move'
        && repetition(quietPosition(after,reply),history)?.winner===sides[after.side]);
    }
    function report(raw, task) {
      if(revision!==task.revision) throw aborted();
      const p=current(), move=decodeMove(raw.code,p.b);
      check(p.moves.some(m=>index(m.to)===index(move.to) && m.type===move.type &&
        (!m.from||index(m.from)===index(move.from))),'引擎返回了非法操作');
      const us=sides[p.side];
      const choices=p.moves.map(candidate=>({
        move:candidate,
        outcome:candidate.type==='move'&&positions.length-p.start>=8
          ? repetition(quietPosition(p,candidate)):null
      }));
      const preferred=choices.find(c=>c.move.type===move.type && index(c.move.to)===index(move.to)
        && (!c.move.from||index(c.move.from)===index(move.from)));
      const losing=c=>c.outcome?.winner===sides[1-p.side];
      const winning=choices.find(c=>c.outcome?.winner===us);
      let chosen=winning||preferred;
      if(!winning && (losing(preferred)||opponentCanCompleteChase(p,preferred))){
        chosen=choices.find(c=>c.outcome?.reason==='threefold')
          || choices.find(c=>c.move.type==='capture')
          || choices.find(c=>!losing(c)&&!opponentCanCompleteChase(p,c))
          || choices.find(c=>!losing(c))
          || preferred;
      }
      const outcome=chosen.outcome;
      const immediateWin=!!winning||(!outcome&&raw.proof===1&&chosen===preferred);
      const forcedLoss=choices.every(losing);
      const exact=immediateWin||forcedLoss||(!!outcome&&choices.length===1);
      const utility=outcome?outcome.winner===us?1:outcome.winner?-1:0:immediateWin?1:null;
      return {move:chosen.move,revision,exact,optimalMove:exact||p.moves.length===1,utility,
        method:outcome?'repetition':chosen!==preferred?'chaseAvoidance':task.exact?'endgame':'search',
        score:exact||chosen!==preferred?null:raw.value,depth:task.exact?null:raw.depth,
        winWithin:immediateWin?1:null, nodes:raw.nodes,elapsedMs:raw.elapsedMs,
        proofNodes:raw.proofNodes,endgameNodes:task.exact?raw.nodes:raw.endgameNodes,cacheHits:task.exact?null:raw.hits};
    }
    function play(action,expectedRevision) {
      act(action,expectedRevision,null);return state();
    }
    async function analyze({ms=1200}={}) {
      const task=taskFor(ms);
      cancel();
      if(!service) service=workerService();
      const currentJob=job=service.start(task);
      try {
        const raw=await currentJob.promise;
        if(job!==currentJob) throw aborted();
        return report(raw,task);
      } finally {if(job===currentJob) job=null;}
    }
    append(parsePosition(initial),null);
    for(const step of replay) act(step,undefined,step);
    return Object.freeze({
      state, play, analyze, cancel,
      release(){cancel();service?.stop();},
      legalMoves:()=>copy(current().moves),
      history:()=>copy(log),
      save:()=>({version:1,initial:publicPosition(positions[0]),moves:copy(log)}),
      undo(plies=1) {
        check(Number.isSafeInteger(plies) && plies>0,'撤回手数必须是正整数');
        cancel();
        const n=Math.min(log.length,plies);
        log.length-=n;positions.length-=n;revision++;return state();
      },
      reset() {
        cancel();service?.stop();positions.length=log.length=0;
        append(parsePosition(),null);revision++;return state();
      },
      analyzeSync({ms=1200}={}) {
        const task=taskFor(ms);
        cancel();
        return report(runSearch(task,rules),task);
      },
      async computerMove(options) {
        const analysis=await analyze(options);
        return {analysis,state:play(analysis.move,analysis.revision)};
      }
    });
  }

  // 计算模块由下方 C 源码编译。规则和搜索共用一套走法生成器。
  const WASM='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aiAHICpHIAggGkwgBSAaQQdHcnFxNgIAIANBtN7HhgBqIAcgK0cgCCAcTCAFIBxBB0dycXE2AgAgA0Gw3seGAGogByAsRyAIIB5MIAUgHkEHR3JxcTYCACADQazex4YAaiAHIC1HIAggIEwgBSAgQQdHcnFxNgIAIANBqN7HhgBqIAcgLkcgCCAiTCAFICJBB0dycXE2AgAgA0Gk3seGAGogByAvRyAIICRMIAUgJEEHR3JxcTYCACAHIARHIAggCkwgBSAKQQdHcnFxIQcMAgsgA0HU3seGAGogByAARyANcTYCACADQdDex4YAaiAHIAJHIA9xNgIAIANBzN7HhgBqIAcgBkcgEXE2AgAgA0HI3seGAGogByAmRyATcTYCACADQcTex4YAaiAHICdHIBVxNgIAIANBwN7HhgBqIAcgKEcgF3E2AgAgA0G83seGAGogByApRyAZcTYCACADQbjex4YAaiAHICpHIBtxNgIAIANBtN7HhgBqIAcgK0cgHXE2AgAgA0Gw3seGAGogByAsRyAfcTYCACADQazex4YAaiAHIC1HICFxNgIAIANBqN7HhgBqIAcgLkcgI3E2AgAgA0Gk3seGAGogByAvRyAlcTYCACAHIARHIAtxIQcMAQtBACEHIANB1N7HhgBqQQA2AgAgA0HM3seGAGpCADcCACADQcTex4YAakIANwIAIANBvN7HhgBqQgA3AgAgA0G03seGAGpCADcCACADQazex4YAakIANwIAIANBpN7HhgBqQgA3AgALIANB2N7HhgBqIAc2AgAgCUEEaiEJIANBwABqIgNBgAdHDQALQQBBAToAuOHFhgALC48IAQd/IAAgAWotAAAiBEECdCIFQeDWx4YAaiEGIARBBnRB4N3HhgBqIQcgBUGg18eGAGohCEEAIQUCQCABQQR0QcDhxYYAaiIJKAIAIgRBAEgNAEEAIQUCQCADDQAgACAEai0AAA0AIAJBADYCCCACIAQ2AgQgAiABNgIAQQEhBQsCQAJAIAgoAgBBBkcNAANAAkAgACAEai0AAEUNAANAIARBBHRBwOHFhgBqKAIAIgRBAEgNBSAAIARqLQAAIgpFDQALIApBAnQoAuDWx4YAQQEgBigCAGtGDQMMBAsgBEEEdEHA4cWGAGooAgAiBEF/Sg0ADAMLCyAHIAAgBGotAABBAnRqKAIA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';
  const api=Object.freeze({
    pieces, rows:8, cols:9,
    createGame:()=>makeGame(),
    fromPosition:data=>makeGame(data),
    load(data) {
      check(data?.version===1 && data.initial && Array.isArray(data.moves),'存档格式错误');
      return makeGame(data.initial,data.moves);
    }
  });
  if(typeof module==='object' && module.exports) module.exports=api;
  else root.Fanqi=api;
})(globalThis);

// 内嵌计算模块源码。无需外部文件。维护时可用以下命令导出、编译、回填。
// node -e "const f=require('fs');f.writeFileSync('engine.c',f.readFileSync('fanqi.js','utf8').split(/\r?\n/).filter(s=>s.startsWith('//|')).map(s=>s.slice(3)).join('\n'))"
// clang --target=wasm32 -O3 -mbulk-memory -ffreestanding -fno-builtin -nostdlib -c engine.c -o engine.o
// wasm-ld --no-entry --export=legal --export=solve --export=search --export=buffer --allow-undefined --strip-all -z stack-size=1048576 engine.o -o engine.wasm
// node -e "const f=require('fs');f.writeFileSync('fanqi.js',f.readFileSync('fanqi.js','utf8').replace(/const WASM='[^']+';/,\"const WASM='\"+f.readFileSync('engine.wasm').toString('base64')+\"';\"))"
// 反向求解时，已出现两次的局面在下次进入时作为和棋。每个可强制胜负的局面
// 都有严格递减的反推层数策略，能在再次经过同一局面前到达出口。剩余环路双方
// 都能保和，有限局面下终将三次重复。翻棋和吃子后不可能返回到原来这组状态。
// 每个普通移动都改变占据格的颜色奇偶和，并同时交换行棋方。四子残局用此不变量
// 和矩形的镜像缩小状态空间。有历史禁入局面时关闭相应的镜像复用。双暗子、双方
// 各有一枚明子时，分别求出能保证效用达到 1 和 1/2 的局面，交换玩家同理。
// 其余有至少两枚暗子的四子或更小残局，最多走一步就得翻棋。按库存加权求值，
// 所有分母都整除 4!，因此用 24 倍整数精确存储。
//|/* Fanqi: public-information search engine. 0 empty, 1..7 red,
//|   8..14 blue, 15 face-down. No random state and no concealed mapping.
//|   All public entry points use one serial worker. */
//|#ifdef __wasm__
//|#define API __attribute__((visibility("default")))
//|extern double now_ms(void);
//|#define MS() ((long long)now_ms())
//|static unsigned char heap[40*1024*1024];
//|static unsigned cursor;
//|static void *calloc(unsigned n,unsigned sz){
//|    unsigned start=cursor;
//|    cursor+=(n*sz+7)&~7u;
//|    if(cursor>sizeof(heap))__builtin_trap();
//|    for(unsigned i=start;i<cursor;i++)heap[i]=0;
//|    return heap+start;
//|}
//|#define free(ptr) ((void)(ptr))
//|void *memcpy(void *dst,const void *src,unsigned n){
//|    for(unsigned i=0;i<n;i++)((unsigned char*)dst)[i]=((const unsigned char*)src)[i];
//|    return dst;
//|}
//|void *memset(void *dst,int c,unsigned n){
//|    for(unsigned i=0;i<n;i++)((unsigned char*)dst)[i]=c;
//|    return dst;
//|}
//|static int io[2048];
//|API int *buffer(void){return io;}
//|#define RESET() (cursor=0)
//|#else
//|#define RESET() ((void)0)
//|#endif
//|#ifdef _WIN32
//|#define API __declspec(dllexport)
//|extern void *calloc(unsigned long long, unsigned long long);
//|extern void free(void *);
//|extern long clock(void);
//|#define MS() ((long long)clock())
//|int DllMain(void *dll, unsigned reason, void *arg) {return 1;}
//|#elif !defined(__wasm__)
//|#include <stdlib.h>
//|#include <time.h>
//|#define API
//|#define MS() ((long long)(1000.0 * clock() / CLOCKS_PER_SEC))
//|#endif
//|
//|typedef unsigned char U;
//|typedef unsigned long long Key;
//|enum { N=72, DOWN=15, MAXMOVES=160, MATE=30000, INF=32000 };
//|typedef struct { U b[N], bag[16], side, quiet, first; } Pos;
//|typedef struct { int a,b,order; } Move;
//|static int side[16], rank[16], eats[16][16], next[N][4], dist[N][N], center[N];
//|static Key z[N][16], zb[16][6];
//|static Key seed=7208866;
//|static Key randkey(void) {
//|    seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;
//|}
//|static int iabs(int x){return x<0?-x:x;}
//|static int min(int a,int b){return a<b?a:b;}
//|static int max(int a,int b){return a>b?a:b;}
//|static void init(void){
//|    static int done;
//|    if(done)return;
//|    for(int i=0;i<N;i++){
//|        int r=i/9,c=i%9;
//|        next[i][0]=r?i-9:-1; next[i][1]=r<7?i+9:-1;
//|        next[i][2]=c?i-1:-1; next[i][3]=c<8?i+1:-1;
//|        center[i]=14-iabs(7-2*r)-2*iabs(4-c);
//|        for(int j=0;j<N;j++)dist[i][j]=iabs(r-j/9)+iabs(c-j%9);
//|        for(int j=1;j<=DOWN;j++)z[i][j]=randkey();
//|    }
//|    side[0]=side[15]=2;
//|    for(int i=1;i<=14;i++){
//|        side[i]=(i-1)/7;rank[i]=1+(i-1)%7;
//|        for(int j=0;j<6;j++)zb[i][j]=randkey();
//|    }
//|    for(int i=1;i<=14;i++)for(int j=1;j<=14;j++){
//|        int a=rank[i],b=rank[j];
//|        eats[i][j]=side[i]!=side[j]&&a!=6&&
//|            (a==7?(b==1||b==7):(a<=b&&!(a==1&&b==7)));
//|    }
//|    done=1;
//|}
//|static Pos readpos(const U *s){
//|    Pos p={0};
//|    for(int i=0;i<N;i++)p.b[i]=s[i];
//|    for(int i=1;i<=14;i++)p.bag[i]=s[N+i];
//|    p.side=s[88];p.quiet=0;p.first=s[90];
//|    return p;
//|}
//|/* a==b encodes a flip. A cannon may only land on the second
//|   occupied square along a ray, and only if it is an exposed enemy. */
//|static int piece_moves(const U *b,int a,Move *m,int caps){
//|    int t=b[a],n=0;
//|    for(int d=0;d<4;d++){
//|        int j=next[a][d];
//|        if(j<0)continue;
//|        if(!caps&&!b[j])m[n++]=(Move){a,j,0};
//|        if(rank[t]==6){
//|            while(j>=0&&!b[j])j=next[j][d];
//|            if(j<0)continue;
//|            j=next[j][d];
//|            while(j>=0&&!b[j])j=next[j][d];
//|            if(j>=0&&side[b[j]]==1-side[t])m[n++]=(Move){a,j,0};
//|        }else if(eats[t][b[j]])m[n++]=(Move){a,j,0};
//|    }
//|    return n;
//|}
//|static int generate(const Pos *p,Move *m,int flips,int caps){
//|    int n=0;
//|    for(int a=0;a<N;a++){
//|        if(side[p->b[a]]==p->side)n+=piece_moves(p->b,a,m+n,caps);
//|        else if(flips&&p->b[a]==DOWN)m[n++]=(Move){a,a,0};
//|    }
//|    return n;
//|}
//|static Pos after(const Pos *p,Move m,int t){
//|    Pos q=*p; q.side^=1;q.first=0;
//|    if(m.a==m.b){q.b[m.a]=t;q.bag[t]--;q.quiet=0;}
//|    else{
//|        q.quiet=q.b[m.b]?0:p->quiet+1;
//|        q.b[m.b]=q.b[m.a];q.b[m.a]=0;
//|    }
//|    return q;
//|}
//|static int total(const Pos *p,int *mask,int *hidden){
//|    int n=0; *mask=*hidden=0;
//|    for(int i=0;i<N;i++){
//|        int t=p->b[i];
//|        if(t==DOWN)(*hidden)++;
//|        else if(t)*mask|=1<<side[t];
//|        n+=!!t;
//|    }
//|    if(*hidden)for(int i=1;i<=14;i++)if(p->bag[i])*mask|=1<<side[i];
//|    return n;
//|}
//|/* Past entries are 72 public squares followed by the side to move.
//|   Only the reversible suffix is relevant. The current state is NOT
//|   included by the caller. A flip or capture starts a fresh class. */
//|static const U *past;
//|static int past_len;
//|static int same(const U *a,const U *b){
//|    for(int i=0;i<N;i++)if(a[i]!=b[i])return 0;
//|    return 1;
//|}
//|static int occurrences(const Pos *p){
//|    int cnt=0;
//|    for(int i=past_len-1;i>=0;i--){
//|        const U *r=past+i*73;
//|        if(p->side==r[N]&&same(p->b,r))cnt++;
//|    }
//|    return cnt;
//|}
//|static int root_n,root_h;
//|static Pos root;
//|static void setup(const Pos *p,const U *history,int count){
//|    int mask;
//|    root=*p;
//|    root_n=total(p,&mask,&root_h);
//|    past=history;past_len=count;
//|
//|}
//|API int legal(const U *s,int *out){
//|    init();Pos p=readpos(s); Move m[MAXMOVES];
//|    int n=generate(&p,m,1,0);
//|    for(int i=0;i<n;i++)out[i]=m[i].a*N+m[i].b;
//|    return n;
//|}
//|
//|/* Exact small endings. Each material class (plus one optional fixed
//|   covered square) is a graph. A flip with one piece in the bag and
//|   a capture are exits to classes that can be solved first.
//|   Duplicates are labelled internally, which leaves minimax unchanged. */
//|typedef struct Table {
//|    int key,pin,k,types[4];
//|    short *v;
//|    struct Table *link;
//|} Table;
//|static Table *tables;
//|static int visits;
//|static int signum(int x){return (x>0)-(x<0);}
//|static int lookup(const Pos *p);
//|/* A position seen twice already is a draw sink on its next entry.
//|   Mark every labelling of identical men. Later flips/captures strictly
//|   change (piece count, covered count), so other tables start fresh. */
//|static void block(Table *t,const U *b,int turn){
//|    int x[3]={0},k=t->k;
//|    if(t->pin>=0&&b[t->pin]!=DOWN)return;
//|    for(int i=0;i<k;i++){
//|        int j=0;
//|        for(;j<N;j++)if(b[j]==t->types[i]&&(!i||j!=x[0])&&(i<2||j!=x[1]))break;
//|        if(j==N)return;
//|        x[i]=j;
//|    }
//|    int idx=turn+2*x[0]+144*x[1]+10368*x[2];
//|    t->v[idx]=32767;
//|    if(k==3&&t->types[0]==t->types[1]&&t->types[1]==t->types[2]){
//|        for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)
//|            t->v[turn+2*x[i]+144*x[j]+10368*x[3-i-j]]=32767;
//|        return;
//|    }
//|    for(int i=0;i<k-1;i++)if(t->types[i]==t->types[i+1]){
//|        int shift=i?144:2;
//|        t->v[idx+(x[i]-x[i+1])*71*shift]=32767;
//|    }
//|}
//|static void bans(Table *t){
//|    if(t->k+(t->pin>=0)!=root_n||(t->pin>=0)!=root_h)return;
//|    if(occurrences(&root))block(t,root.b,root.side);
//|    for(int i=0;i<past_len;i++)for(int j=0;j<i;j++){
//|        const U *a=past+73*i,*b=past+73*j;
//|        if(a[N]==b[N]&&same(a,b)){block(t,a,a[N]);break;}
//|    }
//|}
//|/* Four exposed pieces: one bit of parity fixes the side to move.
//|   With no previous draw sinks, reflect the rectangle about both axes.
//|   The first labelled man is then in a 4x5 corner. A board on the
//|   centre file has an orbit half the usual size. Propagate counts
//|   weighted by orbit size so that its duplicate edges are counted once.
//|   Without symmetry, previous twice-seen boards are exact draw sinks. */
//|enum { CUBE=72*72*72, DENSE=72*CUBE, FULL_WORDS=DENSE/32, CENTER_FILE=4,
//|       DRAW_SINK=25, FIRST_SOLVED=26 };
//|static U four[DENSE], mirror[4][N], deg[N], line[N][N][N];
//|static signed char column[N];
//|static unsigned front[2][FULL_WORDS];
//|static long long limit4;
//|static int abort4;
//|static inline int table_expired(void){
//|    if(limit4&&(abort4||MS()>=limit4))abort4=1;
//|    return abort4;
//|}
//|static int four_id=-1, parity, symmetric, fready, full_layers, fresh_nodes;
//|static void geometry(void){
//|    if(fready)return;
//|    for(int a=0;a<N;a++){
//|        int r=a/9,c=a%9;
//|        column[a]=signum(c-4);
//|        deg[a]=(r!=0)+(r!=7)+(c!=0)+(c!=8);
//|        mirror[0][a]=a;mirror[1][a]=r*9+8-c;
//|        mirror[2][a]=63-9*r+c;mirror[3][a]=71-a;
//|        for(int b=0;b<N;b++){
//|            if(a==b||(r!=b/9&&c!=b%9))continue;
//|            int step=(b-a)/dist[a][b];
//|            for(int j=a+step;j!=b;j+=step)line[a][b][j]=1;
//|        }
//|    }
//|    fready=1;
//|}
//|static inline int vertical(int a,int b,int c,int d){
//|    return column[a]*8+column[b]*4+column[c]*2+column[d];
//|}
//|static inline int pack4(int a,int b,int c,int d){return ((a*N+b)*N+c)*N+d;}
//|static inline int index4(int a,int b,int c,int d){
//|    if(!symmetric)return pack4(a,b,c,d);
//|    int flipX=column[a]?column[a]>0:vertical(a,b,c,d)>0;
//|    const U *map=mirror[flipX+2*(a>=36)];
//|    return pack4((a<36?a/9:7-a/9)*5+(flipX?8-a%9:a%9),map[b],map[c],map[d]);
//|}
//|static int duplicate_history(void){
//|    /* Only the current position has had one visit? A winning policy
//|       strictly decreases distance; a drawing player already has a
//|       non-losing exit. Blocking a later return to the root alone
//|       cannot change the value of the selected optimal move. */
//|    for(int i=0;i<past_len;i++)for(int j=i+4;j<past_len;j+=2){
//|        const U *a=past+i*73,*b=past+j*73;
//|        if(a[N]==b[N]&&same(a,b))return 1;
//|    }
//|    return 0;
//|}
//|static void mark4(const U *b,const int *t,int *x,int i){
//|    if(i==4){ four[pack4(x[0],x[1],x[2],x[3])]=DRAW_SINK;return; }
//|    for(int a=0;a<N;a++)if(b[a]==t[i]){
//|        int j=0;while(j<i&&a!=x[j])j++;
//|        if(j==i){x[i]=a;mark4(b,t,x,i+1);}
//|    }
//|}
//|static int duel(int a,int b,int x,int y);
//|static int trio(int a,int b,int c,int x,int y,int z,int lone);
//|typedef struct {
//|    int a,b,c,d; /* attacker, victim and possible screens */
//|    int cannon,u,v,w;
//|    int ta,tb,tc,lone;
//|} Hit;
//|static Table *subtable(int k,const int *ty,int pin);
//|static void build4(const int *ty,int sigma){
//|    if(fresh_nodes||abort4)return;
//|    geometry();
//|    int ban=root_n==4 && root_h==0 && duplicate_history();
//|    int key=sigma;
//|    for(int i=0;i<4;i++)key=16*key+ty[i];
//|    if(key==four_id && ban){
//|        /* A fresh draw stays a draw when some positions are converted
//|           to additional draw sinks. Play a fresh drawing move. */
//|        int x[4]={0},j=0;
//|        for(int a=0;a<N;a++)if(root.b[a]){
//|            int i=j++;
//|            while(i && root.b[x[i-1]]>root.b[a]){x[i]=x[i-1];i--;}
//|            x[i]=a;
//|        }
//|        if(four[index4(x[0],x[1],x[2],x[3])]<FIRST_SOLVED)ban=0;
//|    }
//|    if(!ban && key==four_id){fresh_nodes=-1;return;}
//|    four_id=-1;
//|    symmetric=!ban;
//|    int size=(symmetric?20:72)*CUBE, words=size/32;
//|    for(int i=0;i<size;i++)four[i]=0;
//|    for(int i=0;i<words;i++)front[0][i]=front[1][i]=0;
//|    if(ban){
//|        int x[4]={0};
//|        if(occurrences(&root))mark4(root.b,ty,x,0);
//|        for(int i=0;i<past_len;i++)for(int j=i+4;j<past_len;j+=2){
//|            const U *a=past+i*73,*b=past+j*73;
//|            if(a[N]==b[N]&&same(a,b)){mark4(a,ty,x,0);break;}
//|        }
//|    }
//|    int own[4],nh[2]={0},num[2]={0};
//|    Hit hit[2][5];
//|    for(int i=0;i<4;i++){own[i]=side[ty[i]];num[own[i]]++;}
//|    for(int j=0;j<4;j++){
//|        int w=1-own[j],sample[4]={0},n=0;
//|        for(int i=0;i<4;i++)if(i!=j)sample[n++]=ty[i];
//|        int first=side[sample[0]]!=side[sample[1]];
//|        for(int i=0;i<4;i++)if(own[i]==w&&(rank[ty[i]]==6||eats[ty[i]][ty[j]])){
//|            int screens[2],r=0,pos[3],s=0;
//|            for(int k=0;k<4;k++){
//|                if(k!=i&&k!=j)screens[r++]=k;
//|                if(k!=j)pos[s++]=k==i?j:k;
//|            }
//|            hit[w][nh[w]++]=(Hit){i,j,screens[0],screens[1],rank[ty[i]]==6,
//|                pos[first],pos[first+1],pos[2-2*first],
//|                num[own[j]]>1?sample[first]:0,sample[first+1],sample[2-2*first],
//|                num[own[j]]==2};
//|        }
//|    }
//|    int x[4];
//|    int first=symmetric?20:72;
//|    for(int z0=0;z0<first;z0++){
//|        if(limit4&&MS()>=limit4){abort4=1;return;}
//|        int a=x[0]=symmetric?z0/5*9+z0%5:z0;
//|        for(int b=0;b<N;b++)if(b!=a){
//|            x[1]=b;
//|            for(int c=0;c<N;c++)if(c!=a&&c!=b){
//|                x[2]=c;
//|                int orient=symmetric?vertical(a,b,c,4):-1;
//|                if(orient>0)continue;
//|                int n0=deg[a]-(dist[a][b]==1)-(dist[a][c]==1);
//|                int n1=deg[b]-(dist[b][a]==1)-(dist[b][c]==1);
//|                int n2=deg[c]-(dist[c][a]==1)-(dist[c][b]==1);
//|                for(int d=0;d<N;d++)if(d!=a&&d!=b&&d!=c){
//|                    if(!orient&&column[d]>0)continue;
//|                    int id=pack4(z0,b,c,d);
//|                    if(ban && four[id]==DRAW_SINK)continue;
//|                    x[3]=d;
//|                    int turn=(sigma^a^b^c^d)&1,draw=0,win=0;
//|                    for(int j=0;j<nh[turn];j++){
//|                        const Hit *h=hit[turn]+j;
//|                        int u=x[h->a],v=x[h->b];
//|                        if(h->cannon){
//|                            const U *q=line[u][v];
//|                            if(q[x[h->c]]==q[x[h->d]])continue;
//|                        }else if(dist[u][v]!=1)continue;
//|                        int child=h->ta?trio(h->ta,h->tb,h->tc,x[h->u],x[h->v],x[h->w],h->lone):-1;
//|                        if(child<0){win=1;break;}
//|                        if(child==0)draw=1;
//|                    }
//|                    if(!win){
//|                        int ad=dist[a][d]==1,bd=dist[b][d]==1,cd=dist[c][d]==1;
//|                        int count=draw+(own[0]==turn)*(n0-ad)+(own[1]==turn)*(n1-bd)+
//|                                   (own[2]==turn)*(n2-cd)+(own[3]==turn)*(deg[d]-ad-bd-cd);
//|                        if(count){
//|                            four[id]=count*(symmetric&&(orient||column[d])?2:1);continue;
//|                        }
//|                    }
//|                    four[id]=FIRST_SOLVED+win;
//|                    front[win][id>>5]|=1u<<(id&31);
//|                }
//|            }
//|        }
//|    }
//|    const int stride[4]={CUBE,N*N,N,1};
//|    int layer=0,changed=1;
//|    while(changed||layer<2){
//|        if(limit4&&MS()>=limit4){abort4=1;return;}
//|        changed=0;
//|        unsigned *src=front[layer&1],*dst=front[(layer+1)&1];
//|        /* The sign is exact. Only the tie-breaking distance is capped. */
//|        int nextcode=FIRST_SOLVED+min(layer+1,228+((layer+1)&1));
//|        for(int wi=0;wi<words;wi++)if(src[wi]){
//|            unsigned bits=src[wi];src[wi]=0;
//|            while(bits){
//|                int id=wi*32+__builtin_ctz(bits);bits&=bits-1;
//|                int z0=id/CUBE;
//|                x[0]=symmetric?z0/5*9+z0%5:z0;
//|                x[1]=id/(N*N)%N;x[2]=id/N%N;x[3]=id%N;
//|                int w=1-((sigma^x[0]^x[1]^x[2]^x[3])&1);
//|                int weight=1+(symmetric && (column[x[0]]||vertical(x[0],x[1],x[2],x[3])));
//|                int won=four[id]&1;
//|                for(int i=0;i<4;i++)if(own[i]==w){
//|                    int b=x[i];
//|                    for(int d=0;d<4;d++){
//|                        int a=next[b][d];
//|                        if(a<0||a==x[0]||a==x[1]||a==x[2]||a==x[3])continue;
//|                        int pred;
//|                        if(symmetric && (!i||!column[x[0]])){
//|                            x[i]=a;
//|                            pred=index4(x[0],x[1],x[2],x[3]);
//|                            x[i]=b;
//|                        }else pred=id+(a-b)*stride[i];
//|                        int old=four[pred];
//|                        if(old>=DRAW_SINK)continue;
//|                        if(won&&old>weight){four[pred]=old-weight;continue;}
//|                        four[pred]=nextcode;
//|                        dst[pred>>5]|=1u<<(pred&31);changed=1;
//|                    }
//|                }
//|            }
//|        }
//|        layer++;
//|    }
//|    visits+=size;fresh_nodes+=size;full_layers=layer;
//|    if(!ban)four_id=key;
//|}
//|static int read4(int a,int b,int c,int d){
//|    int v=four[index4(a,b,c,d)];
//|    return v<FIRST_SOLVED?0:((v&1)?1:-1)*max(1,v-FIRST_SOLVED);
//|}
//|
//|/* The deepest nested construction uses two active three-man graphs,
//|   one two-man graph and a one-man graph. Reuse work space on return. */
//|static int queue_pool[4*CUBE+8*N*N],scratch;
//|static U left_pool[4*CUBE+8*N*N];
//|/* A single hot three-man table survives ordinary moves. Tables with
//|   additional draw sinks can never be retained as a fresh result. */
//|static int small_key=-1;
//|static short small[2*CUBE];
//|static void build(Table *t){
//|    int k=t->k, stride[3]={2,144,10368}, size=stride[k-1]*N;
//|    int *queue=queue_pool+scratch, head=0,tail=0;
//|    U *left=left_pool+scratch;
//|    scratch+=size;
//|    short *v=t->v=calloc(size,sizeof(short));
//|    int cache=k==3&&root_n==k+(t->pin>=0)&&root_h==(t->pin>=0)
//|              &&!occurrences(&root)&&!duplicate_history()&&!limit4;
//|    int key=t->key*2+(t->pin>=0?parity:0);
//|    if(cache&&small_key==key){
//|        for(int i=0;i<size;i++)v[i]=small[i];
//|        scratch-=size;return;
//|    }
//|    bans(t);
//|    Pos p={0};
//|    if(t->pin>=0){p.b[t->pin]=DOWN;p.bag[t->types[k]]=1;}
//|    /* For three exposed men and one fixed covered square, insertion
//|       of the last piece always leads to the same exposed graph. Its
//|       sorted coordinate order is identical throughout this loop. */
//|    int pinned=k==3&&t->pin>=0,ord[4]={0,1,2,3};
//|    if(pinned){
//|        int ty[4]={t->types[0],t->types[1],t->types[2],t->types[3]};
//|        for(int j=3;j&&ty[j-1]>ty[j];j--){
//|            int tmp=ty[j];ty[j]=ty[j-1];ty[j-1]=tmp;
//|            ord[j]=ord[j-1];ord[j-1]=3;
//|        }
//|        build4(ty,parity);
//|    }
//|    for(int base=0;base<size;base+=2){
//|        if(limit4&&!(base&65535)&&table_expired()){scratch-=size;return;}
//|        int x[4]={0,0,0,t->pin},ok=1;
//|        for(int i=0;i<k;i++){
//|            x[i]=(base/stride[i])%N;
//|            if(x[i]==t->pin)ok=0;
//|            for(int j=0;j<i;j++)if(x[j]==x[i])ok=0;
//|        }
//|        if(!ok)continue;
//|        for(int i=0;i<k;i++)p.b[x[i]]=t->types[i];
//|        for(int turn=0;turn<2;turn++){
//|            int id=base+turn,n=0,count=0,win=0;
//|            if(pinned&&((turn^x[0]^x[1]^x[2]^t->pin^parity)&1)!=1)continue;
//|            if(v[id]==32767)continue;
//|            if(pinned){
//|                int child=read4(x[ord[0]],x[ord[1]],x[ord[2]],x[ord[3]]);
//|                if(child<0){v[id]=1;queue[tail++]=id;continue;}
//|                count+=child==0;
//|            }
//|            Move m[26];p.side=turn;
//|            for(int i=0;i<k;i++)if(side[t->types[i]]==turn)
//|                n+=piece_moves(p.b,x[i],m+n,0);
//|            if(t->pin>=0&&!pinned)m[n++]=(Move){t->pin,t->pin,0};
//|            for(int i=0;i<n;i++){
//|                if(!p.b[m[i].b]){count++;continue;}
//|                int flip=m[i].a==m[i].b;
//|                Pos q=after(&p,m[i],flip?t->types[k]:0);
//|                int child=lookup(&q);
//|                if(child<0){win=1;break;}
//|                if(child==0)count++; /* draw exit blocks a forced loss */
//|            }
//|            left[id]=count;
//|            if(win || !count){
//|                v[id]=win?1:-1;
//|                queue[tail++]=id;
//|            }
//|            /* No legal action is an immediate loss. */
//|        }
//|        for(int i=0;i<k;i++)p.b[x[i]]=0;
//|    }
//|    /* FIFO resolves the shortest forced win and longest resistance
//|       up to the next material change. An unresolved cycle is a draw. */
//|    while(head<tail){
//|        int id=queue[head++],d=iabs(v[id]);
//|
//|        int x[3]={0},prev=1-(id&1);
//|        for(int i=0;i<k;i++)x[i]=(id/stride[i])%N;
//|        for(int i=0;i<k;i++)if(side[t->types[i]]==prev){
//|            for(int j=0;j<4;j++){
//|                int a=next[x[i]][j];
//|                if(a<0||a==t->pin||a==x[0]||(k>1&&a==x[1])||(k>2&&a==x[2]))continue;
//|                int pred=(id^1)+(a-x[i])*stride[i];
//|                if(v[pred])continue;
//|                if(v[id]<0)v[pred]=d+1;
//|                else if(!--left[pred])v[pred]=-d-1;
//|                if(v[pred])queue[tail++]=pred;
//|            }
//|        }
//|    }
//|    visits+=size;scratch-=size;
//|    if(cache&&!abort4){
//|        for(int i=0;i<size;i++)small[i]=v[i];
//|        small_key=key;
//|    }
//|}
//|static Table *subtable(int k,const int *ty,int pin){
//|    int key=pin+1;
//|    for(int i=0;i<4;i++)key=16*key+(i<k+(pin>=0)?ty[i]:0);
//|    Table *t=tables;
//|    while(t&&t->key!=key)t=t->link;
//|    if(!t){
//|        t=calloc(1,sizeof(Table));t->link=tables;tables=t;
//|        t->k=k;t->pin=pin;t->key=key;
//|        for(int i=0;i<k+(pin>=0);i++)t->types[i]=ty[i];
//|        build(t);
//|    }
//|    return t;
//|}
//|/* Value signed by side to move. Distance breaks ties only. */
//|static int lookup(const Pos *p){
//|    int mask,h;total(p,&mask,&h);
//|    if(mask!=3)return (mask&(1<<p->side))?1:-1;
//|    int pin=-1,ty[4]={0},x[4]={0},k=0;
//|    for(int a=0;a<N;a++)if(p->b[a]){
//|        int code=p->b[a];
//|        if(code==DOWN){pin=a;continue;}
//|        int j=k++;
//|        while(j&&ty[j-1]>code){ty[j]=ty[j-1];x[j]=x[j-1];j--;}
//|        ty[j]=code;x[j]=a;
//|    }
//|    if(pin>=0)for(int i=1;i<=14;i++)if(p->bag[i])ty[k]=i;
//|    if(k==4){
//|        build4(ty,parity);
//|        if(abort4)return 0;
//|        return read4(x[0],x[1],x[2],x[3]);
//|    }
//|    /* After an irreversible change the smaller class is fresh.
//|       Only its sign affects the current table, not the distance. */
//|    if(pin<0&&(k<root_n||root_h)){
//|        if(k==3){
//|            int j=side[ty[0]]!=side[ty[1]],c=2-2*j;
//|            return trio(ty[j],ty[j+1],ty[c],x[j],x[j+1],x[c],side[ty[c]]==p->side);
//|        }
//|        if(k==2){
//|            int j=p->side;
//|            return duel(ty[j],ty[1-j],x[j],x[1-j]);
//|        }
//|    }
//|    Table *t=subtable(k,ty,pin);
//|    int v=t->v[p->side+2*(x[0]+N*(x[1]+N*x[2]))];
//|    return v==32767?0:v;
//|}
//|static void release_tables(void){
//|    while(tables){Table *t=tables;tables=t->link;free(t->v);free(t);}
//|}
//|/* Two covered squares and one exposed man per side. A flip or a
//|   capture gives an exact exit value in {-1,-1/2,0,1/2,1}. Solve
//|   separate reachability games at both positive thresholds. */
//|enum { UNIT=24, PAIR=2*N*N };
//|typedef struct PairTable {
//|    int key;
//|    signed char value[PAIR];
//|    short length[PAIR];
//|    struct PairTable *link;
//|} PairTable;
//|static PairTable *pairs;
//|static int exact(const Pos *p,Move *best);
//|static void fill_pair(PairTable *t,const Pos *sample,int red,int blue,int lo,int hi){
//|    static signed char exit[PAIR],won[PAIR];
//|    static U degree[PAIR],left[PAIR],sink[PAIR];
//|    for(int i=0;i<PAIR;i++)sink[i]=0;
//|    static int queue[PAIR];
//|    if(root_h==2&&root_n==4){
//|        Table marker={0};
//|        static short flags[PAIR];
//|        for(int i=0;i<PAIR;i++)flags[i]=0;
//|        marker.k=2;marker.pin=lo;marker.types[0]=red;marker.types[1]=blue;marker.v=flags;
//|        if(occurrences(&root))block(&marker,root.b,root.side);
//|        for(int i=0;i<past_len;i++)for(int j=0;j<i;j++){
//|            const U *a=past+73*i,*b=past+73*j;
//|            if(a[N]==b[N]&&same(a,b)){block(&marker,a,a[N]);break;}
//|        }
//|        for(int i=0;i<PAIR;i++)sink[i]=!!flags[i];
//|    }
//|    Pos p={0};
//|    for(int i=1;i<=14;i++)p.bag[i]=sample->bag[i];
//|    p.b[lo]=p.b[hi]=DOWN;
//|    for(int id=0;id<PAIR;id++){
//|        if(limit4&&!(id&255)&&table_expired())return;
//|        int a=id/2%N,b=id/(2*N);
//|        int w=p.side=id&1;
//|        if(a==b||a==lo||a==hi||b==lo||b==hi||sink[id]){exit[id]=100;continue;}
//|        p.b[a]=red;p.b[b]=blue;
//|        Move m[10];int n=piece_moves(p.b,w?b:a,m,0),best=-UNIT;
//|        degree[id]=0;
//|        for(int i=0;i<n;i++){
//|            if(!p.b[m[i].b]){degree[id]++;continue;}
//|            Pos q=after(&p,m[i],0);
//|            best=max(best,-exact(&q,0));
//|        }
//|        for(int i=0;i<2 && best<UNIT;i++){
//|            int x=i?hi:lo,sum=0;
//|            for(int j=1;j<=14;j++)if(p.bag[j]){
//|                Pos q=after(&p,(Move){x,x,0},j);
//|                sum-=p.bag[j]*exact(&q,0);
//|            }
//|            best=max(best,sum/2);
//|        }
//|        exit[id]=best;
//|        p.b[a]=p.b[b]=0;
//|    }
//|    for(int threshold=UNIT;threshold>=UNIT/2;threshold-=UNIT/2){
//|        int head=0,tail=0;
//|        static short depth[PAIR];
//|        for(int i=0;i<PAIR;i++){
//|            won[i]=0;if(exit[i]==100)continue;
//|            left[i]=degree[i]+(exit[i]>-threshold);
//|            if(exit[i]>=threshold||!left[i]){
//|                won[i]=exit[i]>=threshold?1:-1;depth[i]=1;
//|                queue[tail++]=i;
//|            }
//|        }
//|        while(head<tail){
//|            int id=queue[head++],turn=1-(id&1);
//|            int a=id/2%N,b=id/(2*N),src=turn?b:a;
//|            if(!t->value[id]){t->value[id]=won[id]*threshold;t->length[id]=depth[id];}
//|            for(int d=0;d<4;d++){
//|                int k=next[src][d];if(k<0)continue;
//|                int pred=(id^1)+(k-src)*(turn?2*N:2);
//|                if(exit[pred]==100||won[pred])continue;
//|                if(won[id]<0||!--left[pred]){
//|                    won[pred]=-won[id];depth[pred]=depth[id]+1;queue[tail++]=pred;
//|                }
//|            }
//|        }
//|    }
//|    visits+=PAIR;
//|}
//|static int pair_result(const Pos *p,int *depth){
//|    int a=-1,b=-1,lo=-1,hi=-1;
//|    for(int i=0;i<N;i++)if(p->b[i]){
//|        if(p->b[i]==DOWN){if(lo<0)lo=i;else hi=i;}
//|        else if(side[p->b[i]])b=i;else a=i;
//|    }
//|    if(a<0||b<0)return 2*UNIT;
//|    int key=(lo*N+hi)*256+16*p->b[a]+p->b[b];
//|    PairTable *t=pairs;while(t&&t->key!=key)t=t->link;
//|    if(!t){
//|        t=calloc(1,sizeof(PairTable));t->key=key;t->link=pairs;pairs=t;
//|        fill_pair(t,p,p->b[a],p->b[b],lo,hi);
//|    }
//|    int id=p->side+2*(a+N*b);
//|    if(depth)*depth=t->length[id];
//|    return t->value[id];
//|}
//|/* Tie-break only after the exact result has been established. Among
//|   drawing replies, look for exchanges and positions in which the other
//|   player has fewer safe continuations. Never change the game value. */
//|static int draw_preference(const Pos *p,Move m){
//|    Pos q=after(p,m,0);
//|    int capture=p->b[m.b]!=0,seen=capture?0:occurrences(&q);
//|    if(seen>=2)return 100000;
//|    Move replies[36];
//|    int n=generate(&q,replies,0,0),errors=0;
//|    for(int j=0;j<n;j++){
//|        Pos r=after(&q,replies[j],0);
//|        if(lookup(&r)>0)errors++;
//|    }
//|    int nearest=16,danger=16;
//|    for(int i=0;i<N;i++)if(side[q.b[i]]==q.side){
//|        if(eats[q.b[m.b]][q.b[i]])nearest=min(nearest,dist[i][m.b]);
//|        if(eats[q.b[i]][q.b[m.b]])danger=min(danger,dist[i][m.b]);
//|    }
//|    return 6000*capture+4200*errors/max(1,n)+seen*95
//|          +(16-nearest)*15+min(4,danger)*6+center[m.b]-n*2;
//|}
//|/* With three or more hidden pieces, or only one side exposed,
//|   at most one quiet move can be played before the next forced flip.
//|   All probabilities here are integer multiples of 1/4!. */
//|static int exact(const Pos *p,Move *best){
//|    if(abort4)return 0;
//|    int mask,h,n=total(p,&mask,&h);
//|    if(mask!=3)return mask&(1<<p->side)?UNIT:-UNIT;
//|    if(!best && h<=1)return UNIT*signum(lookup(p));
//|    if(!best && n==4 && h==2){
//|        int v=pair_result(p,0);
//|        if(v<=UNIT)return v;
//|    }
//|    Move m[36];int len=generate(p,m,1,0),score=-UNIT-1,tie=-999999;
//|    if(!len)return -UNIT;
//|    /* A terminal win or a capture into a won smaller class avoids a
//|       full four-piece construction. Do not use heuristic cutoffs. */
//|    if(best){
//|        for(int i=0;i<len;i++)if(m[i].a!=m[i].b){
//|            Pos q=after(p,m[i],0);
//|            int qm,qh;total(&q,&qm,&qh);
//|            Move replies[36];
//|            if(qm!=3||(!qh&&!generate(&q,replies,0,0))){*best=m[i];return UNIT;}
//|        }
//|        if(n==4)for(int i=0;i<len;i++)if(m[i].a!=m[i].b&&p->b[m[i].b]){
//|            Pos q=after(p,m[i],0);
//|            if(exact(&q,0)==-UNIT){*best=m[i];return UNIT;}
//|        }
//|    }
//|    for(int i=0;i<len;i++){
//|        int v=0,d=1;
//|        if(m[i].a==m[i].b){
//|            int sum=0;
//|            for(int t=1;t<=14;t++)if(p->bag[t]){
//|                Pos q=after(p,m[i],t);
//|                sum-=p->bag[t]*exact(&q,0);
//|            }
//|            v=sum/h;
//|        }else{
//|            Pos q=after(p,m[i],0);
//|            if(h<=1){
//|                int r=lookup(&q);v=-UNIT*signum(r);
//|                if(best&&!p->b[m[i].b]&&occurrences(&q)>=2)v=0;
//|                if(!p->b[m[i].b])d+=iabs(r);
//|            }else if(n==4&&h==2&&!p->b[m[i].b]){
//|                int length=0,r=pair_result(&q,&length);
//|                if(r>UNIT)v=-exact(&q,0);
//|                else{v=-r;d+=length;}
//|            }else v=-exact(&q,0);
//|        }
//|        int pref=v?-signum(v)*d:(p->b[m[i].b]?100:center[m[i].b]);
//|        if(!v&&best&&!h)pref=draw_preference(p,m[i]);
//|        else if(!v&&best&&!p->b[m[i].b]){
//|            Pos q=after(p,m[i],0);pref+=occurrences(&q)*20;
//|        }
//|        if(v>score||(v==score&&pref>tie)){
//|            score=v;tie=pref;if(best)*best=m[i];
//|        }
//|        if(score==UNIT&&(!best||tie==-1))break;
//|    }
//|    return score;
//|}
//|static void clear_end(void){
//|    release_tables();
//|    while(pairs){PairTable *t=pairs;pairs=t->link;free(t);}
//|}
//|static int invariant(const Pos *p){
//|    int s=p->side;
//|    for(int i=1;i<N;i+=2)s^=!!p->b[i];
//|    return s;
//|}
//|API int solve(const U *s,const U *history,int count,int *out){
//|    RESET();
//|    init();geometry();abort4=0;limit4=0;visits=0;fresh_nodes=0;Pos p=readpos(s);
//|    int mask,h,n=total(&p,&mask,&h);
//|    setup(&p,history,count);
//|    if(n>4||mask!=3||p.first||occurrences(&p)>=2)return -1;
//|    parity=invariant(&p)^(h&1);
//|    Move best={-1,-1,0};
//|    out[0]=exact(&p,&best);out[1]=visits;out[2]=0;out[3]=max(fresh_nodes,0);out[4]=full_layers;
//|    clear_end();
//|    return best.a<0?-1:best.a*N+best.b;
//|}
//|/* Exact W/D/L in a fresh exposed class. This only enters larger
//|   searches after an irreversible capture/flip. Previous boards from
//|   the same class are handled by the history-aware solver at root.
//|   A direct chase has a fixed parity. A cannon needs the third man. */
//|static int duel(int a,int b,int x,int y){
//|    return (x^y)&1?eats[a][b]:-eats[b][a];
//|}
//|static int pair_to_move(int a,int b,int c,int x,int y,int z){
//|    if((rank[a]==6&&line[x][z][y])||(rank[b]==6&&line[y][z][x]))return 1;
//|    int chase=eats[a][c]||eats[b][c];
//|    if(deg[x]==2&&dist[x][y]==1&&dist[x][z]==1&&eats[c][a]&&!eats[a][c])
//|        return -eats[c][b];
//|    if(deg[y]==2&&dist[y][x]==1&&dist[y][z]==1&&eats[c][b]&&!eats[b][c])
//|        return -eats[c][a];
//|    if(chase)return 1;
//|    if(deg[z]==2&&!eats[c][a]&&!eats[c][b]){
//|        if(dist[x][z]==1 && dist[y][z]==2){
//|            for(int d=0;d<4;d++){int j=next[z][d];if(j>=0&&j!=x&&dist[j][y]==1)return 1;}
//|        }
//|        if(dist[y][z]==1 && dist[x][z]==2){
//|            for(int d=0;d<4;d++){int j=next[z][d];if(j>=0&&j!=y&&dist[j][x]==1)return 1;}
//|        }
//|    }
//|    return 0;
//|}
//|static int trio(int a,int b,int c,int x,int y,int z,int lone){
//|    if(!lone)return pair_to_move(a,b,c,x,y,z);
//|    int best=-1;
//|    if((eats[c][a]&&dist[x][z]==1)||(rank[c]==6&&line[z][x][y]))best=-duel(b,c,y,x);
//|    if((eats[c][b]&&dist[y][z]==1)||(rank[c]==6&&line[z][y][x]))best=max(best,-duel(a,c,x,y));
//|    if(best==1)return best;
//|    for(int d=0;d<4;d++){
//|        int j=next[z][d];
//|        if(j<0||j==x||j==y)continue;
//|        best=max(best,-pair_to_move(a,b,c,x,y,j));
//|    }
//|    return best;
//|}
//|/* Selective expectiminimax. A frame holds only the public squares,
//|   count inventory and an incremental list of available men. */
//|enum { TT_BITS=18, TT_SIZE=1<<TT_BITS, MAXPLY=40, HISTSZ=4096, DBITS=15 };
//|typedef struct {
//|    Pos p;
//|    U loc[2][16],len[2],covered[32],h,n,left[2],cnt[16];
//|    int material;
//|    Key key,once,twice;
//|} Frame;
//|typedef struct {Key key,context;int score;short code;U depth,flag;unsigned generation;} Entry;
//|static Entry tt[TT_SIZE];
//|static unsigned generation;
//|typedef struct {int key,base,scale;} Mat;
//|static Mat materials[1<<DBITS];
//|static Frame stackpos[MAXPLY];
//|static long long deadline;
//|static int nodes,stopped,kill[MAXPLY][2],hist[2][N*N],qnodes,hits;
//|static int place[16];
//|static Key pastkey[HISTSZ];
//|static const Key TURN=0x86efa295d0a0f649ULL;
//|static const Key OLD=0x67c53a857e9279aaULL;
//|static int rawprice[]={0,850,635,470,355,265,595,130};
//|static inline int price(int t){return rawprice[rank[t]];}
//|static inline int code(Move m){return m.a*N+m.b;}
//|static inline Key mix(Key k){return (k<<17)^(k>>47)^(k*0xb99f34470bc990b5ULL);}
//|static inline int poll(void){
//|    if(((++nodes)&255)==0&&MS()>=deadline)stopped=1;
//|    return stopped;
//|}
//|static void sort(Move *m,int n){
//|    for(int i=1;i<n;i++){
//|        Move x=m[i];int j=i;
//|        while(j&&m[j-1].order<x.order){m[j]=m[j-1];j--;}
//|        m[j]=x;
//|    }
//|}
//|static Key position_key(const U *b,int turn,const U *bag){
//|    Key v=turn?TURN:0;
//|    for(int a=0;a<N;a++)v^=z[a][b[a]];
//|    for(int t=1;t<=14;t++)v^=zb[t][bag[t]];
//|    return v;
//|}
//|static Frame *begin(const Pos *p){
//|    Frame *f=stackpos;*f=(Frame){0};f->p=*p;
//|    f->key=position_key(p->b,p->side,p->bag);
//|    for(int i=0;i<min(past_len,HISTSZ);i++)pastkey[i]=position_key(past+i*73,past[i*73+72],p->bag);
//|    int k=1;
//|    for(int i=1;i<=14;i++){
//|        place[i]=k;k*=rank[i]==1?2:rank[i]==7?6:3;
//|        f->cnt[i]=p->bag[i];f->material+=p->bag[i]*place[i];f->left[side[i]]+=p->bag[i];
//|    }
//|    for(int a=0;a<N;a++)if(p->b[a]){
//|        int t=p->b[a],s=side[t];f->n++;
//|        if(t==DOWN)f->covered[f->h++]=a;
//|        else {
//|            f->cnt[t]++;f->material+=place[t];
//|            f->loc[s][f->len[s]++]=a;f->left[s]++;
//|        }
//|    }
//|    if(past_len)f->twice=OLD;
//|    if(occurrences(p))f->twice^=mix(f->key);
//|    return f;
//|}
//|static inline void replace(U *a,int n,int old,int value){
//|    for(int i=0;i<n;i++)if(a[i]==old){a[i]=value;return;}
//|}
//|static inline Frame *push(Frame *p,Move m,int t){
//|    Frame *q=p+1;*q=*p;
//|    int a=m.a,b=m.b,u=p->p.b[a],v=p->p.b[b],s=p->p.side;
//|    q->p.side^=1;q->p.first=0;q->key^=TURN;
//|    q->p.quiet=0;q->once=q->twice=0;
//|    if(a==b){
//|        int w=side[t],bag=q->p.bag[t]--;
//|        q->key^=z[a][DOWN]^z[a][t]^zb[t][bag]^zb[t][bag-1];
//|        q->p.b[a]=t;q->loc[w][q->len[w]++]=a;
//|        q->h--;replace(q->covered,q->h,a,q->covered[q->h]);
//|    }else{
//|        q->p.b[b]=u;q->p.b[a]=0;
//|        q->key^=z[a][u]^z[b][v]^z[b][u];
//|        replace(q->loc[s],q->len[s],a,b);
//|        if(v){
//|            int w=1-s;
//|            q->cnt[v]--;q->left[w]--;q->n--;q->material-=place[v];
//|            q->len[w]--;replace(q->loc[w],q->len[w],b,q->loc[w][q->len[w]]);
//|        }else{
//|            q->p.quiet=p->p.quiet+1;
//|            q->once=p->once^p->key;
//|            q->twice=p->twice;
//|        }
//|    }
//|    return q;
//|}
//|/* A third visit is terminal. A second stays playable. With at most
//|   four plies left, singly visited positions cannot become a third
//|   occurrence (a return cycle needs at least four ordinary moves). */
//|static inline int repeated_frame(Frame *p,int ply){
//|    if(!p->p.quiet)return 0;
//|    int n=0;
//|    for(int i=4;i<=p->p.quiet;i+=4){
//|        if((p-i)->key==p->key&&same((p-i)->p.b,p->p.b))n++;
//|    }
//|    if(p->p.quiet==ply){
//|        for(int i=0;i<past_len;i++){
//|            if(i<HISTSZ&&pastkey[i]!=p->key)continue;
//|            const U *r=past+73*i;
//|            if(r[N]==p->p.side&&same(r,p->p.b))n++;
//|        }
//|    }
//|    if(n==1)p->twice^=mix(p->key);
//|    return n>=2;
//|}
//|static int quick4(Frame *p,int maxdepth);
//|static inline int compact_end(Frame *p,int ply){
//|    int s=p->p.side;
//|    if(!p->left[s])return -MATE+ply;
//|    if(p->n==4&&!p->h&&!p->p.quiet){
//|        int w=quick4(p,1);
//|        if(w!=INF)return w*(MATE-72-ply);
//|    }
//|    if(p->n>3||p->h)return INF;
//|    int x=p->loc[s][0],y=p->loc[1-s][0];
//|    const U *b=p->p.b;
//|    if(p->n==2)return duel(b[x],b[y],x,y)*(MATE-32-ply);
//|    int lone=p->len[s]==1;
//|    int a=p->loc[s^lone][0],d=p->loc[s^lone][1],c=p->loc[s^lone^1][0];
//|    return trio(b[a],b[d],b[c],a,d,c,lone)*(MATE-48-ply);
//|}
//|static inline int active_moves(Frame *p,Move *m,int only_capture){
//|    int n=0,s=p->p.side;
//|    for(int i=0;i<p->len[s];i++)n+=piece_moves(p->p.b,p->loc[s][i],m+n,only_capture);
//|    return n;
//|}
//|static inline int can_walk(Frame *p){
//|    int s=p->p.side;
//|    for(int i=0;i<p->len[s];i++){
//|        int a=p->loc[s][i];
//|        for(int d=0;d<4;d++)if(next[a][d]>=0&&!p->p.b[next[a][d]])return 1;
//|    }
//|    return 0;
//|}
//|static inline int can_step(Frame *p){return p->h||can_walk(p);}
//|/* A small projection for pursuit. On a mostly cleared board, two
//|   stronger men chasing a single target should coordinate to box it
//|   in. Table distances guide moves, never certify a larger position. */
//|static U chase[2*CUBE];
//|static int chase_ready,project;
//|static void init_chase(void){
//|    if(chase_ready)return;
//|    int ty[]={2,2,14,0};
//|    Table *t=subtable(3,ty,-1);
//|    for(int i=0;i<2*CUBE;i++)chase[i]=iabs(t->v[i]);
//|    release_tables();RESET();chase_ready=1;
//|}
//|static Mat *material(Frame *p){
//|    int key=p->material;
//|    Mat *m=&materials[((unsigned)key*2654435769U)>>(32-DBITS)];
//|    if(m->key==key)return m;
//|    const U *c=p->cnt;
//|    int scores[2]={0},n=p->n;
//|    for(int s=0;s<2;s++){
//|        const U *a=c+7*s,*b=c+7*(1-s);
//|        int own=p->left[s],enemy=p->left[1-s],v=0;
//|        int scale=min(15,max(0,n-7)),higher=b[1];
//|        int king=1210+70*b[2]+(b[7]?0:165)+(b[6]?0:90);
//|        v+=a[1]*king;
//|        for(int k=2;k<=5;k++){
//|            int base=k==2?625:k==3?360:k==4?260:175;
//|            if(!higher)base+=k==2?415:325;
//|            else if(higher==1)base+=105;
//|            v+=a[k]*base;
//|            higher+=b[k];
//|        }
//|        v+=a[6]*(250+scale*15+42*b[2]+65*b[1]);
//|        v+=a[7]*(b[1]?206:146);
//|        if(a[7]&&b[1])v+=46;
//|        if(a[1]&&a[7]&&n>=15)v+=65;
//|        if(own>=2&&enemy==1)v+=375;
//|        if(own>=3&&enemy<=2)v+=165;
//|        if(!b[6]){
//|            int immune=a[1]&&!b[7]&&!b[1],cover=b[1];
//|            for(int r=2;r<=5;r++){
//|                cover+=b[r];immune+=a[r]&&!cover;
//|            }
//|            if(!cover)immune+=a[6]>0;
//|            if(immune)v+=225;
//|        }
//|        scores[s]=v;
//|    }
//|    m->key=key;m->base=scores[0]-scores[1];m->scale=605+45*n;
//|    return m;
//|}
//|static inline int utility(int diff,int scale){
//|    /* Bounded utility keeps an isolated uncertain branch comparable
//|       with a material advantage. Not a calibrated win probability. */
//|    return (diff*28900)/(scale+iabs(diff));
//|}
//|/* Uniform-position W-L priors from the full four-man graphs. Only
//|   used as heuristics at leaves of larger searches. The two entries
//|   distinguish both checkerboard invariants, not two skill levels. */
//|/* Columns 0..3 encode capture interactions. Columns 4..5 are the
//|   estimates only. For each parity and turn columns 6..9 encode
//|   1+3*depth+(1+leaf value from the mover's perspective), or zero. */
//|static const signed char prior_rows[][10]={
//|    {1,1,1,0,-100,-100,1,3,1,3},
//|    {1,1,2,0,-100,-100,1,3,1,3},
//|    {1,1,3,0,-100,-100,1,3,1,3},
//|    {1,1,4,0,-100,-100,1,3,1,3},
//|    {1,1,5,0,-100,-100,1,3,1,3},
//|    {1,2,2,0,-100,-100,1,3,1,3},
//|    {1,2,3,0,-100,-100,1,3,1,3},
//|    {1,2,4,0,-100,-100,1,3,1,3},
//|    {1,3,3,0,-99,-100,4,3,1,3},
//|    {1,3,4,0,-99,-100,4,3,1,3},
//|    {1,3,5,0,-99,-100,4,3,1,3},
//|    {1,4,4,0,-100,-100,1,3,1,3},
//|    {1,4,5,0,-99,-100,4,3,1,3},
//|    {1,5,5,0,-99,-100,4,3,1,3},
//|    {2,2,3,0,-1,-1,0,0,0,0},
//|    {2,2,4,0,-98,-98,4,3,4,3},
//|    {2,3,4,0,-97,-98,4,3,4,3},
//|    {2,4,4,0,-100,-100,1,3,1,3},
//|    {3,3,3,0,0,0,5,2,2,2},
//|    {3,3,4,0,-97,-98,4,3,4,3},
//|    {3,3,5,0,-1,-1,5,5,2,5},
//|    {3,4,4,0,-99,-100,4,3,1,3},
//|    {3,4,5,0,-97,-98,4,3,4,3},
//|    {3,5,5,0,-1,-1,8,11,8,11},
//|    {4,4,4,0,-100,-100,1,3,1,3},
//|    {4,4,5,0,-99,-100,4,3,1,3},
//|    {4,5,5,0,-98,-98,4,3,4,3},
//|    {6,6,6,0,0,0,0,0,0,0},
//|    {6,6,7,0,-99,-99,4,3,4,3},
//|    {6,6,8,0,-98,-98,10,9,10,9},
//|    {6,7,7,0,-100,-100,1,3,1,3},
//|    {6,7,8,0,-99,-99,4,3,4,3},
//|    {6,8,8,0,-98,-98,10,9,10,9},
//|    {7,7,7,0,-100,-100,1,3,1,3},
//|    {7,7,8,0,-100,-100,1,3,1,3},
//|    {7,8,8,0,-99,-99,4,3,4,3},
//|    {1,1,1,1,-100,-100,1,3,1,3},
//|    {1,1,1,3,-89,-58,0,0,0,0},
//|    {1,1,1,4,-98,-98,4,3,4,3},
//|    {1,1,3,3,5,5,0,0,0,0},
//|    {1,1,3,4,-24,-10,0,0,0,0},
//|    {1,1,4,4,-91,-18,4,3,0,0},
//|    {1,1,6,6,0,0,2,2,2,5},
//|    {1,1,7,7,-99,-99,0,15,0,15},
//|    {1,2,1,2,-100,-100,1,3,1,3},
//|    {1,2,1,5,-8,-8,0,0,0,0},
//|    {1,2,3,5,6,6,0,0,0,0},
//|    {1,2,4,5,-1,-1,0,0,0,0},
//|    {1,2,7,8,-99,-99,10,9,10,9},
//|    {1,3,1,4,-83,-11,0,0,0,0},
//|    {1,3,3,1,-7,7,0,0,0,0},
//|    {1,3,3,4,9,80,0,0,0,0},
//|    {1,3,6,7,-15,-4,0,0,0,0},
//|    {1,3,7,7,-77,-50,0,0,0,0},
//|    {1,4,1,4,-95,-89,4,3,0,0},
//|    {1,4,4,3,-15,15,0,0,0,0},
//|    {1,4,6,7,-93,-96,0,0,0,0},
//|    {1,4,7,6,-96,-96,0,0,0,0},
//|    {1,4,7,7,-96,-96,0,0,0,0},
//|    {1,5,1,5,-6,-6,0,0,0,0},
//|    {1,5,4,2,-1,7,0,0,0,0},
//|    {1,5,4,5,9,22,0,0,0,0},
//|    {1,5,6,8,0,0,11,8,11,8},
//|    {1,5,7,8,-7,-7,0,0,0,0},
//|    {2,2,2,2,0,0,2,2,2,2},
//|    {2,2,5,5,6,6,0,0,0,0},
//|    {2,2,8,8,0,0,2,2,2,2},
//|    {2,4,2,4,-6,-6,8,11,8,11},
//|    {2,4,8,6,0,0,5,5,5,5},
//|    {4,4,4,4,-83,83,4,3,3,4},
//|    {4,4,7,7,-89,-16,0,0,0,0},
//|    {4,5,7,8,0,0,0,0,0,0},
//|    {5,5,5,5,98,98,9,10,15,10},
//|    {5,5,8,8,7,7,0,0,0,0},
//|    {8,8,8,8,0,0,2,2,2,2},
//|};
//|static U rules4[6561][4];
//|static signed char prob4[6561][2],role[16][16];
//|static int roleflip(int a){return (a%3)*3+a/3;}
//|static void init_roles(void){
//|    static int ready;if(ready)return;ready=1;
//|    for(int a=1;a<=14;a++)for(int b=1;b<=14;b++)
//|        role[a][b]=3*(rank[a]==6?2:eats[a][b])+(rank[b]==6?2:eats[b][a]);
//|    for(int i=0;i<(int)(sizeof(prior_rows)/sizeof(prior_rows[0]));i++){
//|        const signed char *r=prior_rows[i];
//|        if(!r[3]){
//|            for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b){
//|                int k=r[a]+9*r[b]+81*r[3-a-b];
//|                for(int s=0;s<2;s++)prob4[k][s]=r[4+s];
//|                for(int x=0;x<4;x++)rules4[k][x]=r[6+x];
//|            }
//|        }else for(int m=0;m<4;m++){
//|            int a=r[m],b=r[m^1],c=r[m^2],d=r[m^3];
//|            int k=a+9*b+81*c+729*d;
//|            int rev=roleflip(a)+9*roleflip(c)+81*roleflip(b)+729*roleflip(d);
//|            for(int s=0;s<2;s++)prob4[k][s]=r[4+s],prob4[rev][1-s]=-r[4+s];
//|            for(int x=0;x<4;x++)rules4[k][x]=rules4[rev][3-x]=r[6+x];
//|        }
//|    }
//|}
//|/* Low bits are the mover and invariant relative to the canonical
//|   sides. Swap colours for a single blue man versus three red men. */
//|static inline int shape_key(const Frame *p){
//|    const U *r=p->loc[0],*b=p->loc[1],*z=p->p.b;
//|    int turn=p->p.side;
//|    if(p->len[0]==2){
//|        int k=role[z[r[0]]][z[b[0]]]+9*role[z[r[0]]][z[b[1]]]+
//|             81*role[z[r[1]]][z[b[0]]]+729*role[z[r[1]]][z[b[1]]];
//|        int inv=(r[0]^r[1]^b[0]^b[1]^turn)&1;
//|        return k*4+inv*2+turn;
//|    }
//|    int s=p->len[0]==1?0:1,a=p->loc[s][0];const U *q=p->loc[1-s];
//|    int k=role[z[a]][z[q[0]]]+9*role[z[a]][z[q[1]]]+81*role[z[a]][z[q[2]]];
//|    int inv=(turn^s^a^q[0]^q[1]^q[2])&1;
//|    return k*4+inv*2+(turn^s);
//|}
//|static int four_prior(const Frame *p){
//|    int id=shape_key(p);
//|    return (id&1?-1:1)*prob4[id/4][(id/2)&1];
//|}
//|/* The four-man database above is the reference. Per interaction
//|   signature, checkerboard invariant and mover, exhaustive comparison
//|   on the entire fresh graph sometimes gives an equivalent short
//|   minimax formula. Its leaf is constant, all moves including captures
//|   and immobility are tested before that leaf. A zero recipe means no
//|   formula was established. The statistical prior is never a proof. */
//|static int fresh_class(Frame *p,int *coords,int *sigma);
//|static int short_four(Frame *p,int depth,int def){
//|    if(!depth)return def;
//|    Move m[28];
//|    int n=active_moves(p,m,depth==1);
//|    int best=(depth==1&&can_step(p))?def:-1;
//|    for(int i=0;i<n&&best<1;i++){
//|        Frame *q=push(p,m[i],0);
//|        int x=q->n<4?signum(compact_end(q,0)):short_four(q,depth-1,-def);
//|        best=max(best,-x);
//|    }
//|    return best;
//|}
//|static int quick4(Frame *p,int maxdepth){
//|    if(four_id>=0){
//|        int x[4],sigma;
//|        if(fresh_class(p,x,&sigma)==four_id)
//|            return signum(read4(x[0],x[1],x[2],x[3]));
//|    }
//|    int id=shape_key(p);
//|    int rule=rules4[id/4][id%4]-1;
//|    if(rule<0||rule/3>maxdepth)return INF;
//|    return short_four(p,rule/3,rule%3-1);
//|}
//|
//|
//|
//|static int evaluate(Frame *p){
//|    Mat *mat=material(p);
//|    const U *b=p->p.b;
//|    int score[2]={mat->base,0},n=p->n,h=p->h;
//|    int late=!h&&n<=12,active=late?7:n<=16?4:2;
//|    for(int s=0;s<2;s++){
//|        int them=1-s,v=0;
//|        for(int i=0;i<p->len[s];i++){
//|            int a=p->loc[s][i],t=b[a],r=rank[t],open=0,support=0,threat=0;
//|            int best=0,second=0,shadow=0,one=-1,two=-1;
//|            for(int j=0;j<p->len[them];j++){
//|                int k=p->loc[them][j],u=b[k],d=dist[k][a];
//|                if(eats[u][t]){
//|                    int adj=eats[t][u]?0:1;
//|                    int q=(16-d)*active+(adj?12:0);
//|                    if(d==1){
//|                        threat=max(threat,28+price(t)/6);
//|                        q+=12;
//|                    }
//|                    if(d==2)q+=5;
//|                    if(q>best||(q==best&&k<one)){second=best;two=one;best=q;one=k;}
//|                    else if(q>second||(q==second&&k<two)){second=q;two=k;}
//|                }else if(rank[u]==6){
//|                    if(k/9==a/9||k%9==a%9){
//|                        int step=(k-a)/d,screens=0;
//|                        for(int j=a+step;j!=k;j+=step)if(b[j]&&++screens>1)break;
//|                        if(screens==1)threat=max(threat,55+price(t)/5);
//|                        else if(d>1&&!screens)shadow=max(shadow,14);
//|                    }
//|                }
//|            }
//|            for(int d=0;d<4;d++){
//|                int k=next[a][d];
//|                if(k<0)continue;
//|                if(!b[k])open++;
//|                else if(side[b[k]]==s&&rank[b[k]]!=6)support+=8;
//|            }
//|            v+=14+min(40,price(t)/15)+center[a]*(late?3:2)+4*open+support;
//|            if(!open)v-=14;
//|            v-=best+(late?second*3/4:second/3)+shadow+threat;
//|            if(late && one>=0){
//|                if(two>=0){
//|                    int wedge=dist[one][two]-iabs(dist[one][a]-dist[two][a]);
//|                    v-=wedge*3;
//|                    if(project){
//|                        int d=chase[(p->p.side==s)+2*(one+N*(two+N*a))];
//|                        v-=(31-d)*(p->len[s]==1?17:5);
//|                    }
//|                }
//|                if(p->len[s]==1){
//|                    int sum=0;
//|                    for(int j=0;j<p->len[them];j++){
//|                        int x=p->loc[them][j];
//|                        sum+=(16-dist[x][a])*(eats[b[x]][t]?6:2);
//|                    }
//|                    v-=sum;
//|                }
//|            }
//|            if(r==6){
//|                int screen=0;
//|                for(int d=0;d<4;d++)for(int j=next[a][d];j>=0;j=next[j][d])if(b[j]){
//|                    if(next[j][d]>=0)screen++;
//|                    break;
//|                }
//|                v+=screen*9;
//|            }
//|        }
//|        score[s]+=v;
//|    }
//|    int diff=score[p->p.side]-score[1-p->p.side];
//|    int score0=utility(diff,mat->scale+26*h);
//|    if(n==4&&!h){
//|        int prior=four_prior(p);
//|        if(iabs(prior)==100)return prior*289;
//|        return (score0+4*prior*280)/5;
//|    }
//|    return score0;
//|}
//|/* Estimate flip safety from the actual bag. The next mover can use
//|   a revealed enemy immediately; a friendly reveal must survive a ply.
//|   Reuse the same distribution until a flip changes it. */
//|typedef struct {Key key;int risk[2][16][3];} Risks;
//|static Risks riskcache[256];
//|static Risks *risks(const Frame *p){
//|    Key k=0;
//|    for(int i=1;i<=14;i++)k^=zb[i][p->p.bag[i]];
//|    Risks *r=&riskcache[k&255];
//|    if(r->key==k)return r;
//|    r->key=k;
//|    for(int t=1;t<=14;t++)for(int j=0;j<2;j++){
//|        int loss=0,risk=0,support=0;
//|        for(int i=1;i<=14;i++)if(p->p.bag[i]){
//|            int count=p->p.bag[i];
//|            if(side[t]==side[i]){
//|                if(!j&&rank[i]!=6)support+=count*12;
//|                continue;
//|            }
//|            if(j?rank[t]==6:eats[t][i])loss+=count*price(i);
//|            if(j?rank[i]==6:eats[i][t])risk+=count*price(t);
//|        }
//|        r->risk[j][t][0]=loss/p->h;
//|        r->risk[j][t][1]=risk/p->h;
//|        r->risk[j][t][2]=support/p->h;
//|    }
//|    return r;
//|}
//|static int flip_order(Frame *p,int a,Risks *r){
//|    int s=p->p.side,score=center[a]*3,loss=0,pressure=0;
//|    for(int d=0;d<4;d++){
//|        int b=next[a][d],t;
//|        if(b<0)continue;
//|        for(int j=0;j<=1;j++){
//|            if(j==1){
//|                while(b>=0&&!p->p.b[b])b=next[b][d];
//|                if(b<0)break;
//|                b=next[b][d];
//|                while(b>=0&&!p->p.b[b])b=next[b][d];
//|                if(b<0)break;
//|            }
//|            t=p->p.b[b];
//|            if(!t||t==DOWN)continue;
//|            const int *v=r->risk[j][t];
//|            if(side[t]==s){
//|                loss=max(loss,v[1]);score+=v[0]/5+v[2];
//|            }else{
//|                loss=max(loss,v[0]);pressure=max(pressure,v[1]);
//|                score-=v[0]/4+v[2];
//|            }
//|        }
//|    }
//|    return score-loss+pressure/4;
//|}
//|static int quiet_order(Frame *p,Move m,int ply){
//|    int key=code(m);
//|    if(kill[ply][0]==key)return 7200;
//|    if(kill[ply][1]==key)return 6700;
//|    int score=5*(center[m.b]-center[m.a]);
//|    int t=p->p.b[m.a],s=p->p.side;
//|    for(int d=0;d<4;d++){
//|        int j=next[m.b][d];if(j<0)continue;
//|        int u=p->p.b[j];
//|        if(eats[t][u])score+=140+price(u)/2;
//|        if(eats[u][t])score-=140+price(t);
//|        j=next[m.a][d];
//|        if(j>=0&&eats[p->p.b[j]][t])score+=200;
//|    }
//|    return score+hist[s][key]/4;
//|}
//|static inline int cap_order(Frame *p,Move m){
//|    return 12000+price(p->p.b[m.b])*5-price(p->p.b[m.a]);
//|}
//|static void update_history(int s,int c,int bonus){
//|    int *v=&hist[s][c];
//|    *v+=bonus-*v*iabs(bonus)/16384;
//|}
//|static void lifted(int ply,int s,int c,int depth,Move *m,int n,const U *board){
//|    if(kill[ply][0]!=c){kill[ply][1]=kill[ply][0];kill[ply][0]=c;}
//|    int v=min(1900,depth*depth*26);
//|    update_history(s,c,v);
//|    for(int i=0;i<n;i++)if(!board[m[i].b])update_history(s,code(m[i]),-v/2);
//|}
//|static inline int normalize(int v,int ply){
//|    return v>29500?v+ply:v< -29500?v-ply:v;
//|}
//|static inline int tt_use(Entry *e,int depth,Key context,int alpha,int beta,int ply){
//|    if(e->context!=context||e->depth<depth)return INF;
//|    int score=normalize(e->score,-ply);
//|    if(!e->flag||(e->flag==1&&score>=beta)||(e->flag==2&&score<=alpha)){
//|        hits++;return score;
//|    }
//|    return INF;
//|}
//|static int search_node(Frame*,int,int,int,int);
//|static int tactical(Frame*,int,int,int,int);
//|
//|/* Interval pruning at chance nodes. A bound is never averaged as an
//|   exact outcome. If it proves a cutoff, return that bound immediately;
//|   otherwise accumulate all weighted outcomes. Include rounding slack. */
//|static int action(Frame *p,Move m,int depth,int alpha,int beta,int ply){
//|    if(m.a!=m.b)return -search_node(push(p,m,0),depth-1,-beta,-alpha,ply+1);
//|    const U *bag=p->p.bag;
//|    int weight=p->p.first?16:p->h,sum=0,rem=weight;
//|    int cost=p->h<=1?1:(p->h<=4||!ply?2:3);
//|    const int kinds[14]={7,14,6,13,1,8,2,9,3,10,4,11,5,12};
//|    for(int i=0;i<14;i++){
//|        int t=kinds[i],w=bag[t];
//|        if(!w||(p->p.first&&t>7))continue;
//|        rem-=w;
//|        int lo=alpha<=-MATE?-INF:max(-INF,((alpha-1)*weight-sum-rem*MATE)/w-1);
//|        int hi=beta>=MATE?INF:min(INF,((beta+1)*weight-sum+rem*MATE)/w+1);
//|        if(lo>=MATE)return alpha;
//|        if(hi<=-MATE)return beta;
//|        int v=-search_node(push(p,m,t),depth-cost,-hi,-lo,ply+1);
//|        if(stopped)return 0;
//|        if(v<=lo)return alpha;
//|        if(v>=hi)return beta;
//|        sum+=v*w;
//|    }
//|    return sum/weight;
//|}
//|/* Tactical continuations are captures and forced reveals, so history before
//|   the next child is irrelevant. The repetition test is made before
//|   probing, and mate distances use a node-relative convention. */
//|typedef struct { Key key; unsigned age; short score; U depth,flag; } QEntry;
//|static QEntry qtt[TT_SIZE];
//|static int tactical(Frame *p,int alpha,int beta,int depth,int ply){
//|    if(poll())return 0;
//|    qnodes++;
//|    if(repeated_frame(p,ply))return 0;
//|    int end=compact_end(p,ply);
//|    if(end!=INF)return end;
//|    QEntry *e=qtt+(p->key&(TT_SIZE-1));
//|    if(e->age==generation&&e->key==p->key&&e->depth==depth){
//|        int score=normalize(e->score,-ply);
//|        if(!e->flag||(e->flag==1&&score>=beta)||(e->flag==2&&score<=alpha)){
//|            hits++;return score;
//|        }
//|    }
//|    Move m[MAXMOVES];
//|    int n=active_moves(p,m,1),stand=can_step(p);
//|    /* A quiet stand-pat is impossible when the only legal actions
//|       are flips. Near the last reveals, resolve this choice here.
//|       The value of a square is the weighted mean of its outcomes. */
//|    if(!n&&depth&&p->h&&p->h<=3&&!can_walk(p)){
//|        int best=-INF;
//|        for(int j=0;j<p->h;j++){
//|            int a=p->covered[j],sum=0;
//|            Move flip={a,a,0};
//|            for(int t=1;t<=14;t++)if(p->p.bag[t]){
//|                int v=-tactical(push(p,flip,t),-INF,INF,depth-1,ply+1);
//|                if(stopped)return 0;
//|                sum+=p->p.bag[t]*v;
//|            }
//|            best=max(best,sum/p->h);
//|            if(best>=beta)break;
//|        }
//|        *e=(QEntry){p->key,generation,normalize(best,ply),depth,best>=beta};
//|        return best;
//|    }
//|    if(!stand&&!n)return -MATE+ply;
//|    if(n&&p->left[1-p->p.side]==1)return MATE-ply-1;
//|    int start=alpha,best=(stand||!depth)?evaluate(p):-INF;
//|    if(n&&depth&&best<beta){
//|        alpha=max(alpha,best);
//|        for(int i=0;i<n;i++)m[i].order=cap_order(p,m[i]);
//|        sort(m,n);
//|        for(int i=0;i<n;i++){
//|            int x=-tactical(push(p,m[i],0),-beta,-alpha,depth-1,ply+1);
//|            if(stopped)return 0;
//|            best=max(best,x);alpha=max(alpha,x);
//|            if(alpha>=beta)break;
//|        }
//|    }
//|    *e=(QEntry){p->key,generation,normalize(best,ply),depth,(n&&depth)?(best>=beta?1:best<=start?2:0):0};
//|    return best;
//|}
//|static int search_node(Frame *p,int depth,int alpha,int beta,int ply){
//|    if(depth<=0)return tactical(p,alpha,beta,6,ply);
//|    if(poll())return 0;
//|    if(repeated_frame(p,ply))return 0;
//|    int end=compact_end(p,ply);
//|    if(end!=INF)return end;
//|    Key key=p->key;
//|    Key context=p->twice^(depth>4?mix(p->once):0);
//|    Entry *e=tt+(key&(TT_SIZE-1));
//|    int pv=-1;
//|    if(e->generation==generation&&e->key==key){
//|        pv=e->code;
//|        int hit=tt_use(e,depth,context,alpha,beta,ply);
//|        if(hit!=INF)return hit;
//|    }
//|    Move m[MAXMOVES],flips[32];
//|    int s=p->p.side,len=active_moves(p,m,0),best=-INF,bestcode=-1,start=alpha;
//|    for(int i=0;i<len;i++){
//|        if(p->p.b[m[i].b]){
//|            if(p->left[1-s]==1)return MATE-ply-1;
//|            m[i].order=cap_order(p,m[i]);
//|        }else m[i].order=quiet_order(p,m[i],ply);
//|    }
//|    if(p->h){
//|        int cap=!len?6:(depth>=4?2:1);
//|        if(p->h<=3)cap=p->h;
//|        cap=min(p->h,cap);
//|        Risks *r=risks(p);
//|        for(int i=0;i<p->h;i++){
//|            int a=p->covered[i],ord=flip_order(p,a,r);
//|            if(a*N+a==pv)ord+=2500;
//|            int j=min(i,cap);
//|            if(i>=cap&&ord<=flips[cap-1].order)continue;
//|            while(j&&flips[j-1].order<ord){flips[j]=flips[j-1];j--;}
//|            flips[j]=(Move){a,a,ord};
//|        }
//|        for(int i=0;i<cap;i++)m[len++]=flips[i];
//|    }
//|    if(!len)return -MATE+ply;
//|    for(int i=0;i<len;i++)if(code(m[i])==pv)m[i].order=50000;
//|    sort(m,len);
//|    for(int i=0;i<len;i++){
//|        int quiet=!p->p.b[m[i].b],v;
//|        if(i&&quiet&&depth>=3&&alpha+1<beta){
//|            int reduction=(i>=4&&m[i].order<300)?1+(i>=9&&depth>=6):0;
//|            v=action(p,m[i],depth-reduction,alpha,alpha+1,ply);
//|            if(!stopped&&v>alpha&&(reduction||v<beta))v=action(p,m[i],depth,alpha,beta,ply);
//|        }else if(quiet&&i>=5&&depth>=3&&m[i].order<300){
//|            v=action(p,m[i],depth-1,alpha,beta,ply);
//|            if(!stopped&&v>alpha)v=action(p,m[i],depth,alpha,beta,ply);
//|        }else v=action(p,m[i],depth,alpha,beta,ply);
//|        if(stopped)return 0;
//|        if(v>best){best=v;bestcode=code(m[i]);}
//|        if(v>alpha)alpha=v;
//|        if(alpha>=beta){
//|            if(quiet)lifted(ply,s,code(m[i]),depth,m,i,p->p.b);
//|            break;
//|        }
//|    }
//|    *e=(Entry){key,context,normalize(best,ply),bestcode,depth,best>=beta?1:best<=start?2:0,generation};
//|    return best;
//|}
//|/* An independent AND/OR check can certify outcomes beyond the complete
//|   databases. Candidate moves can be dropped only for the attacking
//|   player. Each defence and each possible flip must be covered.
//|   No heuristic score, transposition bound or timeout counts as proof. */
//|static int proofNodes,proofLimit,proofStop,usesClass,proofNeed;
//|static int forced(Frame *p,int ply,int depth,int us){
//|    if(++proofNodes>proofLimit||(deadline>0&&!(proofNodes&127)&&MS()>=deadline)){
//|        proofStop=1;return 0;
//|    }
//|    if(repeated_frame(p,ply))return !proofNeed;
//|    int attack=p->p.side==us;
//|    if(!p->left[p->p.side])return !attack;
//|    if(!p->h&&(p->n<=3||(p->n==4&&p->p.quiet<=3))){
//|        int w=p->n==4?quick4(p,4):compact_end(p,ply);
//|        if(w!=INF){usesClass=1;return (attack?w:-w)>=proofNeed;}
//|    }
//|    Move moves[MAXMOVES];
//|    int n=generate(&p->p,moves,1,0);
//|    if(!n)return !attack;
//|    if(!depth)return 0;
//|    Entry *e=tt+(p->key&(TT_SIZE-1));
//|    int hint=e->generation==generation&&e->key==p->key?e->code:-1;
//|    for(int i=0;i<n;i++){
//|        Move m=moves[i];int flip=m.a==m.b;
//|        if(!flip&&p->p.b[m.b]&&p->left[1-p->p.side]==1)return attack;
//|        moves[i].order=code(m)==hint?50000:flip?-200:(!p->p.b[m.b]?quiet_order(p,m,ply):cap_order(p,m));
//|    }
//|    if(attack&&proofNeed&&depth==1&&p->h>=2)return 0;
//|    sort(moves,n);
//|    for(int i=0;i<n;i++){
//|        if(attack&&depth>1&&i>=5)break;
//|        Move m=moves[i];
//|        int win=1;
//|        if(m.a==m.b){
//|            for(int t=1;t<=14;t++)if(p->p.bag[t]&&(!p->p.first||t<=7)){
//|                if(!forced(push(p,m,t),ply+1,depth-1,us)){win=0;break;}
//|            }
//|        }else win=forced(push(p,m,0),ply+1,depth-1,us);
//|        if(proofStop)return 0;
//|        if(attack==win)return win;
//|    }
//|    return !attack;
//|}
//|/* A proof for our move is a lower bound. A matching proof from the
//|   other side, starting at the root and considering ALL our moves,
//|   supplies the upper bound for a forced draw or a forced loss.
//|   At a chance node the bound must hold for every possible reveal. */
//|static int certify(Frame *p,int answer,int depth,int goal){
//|    int us=p->p.side;
//|    Move m={answer/N,answer%N,0};
//|    proofStop=proofNodes=usesClass=0;
//|    proofLimit=goal==1?min(90000,2000+nodes/8):min(36000,900+nodes/20);
//|    proofNeed=goal!=0;
//|    if(goal<0)return forced(p,0,depth,1-us);
//|    if(m.a!=m.b){
//|        if(!forced(push(p,m,0),1,depth-1,us))return 0;
//|    }else{
//|        for(int t=1;t<=14;t++)if(p->p.bag[t]&&(!p->p.first||t<=7)){
//|            if(!forced(push(p,m,t),1,depth-1,us))return 0;
//|        }
//|    }
//|    return goal>0||forced(p,0,depth,1-us);
//|}
//|/* Capturing from five pieces enters a fresh four-man class. Time-box
//|   one remaining candidate, including any covered squares. An exact
//|   expected value of +1 certifies a win for every possible reveal.
//|   Discard incomplete results and reserve time for ordinary search. */
//|static int five_value[N*N],five_mark[N*N];
//|static int fresh_class(Frame *p,int *coords,int *sigma){
//|    int ty[4]={0},j=0;
//|    *sigma=p->p.side;
//|    for(int s=0;s<2;s++)for(int i=0;i<p->len[s];i++){
//|        int a=p->loc[s][i],t=p->p.b[a],u=j++;
//|        *sigma^=a&1;
//|        while(u&&ty[u-1]>t){ty[u]=ty[u-1];coords[u]=coords[u-1];u--;}
//|        ty[u]=t;coords[u]=a;
//|    }
//|    int key=*sigma;for(int i=0;i<4;i++)key=16*key+ty[i];
//|    return key;
//|}
//|static int verify_exchange(Frame *p,const Move *moves,int len,int ms,int *out){
//|    int tryIndex=-1,most=-INF;
//|    for(int i=0;i<len;i++){
//|        Move m=moves[i];int c=code(m);
//|        five_mark[c]=0;
//|        if(!p->p.b[m.b]||m.a==m.b)continue;
//|        if(p->h){
//|            int priority=cap_order(p,m);
//|            if(priority>most){most=priority;tryIndex=i;}
//|            continue;
//|        }
//|        Frame *q=push(p,m,0);
//|        int known=quick4(q,4);
//|        if(known!=INF){
//|            int v=-known;
//|            if(v>0)return c;
//|            five_mark[c]=1;five_value[c]=v?48-MATE:0;continue;
//|        }
//|        /* One reply obtaining a won three-man class refutes this
//|           capture, even when the full four-man table is not ready. */
//|        Move replies[30];int n=active_moves(q,replies,1);
//|        int refuted=0;
//|        for(int j=0;j<n;j++){
//|            Frame *r=push(q,replies[j],0);
//|            if(compact_end(r,2)<0){refuted=1;break;}
//|        }
//|        if(refuted){five_mark[c]=1;five_value[c]=48-MATE;continue;}
//|        int priority=price(p->p.b[m.b])-four_prior(q)*50;
//|        if(priority>most){most=priority;tryIndex=i;}
//|    }
//|    if(tryIndex<0||ms<950)return -1;
//|    Move m=moves[tryIndex];
//|    Frame *q=push(p,m,0);
//|    parity=invariant(&q->p)^(q->h&1);
//|    visits=fresh_nodes=0;
//|    abort4=0;limit4=deadline-max(180,ms/5);
//|    int r=-exact(&q->p,0);
//|    limit4=0;
//|    clear_end();RESET();
//|    out[7]=visits;
//|    if(abort4){abort4=0;return -1;}
//|    int c=code(m);
//|    if(r==UNIT)return c;
//|    five_mark[c]=1;five_value[c]=r==-UNIT?48-MATE:r*28900/UNIT;
//|    return -1;
//|}
//|API int search(const U *s,int ms,const U *history,int count,int *out){
//|    RESET();
//|    init();geometry();init_roles();nodes=stopped=qnodes=hits=0;deadline=MS()+ms;
//|    Pos pos=readpos(s);setup(&pos,history,count);
//|    if(occurrences(&pos)>=2||root_n<5)return -1;
//|    Frame *p=begin(&pos);
//|    project=(!root_h&&root_n<=12&&(ms>=350||chase_ready||ms<0));
//|    static Move moves[MAXMOVES];int len=generate(&pos,moves,1,0);
//|    if(!len)return -1;
//|    if(!++generation){
//|        for(int i=0;i<TT_SIZE;i++){tt[i].generation=0;qtt[i].age=0;}
//|        generation=1;
//|    }
//|    for(int s=0;s<2;s++)for(int i=0;i<N*N;i++)hist[s][i]=0;
//|    for(int i=0;i<MAXPLY;i++)kill[i][0]=kill[i][1]=-1;
//|    Risks *r=p->h?risks(p):0;
//|    out[5]=0;out[6]=0;
//|    for(int i=0;i<len;i++){
//|        Move m=moves[i];
//|        moves[i].order=m.a==m.b?flip_order(p,m.a,r):pos.b[m.b]?cap_order(p,m):quiet_order(p,m,0);
//|
//|        if(m.a!=m.b&&(p->left[1-pos.side]==1||(!p->h&&p->left[1-pos.side]<=4))){
//|            Frame *q=push(p,m,0);
//|            Move reply[36];
//|            if(!q->left[1-pos.side]||(!q->h&&!can_step(q)&&!active_moves(q,reply,1))){
//|                out[0]=MATE-1;out[1]=1;out[2]=1;out[5]=1;return code(m);
//|            }
//|        }
//|    }
//|    sort(moves,len);
//|    out[7]=0;
//|    int late5=p->n==5;
//|    if(late5){
//|        int win=verify_exchange(p,moves,len,ms,out);
//|        if(win>=0){out[0]=MATE-48;out[1]=1;out[2]=1;out[5]=-1;return win;}
//|    }
//|    if(project)init_chase();
//|    int answer=code(moves[0]);out[0]=out[2]=0;
//|    int attempted=0;
//|    for(int depth=1;depth<=24;depth++){
//|        int best=-INF,pick=answer,flips=0;
//|        for(int i=0;i<len;i++){
//|            Move m=moves[i];
//|            if(m.a==m.b){
//|                flips++;
//|                int limit=p->h<=7?7:depth==3?10:depth==4?7:5;
//|                if(depth>=3&&flips>limit)continue;
//|            }
//|            int penalty=0;
//|            if(!pos.b[m.b]){
//|                Pos q=after(&pos,m,0);
//|                if(occurrences(&q)==1)penalty=120;
//|            }
//|            int lo=(depth<=2&&m.a==m.b)?-INF:best;
//|            int v=late5&&five_mark[code(m)]?five_value[code(m)]:action(p,m,depth,lo,INF,0);
//|            if(stopped)break;
//|            if(iabs(v)<29500&&v!=0)v-=penalty;
//|            moves[i].order=v;
//|            if(v>best){best=v;pick=code(m);}
//|            if(best==MATE-1)break;
//|        }
//|        if(stopped)break;
//|        out[0]=best;out[2]=depth;answer=pick;
//|        if((iabs(best)>=MATE-120||(best==0&&p->n<=8&&p->h<=2))&&depth>attempted){
//|            int mag=iabs(best),goal=signum(best);
//|            int bound=mag<=MATE-32?min(9,max(3,depth)):min(11,max(3,MATE-mag+2));
//|            attempted=depth+(goal>0?1:2);
//|            if(certify(p,answer,bound,goal)){
//|                out[5]=goal<0?-3:!goal?-2:usesClass?-1:bound;
//|                out[6]+=proofNodes;break;
//|            }
//|            out[6]+=proofNodes;
//|        }
//|        if(best==MATE-1||MS()>=deadline)break;
//|        sort(moves,len);
//|    }
//|    out[1]=nodes;out[3]=qnodes;out[4]=hits;
//|    return answer;
//|}
