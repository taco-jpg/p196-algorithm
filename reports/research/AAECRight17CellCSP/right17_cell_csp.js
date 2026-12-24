function right17CellCSP(frameData) {
  "use strict";
  const PERIOD=228, WIDTH=17, N=WIDTH+2, BULK=[2,4,8,16,14,10];
  const ALL=(1<<19)-1, DIGITS=(1<<10)-1, EVEN=0x55555, ODD=0x2aaaa;
  const NINE=1<<9, IMAGE=(1<<0)|(1<<9)|(1<<18);
  const LIMITS=Object.freeze({chunkMilliseconds:5000,chunkRevisions:50000,
    totalMilliseconds:120000,totalRevisions:2000000,maxVariables:24000,
    maxFactors:24000,maxTraceRecords:24000*19});
  const FRAMES=JSON.parse(JSON.stringify(frameData));
  const assert=(b,s)=>{if(!b)throw new Error(s);};
  assert(FRAMES.length===76,"Exactly76 original frames required.");
  for(const f of FRAMES){
    assert([f.lowIn,f.highIn].every(x=>x===0||x===1),"Binary literal inlets.");
    assert(f.lowHead0.length===1&&f.lowHead1.length===1,"One low pad.");
    assert(f.highLeft0.length===f.highLeft1.length,"High-left shape.");
    assert(f.highRight0.length===f.highRight1.length,"High-right shape.");
    assert(f.highLeft0.length+f.highRight0.length===1,"One high pad.");
    assert(f.targetLeft.length+f.targetRight.length===1,"One target border.");
    for(const a of [f.lowHead0,f.lowHead1,f.highRight0,f.highRight1])
      assert(a.every(x=>Number.isInteger(x)&&0<=x&&x<=9),"Digit-valued physical pads.");
    assert(f.targetRight.every(x=>Number.isInteger(x)&&0<=x&&x<=18),"Target bounds.");
    assert([f.suffix0,f.suffix1].every(x=>typeof x==="boolean"),"Literal suffix guards.");
  }
  const bit=v=>1<<v;
  function values(mask){const a=[];for(let v=0;v<19;v++)if(mask&bit(v))a.push(v);return a;}
  function singleton(mask){return mask!==0&&(mask&(mask-1))===0;}
  function value(mask){assert(singleton(mask),"Singleton domain required.");return 31-Math.clz32(mask);}
  function popcount(n){let count=0;while(n){n&=n-1;count++;}return count;}
  const NORM=[];
  for(let q=0;q<=18;q++)for(let c=0;c<=1;c++)
    NORM.push([q,c,(q+c)%10,Math.floor((q+c)/10)]);
  const SUM=[];
  for(let a=0;a<=9;a++)for(let b=0;b<=9;b++)SUM.push([a,b,a+b]);

  function build(options) {
    options=Object.assign({highNonNine:true,lowParity:true,lowNineImage:true,
      lowNinePair:true,exactNine:false,exactNineGate:null},options||{});
    if(options.exactNine){
      const g=options.exactNineGate;
      assert(g&&g.status==="PASS"&&g.source_sha256===
        "9e5f07a2f131eff5a83174ca8b7e13963fe6991ad84d7f5f6a8ca23d21dbb217"&&
        /^[a-f0-9]{64}$/.test(g.receipt_sha256||"")&&
        /^[a-f0-9]{64}$/.test(g.object_sha256||""),
        "New exact-nine rule needs a separately verified actual Lean gate.");
    }
    const domains=[],meta=[],factors=[],adj=[],rows=[],lowCarries=[],highCarries=[];
    function variable(mask,tag){
      assert(Number.isInteger(mask)&&mask>0&&(mask&~ALL)===0,"Invalid initial domain.");
      const id=domains.length;domains.push(mask);meta.push(tag);adj.push([]);return id;
    }
    const constants=Array.from({length:19},(_,v)=>variable(bit(v),["constant",v]));
    function add(kind,vars,table,tag){
      const id=factors.length;
      factors.push({kind,vars,table:table||null,tag});
      for(const v of new Set(vars))adj[v].push(id);
      return id;
    }
    for(let t=0;t<PERIOD;t++)
      rows.push(Array.from({length:WIDTH},(_,j)=>variable(ALL,["R",t,j])));
    for(let t=0;t<PERIOD;t++){
      const f=FRAMES[t%76],u=BULK[t%6],c=Math.floor(u/10),
        d=(u+c)%10,v=BULK[(t+1)%6],next=(t+1)%PERIOD,
        h=f.highLeft0.length,m=f.targetLeft.length;
      assert(h===(t%2===0?1:0),"Exact original high/low clock mismatch.");
      const q=[constants[u],constants[u],...rows[t]];
      const lc=Array.from({length:N+1},(_,i)=>variable(i===0?bit(c):3,["L",t,i]));
      const hc=Array.from({length:N+1},(_,i)=>variable(i===N?bit(f.highIn):3,["H",t,i]));
      lowCarries.push(lc);highCarries.push(hc);
      const ld=Array.from({length:N},(_,i)=>variable(DIGITS,["lowDigit",t,i]));
      const hd=Array.from({length:N},(_,i)=>variable(DIGITS,["highDigit",t,i]));
      for(let i=0;i<N;i++){
        add("norm",[q[i],lc[i],ld[i],lc[i+1]],null,["low",t,i]);
        add("norm",[q[i],hc[i+1],hd[i],hc[i]],null,["high",t,i]);
      }
      domains[lc[N]]=(f.suffix0?1:0)|(f.suffix1?2:0);
      assert(domains[lc[N]]!==0,"Literal phase has no accepted suffix branch.");
      function pad(a0,a1,role){
        if(a0===a1)return constants[a0];
        const x=variable(bit(a0)|bit(a1),[role,t]);
        add("table",[lc[N],x],[[0,a0],[1,a1]],[role,t]);return x;
      }
      const loPad=pad(f.lowHead0[0],f.lowHead1[0],"lowPad");
      const low=[...ld,loPad];
      const high=h===1?[constants[d],...hd]:
        [...hd,pad(f.highRight0[0],f.highRight1[0],"endPad")];
      const target=[...Array(m).fill(constants[v]),constants[v],constants[v],
        ...rows[next],...f.targetRight.map(x=>constants[x])];
      assert(low.length===N+1&&high.length===N+1&&target.length===N+1,"Exact operand/target lengths.");
      for(let i=0;i<N+1;i++)add("sum",[low[i],high[i],target[i]],null,["output",t,i]);
      if(h===1&&options.highNonNine){
        for(let j=0;j<WIDTH-1;j++)add("highNonNine",
          [rows[t][j],rows[t][j+1],rows[next][m===1?j:j+1]],null,["highNonNine",t,j]);
      }
      if(h===0)for(let j=0;j<WIDTH-2;j++){
        const k=m===1?j:j+1;
        if(options.lowParity)add("lowParity",[rows[t][j],rows[t][j+2],rows[next][k]],null,["lowParity",t,j]);
        if(options.lowNineImage)add("lowNineImage",[rows[t][j+1],rows[next][k]],null,["lowNineImage",t,j]);
        if(options.lowNinePair)add("lowNinePair",
          [rows[t][j+1],rows[t][j+2],rows[next][k],rows[next][k+1]],null,["lowNinePair",t,j]);
        if(options.exactNine)add("exactNine",
          [rows[t][j],rows[t][j+1],rows[t][j+2],rows[next][k]],null,["exactNine",t,j]);
      }
    }
    assert(domains.length<=LIMITS.maxVariables,"Variable structural bound.");
    assert(factors.length<=LIMITS.maxFactors,"Factor structural bound.");
    const counts={};for(const f of factors)counts[f.kind]=(counts[f.kind]||0)+1;
    return {schema:1,period:PERIOD,width:WIDTH,rotation:0,options,initialDomains:domains,
      meta,factors,adj,rows,lowCarries,highCarries,counts,
      fullPhysicalEdges:PERIOD,optionalGenuineStrictLexFilters:false,
      importedSATModel:false,originalCNFIdentityClaimed:false};
  }

  function support(f,domains) {
    const D=f.vars.map(v=>domains[v]),S=Array(D.length).fill(0);
    if(D.some(d=>d===0))return S;
    if(f.kind==="norm"||f.kind==="sum"||f.kind==="table"){
      const table=f.kind==="norm"?NORM:f.kind==="sum"?SUM:f.table;
      outer:for(const tuple of table){
        for(let k=0;k<D.length;k++){
          if(!(D[k]&bit(tuple[k])))continue outer;
          for(let l=0;l<k;l++)if(f.vars[l]===f.vars[k]&&tuple[l]!==tuple[k])continue outer;
        }
        for(let k=0;k<D.length;k++)S[k]|=bit(tuple[k]);
      }
      return S;
    }
    if(f.kind==="highNonNine"||f.kind==="lowParity"){
      for(const a of values(D[0]))for(const b of values(D[1])){
        let outputs;
        if(a===9||b===9)outputs=D[2];
        else if(f.kind==="highNonNine")
          outputs=D[2]&bit((b+Math.floor(a/10))%10+(a+Math.floor(b/10))%10);
        else outputs=D[2]&((Math.floor(a/10)+Math.floor(b/10))%2?ODD:EVEN);
        if(outputs){S[0]|=bit(a);S[1]|=bit(b);S[2]|=outputs;}
      }
      return S;
    }
    if(f.kind==="lowNineImage"){
      const ordinary=D[0]&~NINE,nineOutputs=D[1]&IMAGE;
      return [ordinary|((D[0]&NINE)&&nineOutputs?NINE:0),
        ordinary?D[1]:nineOutputs];
    }
    if(f.kind==="lowNinePair"){
      const leftEscape=D[0]&~NINE,rightEscape=D[1]&~NINE,
        common=D[2]&D[3],escape=leftEscape||rightEscape;
      return [leftEscape|((D[0]&NINE)&&(rightEscape||common)?NINE:0),
        rightEscape|((D[1]&NINE)&&(leftEscape||common)?NINE:0),
        escape?D[2]:common,escape?D[3]:common];
    }
    if(f.kind==="exactNine"){
      const middleEscape=D[1]&~NINE;
      if(!(D[1]&NINE))return D.slice();
      let leftSupport=0,rightSupport=0,outputSupport=0;
      for(const a of values(D[0]))for(const c of values(D[2])){
        const allowed=(a===9||c===9)?D[3]:
          D[3]&bit(18-9*(Math.floor(a/10)+Math.floor(c/10)));
        if(allowed){leftSupport|=bit(a);rightSupport|=bit(c);outputSupport|=allowed;}
      }
      return [middleEscape?D[0]:leftSupport,
        middleEscape|(outputSupport?NINE:0),
        middleEscape?D[2]:rightSupport,middleEscape?D[3]:outputSupport];
    }
    throw new Error("Unknown physical or accepted-cut factor.");
  }
  function initialState(model) {
    return {schema:1,stage:"PROPAGATING",domains:model.initialDomains.slice(),
      queue:model.factors.map((_,i)=>i),head:0,inQueue:model.factors.map(()=>1),
      revisions:0,removedValues:0,elapsedMilliseconds:0,chunks:0,
      removalTrace:[],contradiction:null,examinedCompleteRows:null,
      physicalCandidate:null,mathematicalExclusionClaimed:false,
      LeanResult:"PENDING",P196Decided:false};
  }
  function summarized(model,state) {
    const cellCounts={},allCounts={};let cellSingletons=0;
    for(let i=0;i<state.domains.length;i++){
      const n=popcount(state.domains[i]);allCounts[n]=(allCounts[n]||0)+1;
    }
    for(const row of model.rows)for(const v of row){
      const n=popcount(state.domains[v]);cellCounts[n]=(cellCounts[n]||0)+1;
      if(n===1)cellSingletons++;
    }
    return {stage:state.stage,variables:model.initialDomains.length,
      factors:model.factors.length,factorCounts:model.counts,
      revisions:state.revisions,removedValues:state.removedValues,
      elapsedMilliseconds:state.elapsedMilliseconds,chunks:state.chunks,
      pendingFactors:state.queue.length-state.head,cellDomainHistogram:cellCounts,
      allDomainHistogram:allCounts,singletonCells:cellSingletons,
      wholePhysicalCapFound:state.physicalCandidate!==null,
      contradiction:state.contradiction,
      mathematicalExclusionClaimed:false,LeanResult:state.LeanResult,
      P196Decided:false};
  }
  function runChunk(model,previous,validateRows) {
    assert(previous.schema===1,"Wrong propagation state version.");
    assert(previous.domains.length===model.initialDomains.length,"Domain length mismatch.");
    assert(previous.inQueue.length===model.factors.length,"Queue membership length mismatch.");
    assert(previous.head===0&&previous.queue.every(i=>Number.isInteger(i)&&i>=0&&i<model.factors.length),
      "Invalid persisted queue cursor.");
    const queued=new Set(previous.queue);
    assert(queued.size===previous.queue.length&&previous.inQueue.every((b,i)=>b===(queued.has(i)?1:0)),
      "Queue membership does not match the persisted factor list.");
    assert(Number.isInteger(previous.revisions)&&previous.revisions>=0&&
      previous.revisions<=LIMITS.totalRevisions,"Invalid cumulative revision count.");
    assert(Number.isFinite(previous.elapsedMilliseconds)&&previous.elapsedMilliseconds>=0,
      "Invalid cumulative elapsed threshold.");
    assert(previous.removalTrace.length<=LIMITS.maxTraceRecords,"Persisted trace exceeds its bound.");
    assert(previous.domains.every((d,i)=>Number.isInteger(d)&&d>=0&&(d&~model.initialDomains[i])===0),
      "A persisted domain expanded outside the physical initial bounds.");
    assert(previous.stage!=="PROPAGATING"||previous.domains.every(d=>d>0),
      "A live propagation state cannot contain an unreported empty domain.");
    const state=JSON.parse(JSON.stringify(previous));
    if(state.stage!=="PROPAGATING")return state;
    const started=Date.now();let completed=0;
    while(state.head<state.queue.length&&completed<LIMITS.chunkRevisions&&
      Date.now()-started<LIMITS.chunkMilliseconds&&
      state.revisions<LIMITS.totalRevisions&&
      state.elapsedMilliseconds+Date.now()-started<LIMITS.totalMilliseconds){
      const fid=state.queue[state.head++];state.inQueue[fid]=0;
      const f=model.factors[fid],S=support(f,state.domains);
      state.revisions++;completed++;
      for(let k=0;k<f.vars.length;k++){
        const v=f.vars[k],old=state.domains[v],now=old&S[k];
        if(now===old)continue;
        state.domains[v]=now;state.removedValues+=popcount(old)-popcount(now);
        assert(state.removalTrace.length<LIMITS.maxTraceRecords,"Removal trace structural bound.");
        state.removalTrace.push([v,old,now,fid]);
        if(now===0){
          state.contradiction={factor:fid,variable:v,tag:f.tag,
            factorVariables:f.vars.slice(),domainsAtFailure:f.vars.map(x=>state.domains[x]),
            status:"COMPUTATIONAL_CONTRADICTION_REQUIRES_LEAN_TRACE_CERTIFICATE"};
          state.stage="CONTRADICTION_UNVERIFIED";break;
        }
        for(const neighbour of model.adj[v]){
          if(neighbour!==fid&&!state.inQueue[neighbour]){
            state.queue.push(neighbour);state.inQueue[neighbour]=1;
          }
        }
      }
      if(state.contradiction)break;
    }
    state.elapsedMilliseconds+=Date.now()-started;state.chunks++;
    if(!state.contradiction&&state.head===state.queue.length){
      state.stage="ARC_CONSISTENT_FIXED_POINT";
      const allRowsSingleton=model.rows.every(row=>row.every(v=>singleton(state.domains[v])));
      if(allRowsSingleton){
        const rows=model.rows.map(row=>row.map(v=>value(state.domains[v])));
        assert(typeof validateRows==="function","Independent full228 validator required.");
        const validation=validateRows(rows);
        state.examinedCompleteRows={rows,validation};
        if(validation.physicalAccepted===true){
          state.physicalCandidate={rows,validation,LeanStatus:"NOT_YET_COMPILED"};
          state.stage="PHYSICAL_CANDIDATE_REQUIRES_LEAN";
        }else state.stage="COMPLETE_ASSIGNMENT_VALIDATOR_REJECTED_DIAGNOSE_MODEL";
      }
    }else if(!state.contradiction&&(state.revisions>=LIMITS.totalRevisions||
      state.elapsedMilliseconds>=LIMITS.totalMilliseconds)){
      state.stage="BOUNDED_PROPAGATION_PAUSED";
    }
    state.queue=state.queue.slice(state.head);state.head=0;
    return state;
  }
  return Object.freeze({PERIOD,WIDTH,N,BULK:BULK.slice(),LIMITS,
    build,initialState,runChunk,summarized,support,values,popcount});
}
