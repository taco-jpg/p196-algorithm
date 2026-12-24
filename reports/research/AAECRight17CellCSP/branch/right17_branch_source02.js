function right17BranchContinuation(core) {
  "use strict";
  const LIMITS=Object.freeze({milliseconds:120000,revisions:2000000,
    attempts:8192,events:32768,coreCallsPerSlice:16,sliceMilliseconds:5000,
    maximumDepth:17,smallContradictionTraceRecords:10000});
  const assert=(b,s)=>{if(!b)throw new Error(s);};
  const singleton=m=>m!==0&&(m&(m-1))===0;
  const val=m=>31-Math.clz32(m);
  const copy=x=>JSON.parse(JSON.stringify(x));
  function initialState(model,residual,baseReference) {
    assert(core.LIMITS.totalMilliseconds===LIMITS.milliseconds&&
      core.LIMITS.totalRevisions===LIMITS.revisions,"Pinned core budget mismatch.");
    assert(residual.stage==="ARC_CONSISTENT_FIXED_POINT"&&
      residual.queue.length===0&&residual.head===0,"A saved fixed point is required.");
    assert(residual.domains.length===model.initialDomains.length&&
      residual.domains.every((d,i)=>d>0&&(d&~model.initialDomains[i])===0),
      "Residual domains must be nonempty physical subsets.");
    assert(model.rows[0].length<=LIMITS.maximumDepth,"Root branching depth bound.");
    const p=copy(residual);
    p.revisions=0;p.removedValues=0;p.elapsedMilliseconds=0;p.chunks=0;
    p.removalTrace=[];p.contradiction=null;p.examinedCompleteRows=null;p.physicalCandidate=null;
    return {schema:1,stage:"SEARCHING",nextAction:"DECIDE",baseReference:copy(baseReference),
      propagation:p,stack:[],events:[],attempts:0,failedBranches:0,
      exhaustedNodes:0,slices:0,coreCalls:0,maximumDepthReached:0,
      physicalCandidate:null,diagnostic:null,pauseReason:null,
      firstSmallContradiction:null,skippedLargerContradictions:0,
      mathematicalExclusionClaimed:false,LeanResult:"PENDING",P196Decided:false};
  }
  function event(state,record) {
    assert(state.events.length<LIMITS.events,"Bounded branch event journal.");
    state.events.push(record);
  }
  function limited(state) {
    const p=state.propagation;
    if(p.revisions>=LIMITS.revisions)return "FACTOR_REVISION_LIMIT";
    if(p.elapsedMilliseconds>=LIMITS.milliseconds)return "PROPAGATION_TIME_LIMIT";
    if(state.attempts>=LIMITS.attempts&&state.nextAction!=="PROPAGATE")return "BRANCH_ATTEMPT_LIMIT";
    if(state.events.length+2*LIMITS.maximumDepth+4>=LIMITS.events)return "EVENT_LIMIT";
    return null;
  }
  function choose(model,p) {
    let selected=null;
    for(let j=0;j<model.rows[0].length;j++){
      const variable=model.rows[0][j],n=core.popcount(p.domains[variable]);
      if(n<=1)continue;
      const degree=model.adj[variable].length;
      if(selected===null||n<selected.n||
        (n===selected.n&&(degree>selected.degree||
          (degree===selected.degree&&j<selected.j))))
        selected={variable,j,n,degree};
    }
    return selected;
  }
  function orderedValues(mask) {
    const preference=[2,0,9,10];
    const rank=v=>{const k=preference.indexOf(v);return k<0?4+v:k;};
    return core.values(mask).sort((a,b)=>rank(a)-rank(b)||a-b);
  }
  function applyValue(model,state,frame) {
    assert(frame.nextIndex<frame.values.length,"No untried branch value.");
    const value=frame.values[frame.nextIndex++],p=state.propagation,
      old=p.domains[frame.variable],now=1<<value;
    assert((old&now)!==0,"Branch value outside its restored parent domain.");
    assert(p.queue.length===0&&p.inQueue.every(b=>b===0),"Branch parent must be settled.");
    p.domains[frame.variable]=now;
    p.removedValues+=core.popcount(old)-1;
    p.removalTrace.push([frame.variable,old,now,-1]);
    assert(p.removalTrace.length<=core.LIMITS.maxTraceRecords,"Active trail bound.");
    p.queue=[...model.adj[frame.variable]];p.head=0;
    p.inQueue=model.factors.map(()=>0);
    for(const f of p.queue)p.inQueue[f]=1;
    p.stage="PROPAGATING";p.contradiction=null;p.examinedCompleteRows=null;p.physicalCandidate=null;
    state.attempts++;state.maximumDepthReached=Math.max(state.maximumDepthReached,state.stack.length);
    event(state,{kind:"TRY",attempt:state.attempts,depth:state.stack.length,
      variable:frame.variable,column:frame.column,value,
      parentDomain:old,revisions:p.revisions});
    state.nextAction="PROPAGATE";
  }
  function restoreParent(model,state,frame) {
    const p=state.propagation;
    p.domains=frame.parentDomains.slice();
    p.removalTrace=p.removalTrace.slice(0,frame.parentTraceLength);
    p.queue=[];p.head=0;p.inQueue=model.factors.map(()=>0);
    p.stage="ARC_CONSISTENT_FIXED_POINT";p.contradiction=null;
    p.examinedCompleteRows=null;p.physicalCandidate=null;
  }
  function oneTransition(model,state,validateRows) {
    assert(state.schema===1&&state.stage==="SEARCHING","Active branch state required.");
    const reason=limited(state);
    if(reason){state.stage="BOUNDED_BRANCH_PAUSED";state.pauseReason=reason;return;}
    const p=state.propagation;
    if(state.nextAction==="DECIDE"){
      assert(p.stage==="ARC_CONSISTENT_FIXED_POINT","Decision requires fixed point.");
      const selected=choose(model,p);
      if(selected===null){
        const complete=model.rows.every(row=>row.every(v=>singleton(p.domains[v])));
        if(!complete){
          state.stage="ROOT_ASSIGNED_BUT_OTHER_ROWS_UNRESOLVED_DIAGNOSE_MODEL";
          state.diagnostic={root:model.rows[0].map(v=>val(p.domains[v]))};return;
        }
        assert(typeof validateRows==="function","Independent full physical validator required.");
        const rows=model.rows.map(row=>row.map(v=>val(p.domains[v]))),validation=validateRows(rows);
        p.examinedCompleteRows={rows,validation};
        if(validation.physicalAccepted===true){
          state.physicalCandidate={rows,validation,LeanStatus:"NOT_YET_COMPILED"};
          state.stage="PHYSICAL_CANDIDATE_REQUIRES_LEAN";
        }else{
          state.stage="COMPLETE_ASSIGNMENT_VALIDATOR_REJECTED_DIAGNOSE_MODEL";
          state.diagnostic={rows,validation};
        }
        return;
      }
      assert(state.stack.length<LIMITS.maximumDepth,"Root-only decision depth exceeded.");
      const frame={variable:selected.variable,column:selected.j,
        values:orderedValues(p.domains[selected.variable]),nextIndex:0,
        parentDomains:p.domains.slice(),parentTraceLength:p.removalTrace.length};
      state.stack.push(frame);applyValue(model,state,frame);return;
    }
    if(state.nextAction==="PROPAGATE"){
      assert(p.stage==="PROPAGATING","Propagation cursor mismatch.");
      state.propagation=core.runChunk(model,p,validateRows);state.coreCalls++;
      const q=state.propagation;
      if(q.stage==="PROPAGATING")return;
      if(q.stage==="ARC_CONSISTENT_FIXED_POINT"){state.nextAction="DECIDE";return;}
      if(q.stage==="CONTRADICTION_UNVERIFIED"){
        if(state.firstSmallContradiction===null){
          if(q.removalTrace.length<=LIMITS.smallContradictionTraceRecords){
            state.firstSmallContradiction={baseReference:copy(state.baseReference),
              attempt:state.attempts,
              assumptions:state.stack.map(f=>({variable:f.variable,column:f.column,
                value:f.values[f.nextIndex-1]})),
              activeRemovalTrace:copy(q.removalTrace),terminalDomains:q.domains.slice(),
              contradiction:copy(q.contradiction),
              status:"DEPENDENCY_TRACE_FROM_SAVED_BASE_REQUIRES_LEAN_CERTIFICATE"};
          }else state.skippedLargerContradictions++;
        }
        state.failedBranches++;
        event(state,{kind:"REJECTED_BRANCH_UNVERIFIED",attempt:state.attempts,
          depth:state.stack.length,revisions:q.revisions,contradiction:copy(q.contradiction)});
        state.nextAction="BACKTRACK";return;
      }
      if(q.stage==="PHYSICAL_CANDIDATE_REQUIRES_LEAN"){
        state.physicalCandidate=copy(q.physicalCandidate);state.stage=q.stage;return;
      }
      if(q.stage==="COMPLETE_ASSIGNMENT_VALIDATOR_REJECTED_DIAGNOSE_MODEL"){
        state.stage=q.stage;state.diagnostic=copy(q.examinedCompleteRows);return;
      }
      if(q.stage==="BOUNDED_PROPAGATION_PAUSED"){
        state.stage="BOUNDED_BRANCH_PAUSED";state.pauseReason=limited(state)||"CORE_BOUND";
        return;
      }
      throw new Error("Unknown propagation outcome.");
    }
    if(state.nextAction==="BACKTRACK"){
      while(state.stack.length){
        const frame=state.stack[state.stack.length-1];
        restoreParent(model,state,frame);
        if(frame.nextIndex<frame.values.length){applyValue(model,state,frame);return;}
        event(state,{kind:"EXHAUSTED_NODE_UNVERIFIED",depth:state.stack.length,
          variable:frame.variable,column:frame.column,values:frame.values.slice(),
          revisions:state.propagation.revisions});
        state.exhaustedNodes++;state.stack.pop();
      }
      state.stage="SEARCH_TREE_EXHAUSTED_UNVERIFIED";
      state.nextAction="NONE";return;
    }
    throw new Error("Unknown branch cursor.");
  }
  function validateStored(model,state) {
    assert(state.schema===1&&state.stack.length<=LIMITS.maximumDepth,"Stored branch schema/depth.");
    assert(state.events.length<=LIMITS.events&&state.attempts<=LIMITS.attempts,"Stored event/attempt bound.");
    assert(state.propagation.domains.length===model.initialDomains.length,"Stored domain length.");
    assert(state.propagation.domains.every((d,i)=>Number.isInteger(d)&&d>=0&&
      (d&~model.initialDomains[i])===0),"Stored domain subset.");
    const seen=new Set();
    for(const f of state.stack){
      assert(model.rows[0][f.column]===f.variable&&!seen.has(f.variable),"Root-only unique branch frames.");
      seen.add(f.variable);
      assert(f.parentDomains.length===model.initialDomains.length&&
        f.parentDomains.every((d,i)=>Number.isInteger(d)&&d>0&&(d&~model.initialDomains[i])===0),
        "Stored parent domains.");
      assert(JSON.stringify(f.values)===JSON.stringify(orderedValues(f.parentDomains[f.variable]))&&
        Number.isInteger(f.nextIndex)&&f.nextIndex>0&&f.nextIndex<=f.values.length,"Stored branch partition.");
      assert(Number.isInteger(f.parentTraceLength)&&f.parentTraceLength>=0&&
        f.parentTraceLength<=state.propagation.removalTrace.length,"Stored active trail cursor.");
    }
  }
  function runSlice(model,previous,validateRows) {
    validateStored(model,previous);
    const state=copy(previous);
    if(state.stage!=="SEARCHING")return state;
    const started=Date.now(),calls=state.coreCalls;
    while(state.stage==="SEARCHING"&&state.coreCalls-calls<LIMITS.coreCallsPerSlice&&
      Date.now()-started<LIMITS.sliceMilliseconds){
      oneTransition(model,state,validateRows);
    }
    state.slices++;return state;
  }
  function summarized(model,state) {
    return {stage:state.stage,nextAction:state.nextAction,slices:state.slices,
      attempts:state.attempts,failedBranches:state.failedBranches,
      exhaustedNodes:state.exhaustedNodes,depth:state.stack.length,
      maximumDepthReached:state.maximumDepthReached,coreCalls:state.coreCalls,
      propagation:core.summarized(model,state.propagation),eventRecords:state.events.length,
      pauseReason:state.pauseReason,
      retainedSmallContradiction:state.firstSmallContradiction===null?null:
        {attempt:state.firstSmallContradiction.attempt,
          assumptions:state.firstSmallContradiction.assumptions,
          traceRecords:state.firstSmallContradiction.activeRemovalTrace.length},
      skippedLargerContradictions:state.skippedLargerContradictions,rootDomains:model.rows[0].map(v=>core.values(state.propagation.domains[v])),
      physicalCapFound:state.physicalCandidate!==null,mathematicalExclusionClaimed:false,
      LeanResult:"PENDING",P196Decided:false};
  }
  return Object.freeze({LIMITS,initialState,oneTransition,runSlice,summarized,validateStored});
}