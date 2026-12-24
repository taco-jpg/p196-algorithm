function branchContinuationFixtures(core,branch) {
  "use strict";
  const assert=(b,s)=>{if(!b)throw new Error(s);};
  const copy=x=>JSON.parse(JSON.stringify(x));
  const started=Date.now(),results=[];
  function toy(n,edges,rows) {
    const model={schema:1,period:1,width:n,rotation:0,initialDomains:Array(n).fill(3),
      meta:Array.from({length:n},(_,i)=>["TOY",0,i]),rows:rows||[Array.from({length:n},(_,i)=>i)],
      factors:edges.map((e,i)=>({kind:"table",vars:e,table:[[0,1],[1,0]],tag:["TOY_XOR",i]})),
      adj:Array.from({length:n},()=>[]),counts:{table:edges.length}};
    for(let i=0;i<model.factors.length;i++)for(const v of new Set(model.factors[i].vars))model.adj[v].push(i);
    return model;
  }
  function settled(model) {
    const p=core.runChunk(model,core.initialState(model),null);
    assert(p.stage==="ARC_CONSISTENT_FIXED_POINT","Toy baseline must be nonempty unresolved GAC.");
    return p;
  }
  function complete(model,state,validator) {
    let calls=0;
    while(state.stage==="SEARCHING"&&calls<16){
      state=branch.runSlice(model,state,validator);calls++;
      assert(Date.now()-started<10000,"Fixture10s threshold.");
    }
    assert(state.stage!=="SEARCHING","Toy fixture did not terminate.");
    return state;
  }
  const unsatModel=toy(3,[[0,1],[1,2],[2,0]]);
  const unsatBase=settled(unsatModel);
  const unsatInitial=branch.initialState(unsatModel,unsatBase,{kind:"TOY_ODD_XOR_CYCLE"});
  assert(unsatInitial.propagation.revisions===0&&unsatBase.revisions>0,"Separate counter reset.");
  const unsat=complete(unsatModel,unsatInitial,()=>{throw new Error("Odd XOR cannot reach a complete model.");});
  assert(unsat.stage==="SEARCH_TREE_EXHAUSTED_UNVERIFIED"&&unsat.attempts===2&&
    unsat.failedBranches===2&&unsat.stack.length===0,"Odd XOR branch exhaustion mismatch.");
  assert(JSON.stringify(unsat.events.filter(e=>e.kind==="TRY").map(e=>[e.variable,e.value]))===
    JSON.stringify([[0,0],[0,1]]),"Exact branch partition/order mismatch.");
  assert(JSON.stringify(unsat.propagation.domains)===JSON.stringify(unsatBase.domains),
    "Exhausted root must restore the exact baseline domains.");
  assert(!unsat.mathematicalExclusionClaimed&&!unsat.P196Decided,"No toy theorem or P196 claim.");
  results.push({name:"odd_xor_exhaustion",stage:unsat.stage,attempts:unsat.attempts,failedBranches:unsat.failedBranches});

  let resumed=branch.initialState(unsatModel,unsatBase,{kind:"TOY_RESUME"});
  branch.oneTransition(unsatModel,resumed,null);
  assert(resumed.nextAction==="PROPAGATE"&&resumed.attempts===1,"Decision checkpoint mismatch.");
  resumed=copy(resumed);branch.validateStored(unsatModel,resumed);
  branch.oneTransition(unsatModel,resumed,null);
  assert(resumed.nextAction==="BACKTRACK"&&resumed.failedBranches===1,"Rejected-branch checkpoint mismatch.");
  resumed=copy(resumed);branch.validateStored(unsatModel,resumed);
  resumed=complete(unsatModel,resumed,null);
  assert(JSON.stringify(resumed.events)===JSON.stringify(unsat.events)&&
    resumed.propagation.revisions===unsat.propagation.revisions,"Serialized resume diverged.");
  results.push({name:"serialized_decision_and_backtrack_resume",stage:resumed.stage,events:resumed.events.length});

  const satModel=toy(2,[[0,1]]),satBase=settled(satModel);
  let validatorCalls=0;
  const accepted=complete(satModel,branch.initialState(satModel,satBase,{kind:"TOY_SAT"}),rows=>{
    validatorCalls++;
    assert(JSON.stringify(rows)===JSON.stringify([[0,1]]),"Toy candidate values mismatch.");
    return {physicalAccepted:true,scope:"TOY_ONLY_NOT_A_PHYSICAL_CAP",optionalFlags:false};
  });
  assert(accepted.stage==="PHYSICAL_CANDIDATE_REQUIRES_LEAN"&&validatorCalls===1&&
    accepted.physicalCandidate.validation.optionalFlags===false,"Physical flag retention mismatch.");
  results.push({name:"toy_candidate_validator_and_optional_flag_retention",validatorCalls,
    stage:accepted.stage,actualPhysicalCap:false});

  const rejected=complete(satModel,branch.initialState(satModel,satBase,{kind:"TOY_REJECTION"}),
    ()=>({physicalAccepted:false,scope:"TOY_ONLY"}));
  assert(rejected.stage==="COMPLETE_ASSIGNMENT_VALIDATOR_REJECTED_DIAGNOSE_MODEL"&&
    rejected.attempts===1&&rejected.failedBranches===0,"Validator disagreement must diagnose, not prune.");
  results.push({name:"validator_disagreement_stops_without_search_pruning",stage:rejected.stage});

  let limited=branch.initialState(satModel,satBase,{kind:"TOY_LIMIT"});
  limited.propagation.revisions=branch.LIMITS.revisions;
  limited=branch.runSlice(satModel,limited,null);
  assert(limited.stage==="BOUNDED_BRANCH_PAUSED"&&limited.attempts===0&&limited.coreCalls===0&&
    limited.pauseReason==="FACTOR_REVISION_LIMIT","Exact revision-bound behavior.");
  results.push({name:"revision_bound_no_extra_transition",stage:limited.stage});

  let tampered=branch.initialState(unsatModel,unsatBase,{kind:"TOY_INVALID_FRAME"});
  branch.oneTransition(unsatModel,tampered,null);tampered.stack[0].values=[0,0];
  let refused=false;try{branch.validateStored(unsatModel,tampered);}catch(_){refused=true;}
  assert(refused,"Changed branch partition was not rejected.");
  results.push({name:"changed_checkpoint_partition_rejected",refused});

  const incompleteModel=toy(2,[],[[0],[1]]),incompleteBase=settled(incompleteModel);
  const incomplete=complete(incompleteModel,branch.initialState(incompleteModel,incompleteBase,{kind:"TOY_UNRESOLVED"}),
    ()=>{throw new Error("Incomplete toy rows must not invoke validator.");});
  assert(incomplete.stage==="ROOT_ASSIGNED_BUT_OTHER_ROWS_UNRESOLVED_DIAGNOSE_MODEL",
    "Unresolved nonroot domain must be diagnosed.");
  results.push({name:"fully_assigned_root_with_unresolved_other_rows",stage:incomplete.stage});

  return {schema:"p196.right17.cell_csp.branch_fixtures.v1",status:"PASS",
    results,elapsedMilliseconds:Date.now()-started,physicalWidth17BranchCalls:0,
    nativeSolverCalls:0,LeanBuilds:0,physicalCapFound:false,mathematicalExclusionClaimed:false,
    P196Decided:false};
}