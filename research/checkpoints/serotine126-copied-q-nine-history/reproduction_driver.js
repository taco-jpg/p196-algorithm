
const Q=[7,4,9,9,9,1,9,9,9,17,9,6,1,10,4,4,10,1,6,9,17,9,9,9,1,9,9,9,4,7];
function copiedTarget(M){if(!Number.isInteger(M)||M<34)throw Error("Spacing must be at least34");return [...Q,...Array(M-30).fill(0),...Q];}
function selectGuidance(kind,prefix11,prefix12){
 const chain=prefix12.find(x=>x.a===6).chain;
 if(!kind)return null;
 if(kind==="prefix11_all")return prefix11.chain;
 if(kind==="prefix12_all")return chain;
 if(kind==="late4_strict")return chain.map((x,i)=>i<=5?{prefix:x.prefix}:x);
 if(kind==="late4_prefix_only")return chain.map((x,i)=>i<=5?{prefix:x.prefix}:{prefix:x.prefix,preceding_transition:{...x.preceding_transition,low_carry:null,high_carry:null}});
 if(kind==="late4_prefix_full_clock")return chain.map((x,i)=>i===0?x:{prefix:x.prefix,preceding_transition:{prefix:i<=5?[]:x.preceding_transition.prefix,growth:x.preceding_transition.growth,low_carry:null,high_carry:null}});
 throw Error("Unknown guidance");
}
function makeRuntime(base,supplement,patches,variant){
 const body=buildInverseSource(base,patches,variant);
 return new Function(body+"\n"+supplement+"\nreturn {inverseFoldedRows,newSearchState,advanceSearch,foldedStep,canonicalResidueZeroSplit,numericCertificate};")();
}
function runToStop(lib,state,rootInverse=null){
 while(state.status==="RUNNING")state=lib.advanceSearch(state,5000,20000,rootInverse);
 return state;
}
function runConfiguration(config,base,supplement,patches,prefix11,prefix12){
 const lib=makeRuntime(base,supplement,patches,config.inverse_variant);
 let state=lib.newSearchState(copiedTarget(config.spacing),9,config.node_cap||20000,20000);
 state.guidance=selectGuidance(config.guidance,prefix11,prefix12);
 let rootInverse=null;
 if(config.inverse_variant==="descending"||config.inverse_variant==="high_carry"){
  const original=makeRuntime(base,supplement,patches,"ascending");
  rootInverse=original.inverseFoldedRows(state.target,20000);rootInverse.rows.reverse();
 }
 state=runToStop(lib,state,rootInverse);
 return state;
}
// No search executes when this file is loaded. Call runConfiguration explicitly.
// The historical deferred-branch run is recorded in OBSERVED_RESULTS.json; the
// following helper preserves its actual scheduling, including removal of the
// temporarily exhausted root memo entry before resuming its deferred branch.
function finishWithDeferredWideBranch(state,lib){
 if(state.status!=="NODE_CAP_REACHED"||state.stack.length!==3)throw Error("Unexpected defer boundary");
 const root=state.stack[0],deferred=state.stack.slice(1),rootKey=root.depth+"|"+root.row.join(",");
 state.stack=[root];state.status="RUNNING";state.maxNodes=40000;
 state=runToStop(lib,state);
 state.memo=state.memo.filter(k=>k!==rootKey);state.exhausted--;
 root.index=root.rows.length;state.stack=[root,...deferred];state.status="RUNNING";
 return runToStop(lib,state);
}
