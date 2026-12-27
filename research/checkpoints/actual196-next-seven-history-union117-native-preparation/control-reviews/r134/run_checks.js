function runNative117Review(I,H,C){
 const A=C.assignment,R=C.regions;
 const results={
  restoration:C.restoration(I.restoration,H),
  data:C.data(I.data,H),
  snapshot_models:C.models(I.data.files),
  runtime_frames:C.frames(I.runtime,H,R,A),
  runtime_bindings:C.runtimeBindings(I.runtime,H,A),
  current_binding:C.binding(I.binding,H)
 };
 for(const [k,v]of Object.entries(results))if(v.checks_failed!==0)throw Error("Current review failed "+k+": "+JSON.stringify(v.checks.filter(x=>!x.passed)));
 return {schema:"p196-native117-independent-current-checks-v1",status:"PASS",checks_passed:Object.values(results).reduce((n,r)=>n+r.checks_passed,0),checks_failed:0,components:results,
  qualification:"Current independent source/metadata control only. Author132/315/414/135 counters are separate. No native process, accepted proof replay, original/log/opaque access, workflow or ref mutation."};
}
