function checkCyclePathHeaderFocused(I){
  const s=I.pool[I.roles.source].body,name="recorded_cycle_path",start=s.indexOf("theorem "+name),end=s.indexOf(" := by",start);
  const actual=s.slice(start+("theorem "+name).length,end);
  const expected=" :\n    BackPath (fun p q : Word => (p,q) ∈ localCycleEdges)\n      17 [5,7,12,9,9] [5,7,12,9,9]";
  const pass=actual===expected;
  return {status:pass?"PASS_SOURCE_ONLY_UNCOMPILED":"SOURCE_COMPARISON_FAILED",total:1,passed:pass?1:0,failed:pass?0:1,
    observations:[{name:"path header length17 and root",pass,actual,expected}],whole_replay:false,native:0};
}
