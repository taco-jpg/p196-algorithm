function deriveSixProfileInventory(scope,acceptance,nativeCode,additional,baselineBound){
 const groups=[],put=(name,paths)=>groups.push({name,paths,count:paths.length}),modulePath=m=>m.replace(/\./g,"/");
 const controlFiles=JSON.parse(/^CONTROL_FILES=(\[[\s\S]*?\n\])/m.exec(nativeCode)[1]);
 put("controls",controlFiles.map(x=>"controls/"+x).concat(["controls/actual-root-control-review.json","controls/actual-independent-control-review.json"]));
 put("preflight",["preflight.json"]);
 put("foundation_evidence",baselineBound.groups.find(x=>x.name==="foundation_evidence").paths.slice());
 const original=[];
 for(const spec of additional.modules){
  const m=spec.expected.module,prefix="original-additional/"+m+"/";
  original.push("original-inputs/"+m+".provenance.json",prefix+"intake-review.json");
  for(const n of ["manifest","accepted_module","source_member","audit_member","dependency_context","run_identity","native_result"])original.push(prefix+spec[n].member);
  for(const items of [spec.stage_receipts,spec.stage_logs,spec.stage_started])for(const x of items)original.push(prefix+x.member);
  if(spec.cohort_receipt!==null)original.push(prefix+spec.cohort_receipt.member);
  original.push("original-additional-restoration/"+m+".json");
 }
 original.push("original-four-additional-dependencies.json");put("additional_original_evidence",original);
 put("preparation",scope.targets.map(t=>"target-sources/"+modulePath(t.module)+".lean.txt").concat(scope.targets.map((_,i)=>"ImportedAudit"+(i+1)+".lean.txt"),["runtime_manifest.original.json","dependency-context.json","provider-downloads.json"]));
 const attempt=[];
 for(const stage of acceptance.stages)attempt.push("stages/"+stage.name+".started.json","stages/"+stage.name+".json","logs/"+stage.name+".log");
 for(const target of acceptance.accepted)attempt.push("accepted-modules/"+target.module+".json");
 attempt.push("native-attempt-started.json","native-attempt-result.json","accepted-targets.json");put("native_attempt",attempt);
 const collector=[];
 for(const t of scope.targets)for(const role of ["source","audit"])collector.push("original-target-inputs/"+t.module+"/"+role+".lean.txt");
 for(const t of scope.targets)collector.push("actual-target-files/"+modulePath(t.module)+".lean");
 for(const t of acceptance.accepted)collector.push("actual-target-files/"+modulePath(t.module)+".olean");
 for(let i=1;i<=scope.targets.length;i++)collector.push("actual-imported-audits/ImportedAudit"+i+".lean.txt");
 collector.push("actual-context-inventory.json","actual-provider-files/runtime_manifest.json","workflow-logs/r95-affine-nine-consumers-preflight.log","workflow-logs/r95-affine-nine-consumers-preparation.log","workflow-logs/r95-affine-nine-consumers-native.log","actual-run-identity.json","artifact-bindings.json");put("collector",collector);
 const paths=groups.flatMap(x=>x.paths);
 if(new Set(paths).size!==paths.length)throw Error("duplicate derived original path");
 return{groups,paths:paths.slice().sort(),members:paths.length,manifest_pins:paths.length-1,all_original_actions:0,actual_original_member_count:null};
}