function buildSeamWorkflow(X,G){
 const c=X.config.json,C=X.data_values.constants,old=X.repair_constants.values;
 let w=X.repair_workflow.text;const groups=[];
 function rep(label,a,b,n){const offsets=[];let k=0;while((k=w.indexOf(a,k))>=0){offsets.push(k);k+=a.length;}
  if(n!==undefined&&offsets.length!==n)throw Error(label+" "+offsets.length+" expected "+n);
  if(!offsets.length)throw Error("Missing workflow "+label);
  groups.push({label,before:a,after:b,occurrences:offsets.length,offsets_before_utf16:offsets});w=w.split(a).join(b);}
 const oldBlock=w.match(/          sparse-checkout: \|\n((?:            \/[^\n]+\n)+)/)[1];
 const retained=X.old_sparse_paths.filter(x=>!x.startsWith(old.C11+"/")&&!x.startsWith(old.INPUT_CHECKPOINT+"/")&&!x.startsWith("reports/research/EightFoundationAfterCrop623Intake01/")&&x!==old.WORKFLOW);
 const current=[
 c.workflow,...retained,C.ARTIFACTS.delta.parts_manifest.path,...X.parts_manifest.json.parts.map(b=>b.path),
 ...X.data_values.bundle.map(b=>c.CP+"/"+b.path),
 c.CI+"/STATIC_FILES.json",c.CI+"/plan.json",c.CI+"/hosted_primitive_two_prepare.py",
 C.HELPERS.delta_parts.path,C.HELPERS.delta_content.path,C.ORIGINAL_INTAKE.plan.path,
 ...C.SOURCE_CONTROL_BINDINGS.filter(b=>b.control_path.startsWith(c.CI+"/")).map(b=>b.control_path),
 ...X.static.json.maintenance_files.map(b=>c.CI+"/"+b.path)
 ].sort();
 if(new Set(current).size!==current.length)throw Error("Duplicate sparse path");
 rep("complete exact current sparse inventory",oldBlock,current.map(x=>"            /"+x+"\n").join(""),1);
 const pairs=[
 ["control directory",old.C11,c.CI],["checkpoint identity",old.INPUT_CHECKPOINT,c.CP],
 ["workflow identity",old.WORKFLOW,c.workflow],["CI identity",old.BRANCH.slice("research/".length),c.branch.slice("research/".length)],
 ["checkout identity","e8-postseven-late-foundation624-checkout",c.checkout],
 ["source plan output","postseven_late_foundation62402_source_pins.json","seam_heads_left62401_source_pins.json"],
 ["evidence prefix","postseven_late_foundation62402","seam_heads_left62401"],
 ["source target0","EightBulkPostSevenPrefixRestrictions.lean","EightBulkPhaseSevenLeftCropSeam.lean"],
 ["source target1","EightBulkFifteenPrefixExclusion.lean","EightBulkPhaseSevenSeamHeadRestrictions.lean"],
 ["accepted output root","accepted_foundation624","accepted_left624"],
 ["plan hash",X.repair_outer.pin.sha256,X.outer.pin.sha256],
 ["environment bindings","FOUNDATION","LEFT"],
 ["input context label","Foundation624","LEFT624"],
 ["source labels","PostSeven and Late","Seam and Heads"],
 ["summary labels","PostSeven/Late","Seam/Heads"]
 ];
 for(const [label,a,b]of pairs)if(w.includes(a))rep(label,a,b);
 return {workflow:w,workflowPin:G.textPin(w),groups,runtime_paths:current,retained_runtime_paths:retained};
}
