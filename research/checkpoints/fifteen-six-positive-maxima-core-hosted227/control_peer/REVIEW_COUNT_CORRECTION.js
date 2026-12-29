function review227CountSuccessor(oldFiles,files,descriptor,readback,wholeBindings,prior,held,packetPins,H) {
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
 const ce=(a,b)=>eq(canon(a),canon(b));
 const clone=v=>JSON.parse(JSON.stringify(v)),pin=v=>({bytes:v.bytes,sha256:v.sha256,git_blob_sha1:v.git_blob_sha1,mode:v.mode});
 const currentPins=Object.fromEntries(wholeBindings.map(x=>[x.path,pin(x)]));
 const changed=Object.keys(oldFiles).filter(p=>files[p]!==oldFiles[p]);
 const expected=["CURRENT_ACCOUNTING_OBSERVATION.json","PRESERVED_HISTORY.json","ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json","EXACT_CONTROLLER_DELTA.json","LATE_ROOT_ACCOUNTING_AND_SOURCE_PUBLICATION.json","EXACT_LATE_ROOT_BINDING_DELTA.json","AUTHOR_CONTROL_OBSERVATIONS.json","AUTHOR_CONTROL_REPORT.json"];
 check("exact nine changed effective metadata paths",ce(changed.slice().sort(),expected.slice().sort()));
 check("all72 original effective paths retained",Object.keys(oldFiles).length===72&&Object.keys(oldFiles).every(p=>typeof files[p]==="string"));
 check("exact82 current whole bodies and10 additional evidence bodies",Object.keys(files).length===82&&Object.keys(files).filter(p=>!(p in oldFiles)).length===10);
 const readRows=Object.fromEntries(readback.members.map(x=>[x.path,x]));
 check("current descriptor/readback exact member name sets",ce(Object.keys(descriptor.manifest).sort(),Object.keys(files).sort())&&ce(Object.keys(readRows).sort(),Object.keys(files).sort()));
 for(const b of wholeBindings)check("current whole binding "+b.path,eq(pin(b),pin(descriptor.manifest[b.path]))&&eq(pin(b),pin(readRows[b.path])));
 check("current whole carrier and readback descriptor joins",eq(descriptor.complete_carrier,packetPins.carrier)&&eq(descriptor.whole_readback,packetPins.readback)&&eq(pin(readback.carrier),packetPins.carrier)&&readback.carrier.whole_readback===true);
 const correction=JSON.parse(files["EXACT_ADMISSION_CHECK_COUNT_DELTA.json"]);
 check("two primary count corrections across nine complete documents",correction.primary_values===2&&correction.changed_effective_paths===9&&correction.documents.length===9&&ce(correction.documents.map(d=>d.path).sort(),expected.slice().sort()));
 function apply(raw,ops,reverse) {
  let value=JSON.parse(raw);
  const get=path=>path.reduce((x,k)=>x[k],value);
  for(const op of reverse?[...ops].reverse():ops) {
   const kind=reverse?(op.operation==="add"?"remove":op.operation==="remove"?"add":"replace"):op.operation;
   const before=reverse?op.after:op.before,after=reverse?op.before:op.after;
   if(op.path.length===0){if(kind!=="replace"||!ce(value,before))throw Error("Root replacement preimage mismatch");value=clone(after);continue;}
   const parent=get(op.path.slice(0,-1)),key=op.path.at(-1),exists=Object.prototype.hasOwnProperty.call(parent,key);
   if(kind==="add"){if(exists)throw Error("Added key already exists");parent[key]=clone(after);}
   else if(kind==="remove"){if(!exists||!ce(parent[key],before))throw Error("Removal preimage mismatch");if(Array.isArray(parent))parent.splice(key,1);else delete parent[key];}
   else if(kind==="replace"){if(!exists||!ce(parent[key],before))throw Error("Replacement preimage mismatch");parent[key]=clone(after);}
   else throw Error("Unknown operation");
  }
  return value;
 }
 let leafOperations=0;
 for(const d of correction.documents) {
  leafOperations+=d.operations.length;
  check("correction before whole pin "+d.path,eq(H.fingerprint(oldFiles[d.path]),d.before));
  check("correction after whole pin "+d.path,eq(currentPins[d.path],d.after));
  check("correction complete forward "+d.path,JSON.stringify(apply(oldFiles[d.path],d.operations,false),null,2)+"\n"===files[d.path]);
  check("correction complete inverse "+d.path,JSON.stringify(apply(files[d.path],d.operations,true),null,2)+"\n"===oldFiles[d.path]);
 }
 check("exact164 dependent JSON leaf operations",leafOperations===164);
 const primary=correction.documents.find(d=>d.path==="CURRENT_ACCOUNTING_OBSERVATION.json");
 check("primary225 exact45 to44 and226 exact44 to45",eq(primary.operations,[
  {path:["latest_Root_observation","actual_admissions",0,"Root_actual_checks"],operation:"replace",before:45,after:44},
  {path:["latest_Root_observation","actual_admissions",1,"Root_actual_checks"],operation:"replace",before:44,after:45}
 ]));
 const delta=JSON.parse(files["EXACT_CONTROLLER_DELTA.json"]),oldDelta=JSON.parse(oldFiles["EXACT_CONTROLLER_DELTA.json"]);
 const late=JSON.parse(files["EXACT_LATE_ROOT_BINDING_DELTA.json"]);
 check("all16 runner and7 workflow inverse groups unchanged",eq(delta.runner_groups,oldDelta.runner_groups)&&eq(delta.workflow_groups,oldDelta.workflow_groups)&&delta.runner_groups.length===16&&delta.workflow_groups.length===7);
 check("three unaffected baseline metadata inverses unchanged",eq(delta.metadata.slice(0,3),oldDelta.metadata.slice(0,3)));
 function ordered(v,order){if(Array.isArray(v))return v.map((x,i)=>ordered(x,order[i]));if(v&&typeof v==="object"){const out={};for(const k of Object.keys(order))out[k]=ordered(v[k],order[k]);return out;}return v;}
 function joined(raw,d,reverse){const value=apply(raw,d.operations,reverse),order=reverse?d.before_key_order:d.after_key_order;if(!ce(value,order))throw Error("Full metadata target mismatch");return JSON.stringify(ordered(value,order),null,2)+"\n";}
 for(const d of delta.metadata.slice(3)) {
  check("affected baseline metadata before pin "+d.after_path,eq(H.fingerprint(files[d.before_path]),d.before));
  check("affected baseline metadata after pin "+d.after_path,eq(currentPins[d.after_path],d.after));
  check("affected baseline metadata exact forward "+d.after_path,joined(files[d.before_path],d,false)===files[d.after_path]);
  check("affected baseline metadata exact inverse "+d.after_path,joined(files[d.after_path],d,true)===files[d.before_path]);
 }
 for(const d of late.documents) {
  const previous="history/pre_late_Root_accounting/"+d.path;
  check("affected late metadata before pin "+d.path,eq(currentPins[previous],d.before));
  check("affected late metadata after pin "+d.path,eq(currentPins[d.path],d.after));
  check("affected late metadata exact forward "+d.path,joined(files[previous],d,false)===files[d.path]);
  check("affected late metadata exact inverse "+d.path,joined(files[d.path],d,true)===files[previous]);
 }
 check("composed delta exact late correction pin",eq(delta.late_Root_binding,currentPins["EXACT_LATE_ROOT_BINDING_DELTA.json"]));
 const input=JSON.parse(files["INPUT_BINDINGS.json"]),template=JSON.parse(files["ACTIVATION.TEMPLATE.json"]);
 for(const[k,path]of Object.entries(input.pin_paths))check("current input pin "+k,eq(input.pins[k],currentPins[path]));
 for(const[k,path]of Object.entries({runner:"HOSTED_RUNNER.py",workflow:"HOSTED_WORKFLOW.yml.txt",template:"ACTIVATION.TEMPLATE.json",inputs:"INPUT_BINDINGS.json",closed_manifest:"CLOSED_ACCEPTED_OBJECT_MANIFEST.json",historical_identity51:"ACCEPTED_OBJECT_IDENTITIES_51.json",graph:"SOURCE_IMPORT_CLOSURE.json",exact_controller_delta:"EXACT_CONTROLLER_DELTA.json",exact_late_Root_binding_delta:"EXACT_LATE_ROOT_BINDING_DELTA.json",author_report:"AUTHOR_CONTROL_REPORT.json",observations:"AUTHOR_CONTROL_OBSERVATIONS.json",count_correction:"ADMISSION_CHECK_COUNT_AMENDMENT.json"}))
  check("descriptor operative pin "+k,eq(descriptor[k],currentPins[path]));
 const unchangedCritical=["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt","source/OneEightLow111FifteenSixPositiveMaxima.lean.txt","source/OneEightLow111FifteenSixPositiveMaximaAudit.lean.txt","ACCEPTED_OBJECT_IDENTITIES_51.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","SOURCE_IMPORT_CLOSURE.json","STANDARD_LIBRARY_PINS.json","PUBLIC_EVIDENCE_EXPORT.py","reference/SHARED_LEAF_FAILURE_EXCERPT.py","CURRENT_IDENTITY_CONTINUITY.json","reference/actual221/LEAN_VERIFICATION.redacted.json","reference/actual221/ROOT_COMPONENT_ADMISSION.json","reference/actual221/OBJECT_TRANSPORT.json","reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json","QUERY_INVENTORY.json","COUNT_JOIN_EVIDENCE.json"];
 for(const p of unchangedCritical)check("unchanged protected whole body "+p,files[p]===oldFiles[p]);
 check("all63 unchanged effective original bodies remain byte-exact",Object.keys(oldFiles).filter(p=>!expected.includes(p)).length===63&&Object.keys(oldFiles).filter(p=>!expected.includes(p)).every(p=>files[p]===oldFiles[p]));
 const currentObservation=JSON.parse(files["CURRENT_ACCOUNTING_OBSERVATION.json"]),latest=JSON.parse(files["LATE_ROOT_ACCOUNTING_AND_SOURCE_PUBLICATION.json"]);
 for(const n of [225,226]) {
  const path="reference/count_correction/ROOT"+n+"_ADMISSION.json",raw=held["admission"+n],admission=JSON.parse(raw),row=latest.actual_admissions.find(x=>x.scope===n);
  check("actual saved admission whole equality "+n,files[path]===raw);
  check("actual current admission count "+n,row.Root_actual_checks===admission.root_independent_checks.length&&row.Root_actual_checks===(n===225?44:45));
  check("actual admission pointer and unchanged charge "+n,row.admission===H.fingerprint(raw).git_blob_sha1&&row.wrapper_seconds===admission.cost.actual_whole_wrapper_seconds&&row.already_counted_once===true);
 }
 check("same current latest observation in accounting and inputs",eq(currentObservation.latest_Root_observation,latest)&&eq(input.accounting.late_Root_observation,latest));
 check("preparation lower bound5553 and exact total unknown retained",currentObservation.known_lower_bound_seconds==="5553.3050077439926"&&currentObservation.exact_total_seconds===null&&currentObservation.old70705==="INTERRUPTED_UNKNOWN"&&currentObservation.unknown_remainder==="UNQUANTIFIED"&&input.accounting.exact_total===null);
 check("historical pending223 observation explicitly historical only",currentObservation.pending223.historical_only===true&&currentObservation.pending223.wrapper_cost_seconds===null&&input.accounting.pending223.historical_only===true);
 check("fresh input authority remains unset",Object.values(input.authority).every(x=>x===null));
 check("template remains disabled and fresh claim/grant uncreated",template.enabled===false&&["activation_id","task","approved_task_id","approved_preparation_commit","current_control_review_pin"].every(k=>template[k]===null));
 check("fresh operative totals remain null",template.prior_accounting.prior_consumed_seconds===null&&template.prior_accounting.all_column50_seconds===null&&template.prior_accounting.all_column50_known_lower_bound_seconds===null);
 check("descriptor fresh authority unset",["current_genuine_control_peer","current_independent_review","current_claim","current_grant","activation_id","operative_accounting"].every(k=>descriptor[k]===null));
 check("current identity797 retained without rewriting516 baseline",descriptor.current_identity.actual_current_agent===797&&descriptor.current_identity.historical_executed221_agent===516&&files["CURRENT_IDENTITY_CONTINUITY.json"]===oldFiles["CURRENT_IDENTITY_CONTINUITY.json"]);
 check("original rejected descriptor retained whole",files["history/ORIGINAL227_DESCRIPTOR.json"]===held.oldDescriptor);
 check("original concrete independent finding retained whole",files["reference/count_correction/INDEPENDENT_FINDING.json"]===held.finding);
 check("original471 observations retained whole",files["reference/count_correction/INDEPENDENT_PREDECESSOR_REVIEW.json"]===JSON.stringify(prior,null,2)+"\n");
 check("469 prior passing observations and two original failed counts preserved",prior.passed===469&&prior.failed===2&&prior.checks.filter(x=>!x.pass).every(x=>x.name==="actual late Root check count 225"||x.name==="actual late Root check count 226"));
 const amendment=JSON.parse(files["ADMISSION_CHECK_COUNT_AMENDMENT.json"]),obs=JSON.parse(files["AUTHOR_CONTROL_OBSERVATIONS.json"]),oldObs=JSON.parse(oldFiles["AUTHOR_CONTROL_OBSERVATIONS.json"]);
 const refreshed=oldObs.checks.map((x,i)=>!eq(x,obs.checks[i])?i:null).filter(x=>x!==null);
 check("author observations refresh only eleven affected metadata records",refreshed.length===11&&oldObs.checks.length===258&&obs.checks.length===258);
 check("author amendment distinguishes247 reused and11 refreshed observations",amendment.unaffected_author_comparisons_retained===247&&amendment.new_current_author_metadata_comparisons===11&&amendment.current_author_comparisons===258);
 check("author prefreeze locator failure preserved without candidate edit",JSON.parse(files["AUTHOR_DATA_RECOVERY_NOTE.json"]).native_execution===false&&JSON.parse(files["AUTHOR_DATA_RECOVERY_NOTE.json"]).old_suite_rerun===false);
 return {schema:"p196-sole227-independent-count-correction-review-v1",status:checks.every(x=>x.pass)?"PASS_CURRENT_CORRECTION_DISABLED_CONTROLS":"CURRENT_CORRECTION_REJECTED",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,prior_passed_observations_preserved:469,prior_failed_observations_preserved:2,correction_json_leaf_operations:leafOperations,metadata_inverses_rebound:7,prior_control_or_author_suite_reruns:0,native_controller_or_helper_execution:0,raw_native_receipt_JSON_parsing:0};
}
