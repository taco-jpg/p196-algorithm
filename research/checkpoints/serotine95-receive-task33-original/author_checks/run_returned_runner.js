
function runReturnedTask33Receiver(packet,bodies){
 function moduleOf(code){const module={exports:{}};Function("module","exports",code)(module,module.exports);return module.exports;}
 const H=moduleOf(packet["hash_runtime.js"]).H,checker=moduleOf(packet["check_source.js"]),input=JSON.parse(packet["INPUT_REFERENCES.json"]);
 const groups={core:{},prior:{},external:{},binding:{}},referenceChecks=[];
 for(const r of input.references){const raw=bodies[r.id],p=typeof raw==="string"?H(raw):null;
  const pass=!!p&&p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob;referenceChecks.push({name:r.id+" "+r.group+"/"+r.name,pass});
  if(!pass)throw Error("Complete reference identity "+r.id);if(!groups[r.group]||Object.hasOwn(groups[r.group],r.name))throw Error("Reference collision");groups[r.group][r.name]=raw;}
 if(referenceChecks.length!==40||input.reference_count!==40)throw Error("Complete40-reference set");
 const source=checker.checkTask33Receiver(groups.core,groups.prior,groups.external,H),bm=moduleOf(groups.binding["binding/check_binding.js"]);
 const b=JSON.parse(groups.binding["binding/ACTUAL_SOURCE_BINDING.json"]),commit=JSON.parse(groups.binding["binding/ACTUAL_GIT_COMMIT.json"]),diff=JSON.parse(groups.binding["binding/ACTUAL_SOURCE_DIFF.json"]),contract=JSON.parse(groups.binding["binding/CONTROL_REVIEW_CONTRACT_BOUND.json"]);
 const bound=bm.checkTask33Binding(b,commit,diff,contract,groups.core,H);
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const same=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 function checkSet(x){if(new Set(x.checks.map(c=>c.name)).size!==x.checks.length)throw Error("Nonunique check names");return{...x,checks:[...x.checks].sort((a,b)=>a.name<b.name?-1:a.name>b.name?1:0)};}
 const checks=[
  {name:"whole current source/data result reproduced",pass:same(source,JSON.parse(packet["CHECK_RESULTS.json"]))},
  {name:"complete current binding check set reproduced by name",pass:same(checkSet(bound),checkSet(JSON.parse(groups.binding["binding/BINDING_CHECKS.json"])))},
  {name:"all current checks pass",pass:source.checks_failed===0&&bound.checks_failed===0},
  {name:"actual source/binding identities",pass:input.source_commit===b.source_commit&&input.binding_commit==="33b2d6fb2ffdcae47ef44f269a65e9190a0fbe6c"},
  {name:"one module four endpoints three receipts retained124",pass:source.selected_module_count===1&&source.full_endpoint_count===4&&source.original_stage_receipts===3&&source.historical_provider_count===124&&b.retention_performed===false},
  {name:"current metadata-only read and no archive",pass:b.artifact_metadata_reads===1&&b.archive_requests===0}
 ];
 if(checks.some(x=>!x.pass))throw Error("Returned reproduction mismatch "+JSON.stringify(checks));
 return{schema:"p196-task33-receiver-returned-author-reproduction-v1",source_commit:b.source_commit,binding_commit:input.binding_commit,
  source_checks_passed:source.checks_passed,binding_checks_passed:bound.checks_passed,reference_checks_passed:referenceChecks.length,reproduction_checks_passed:checks.length,
  total_checks_passed:source.checks_passed+bound.checks_passed+referenceChecks.length+checks.length,checks_failed:0,
  complete_reference_count:input.reference_count,complete_reference_bytes:input.complete_reference_bytes,reference_checks:referenceChecks,reproduction_checks:checks,
  normalization:"Binding check rows are compared by their unique names because sorted JSON keys change dictionary iteration order; every full check row and all other fields are preserved.",
  original_log_requests:0,original_parser_invocations:0,archive_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0};
}
if(typeof module!=="undefined")module.exports={runReturnedTask33Receiver};
