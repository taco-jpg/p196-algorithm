// Immutable source/metadata comparisons only; no target calls.
export const validate = function(data,H,U){
 const checks=[];const ok=(v,l)=>{checks.push({label:l,pass:!!v});if(!v)throw Error(l);};
 const {source,parent,raw,ev,more,rows}=data;
 const parse=n=>JSON.parse(raw[n].text),get=n=>JSON.parse(more[n].text);
 const manifest=parse("manifest.json"),input=parse("actual_inputs.json"),request=parse("review_request.json"),derivation=parse("freezer_derivation.json"),layout=parse("runtime_input_layout.json");
 const remote=new Map(rows.map(r=>[r.path,r]));
 ok(rows.length===191&&remote.size===191&&Object.keys(manifest.files).length===190,"191 exact remote identities and190 manifest entries");
 const read={...raw,...more,"freeze_actual_plan.py":{text:source},"replay_owned_module.py":{text:ev.helper}};
 for(const[path,pin]of Object.entries(manifest.files)){
  const actual=remote.get(path);ok(actual&&actual.bytes===pin.bytes,"Manifest byte identity "+path);
  if(pin.git_blob)ok(actual.git_blob===pin.git_blob,"Manifest Git identity "+path);
  if(read[path])ok(H(read[path].text)===pin.sha256&&U(read[path].text).length===pin.bytes,"Raw immutable bytes "+path);
 }
 ok(H(source)===request.freezer_sha256&&H(parent)===derivation.parent_sha256,"Exact current and accepted parent freezer");
 ok(derivation.edits.length===37,"37 exact source operations");
 let forward=parent;
 for(let i=0;i<derivation.edits.length;i++){
  const e=derivation.edits[i];ok(H(forward)===e.before_sha256,"Forward intermediate "+i);
  const found=[];for(let p=0;(p=forward.indexOf(e.old,p))>=0;p+=e.old.length)found.push(p);
  ok(e.old.length>0&&JSON.stringify(found)===JSON.stringify(e.positions)&&found.length===e.count,"Exact forward occurrence "+i);
  for(const p of [...found].reverse())forward=forward.slice(0,p)+e.new+forward.slice(p+e.old.length);
  ok(H(forward)===e.after_sha256,"Forward output "+i);
 }
 ok(forward===source,"Complete forward source exact");
 let inverse=source;
 for(let i=derivation.edits.length-1;i>=0;i--){const e=derivation.edits[i];
  ok(H(inverse)===e.after_sha256&&e.result_positions.length===e.count,"Inverse intermediate "+i);
  for(const p of [...e.result_positions].reverse()){ok(inverse.slice(p,p+e.new.length)===e.new,"Exact inverse occurrence "+i);inverse=inverse.slice(0,p)+e.old+inverse.slice(p+e.new.length);}
  ok(H(inverse)===e.before_sha256,"Inverse output "+i);
 }
 ok(inverse===parent,"Complete accepted parent inverse exact");
 const functionBody=(s,n)=>{const start=s.indexOf("def "+n+"(");ok(start>=0,"Function exists "+n);const rest=s.slice(start),end=rest.slice(1).search(/\n(?:def |class |if __name__)/);return(end<0?rest:rest.slice(0,end+1)).trimEnd();};
 for(const name of ["need","sha","load","dumped","write","imports"])ok(functionBody(source,name)===functionBody(parent,name),"Unchanged helper "+name);
 const root=JSON.parse(ev.root_compiled_review),cr=JSON.parse(ev.actual_compile_receipt),report=JSON.parse(ev.actual_compiled_report);
 ok(H(ev.root_compiled_review)===input.actual.compiled_only_evidence_review.sha256&&H(ev.actual_compile_receipt)===input.actual.compile_receipt.sha256&&H(ev.actual_compiled_report)===input.actual.compiled_only_report.sha256,"Original accepted raw evidence hashes");
 ok(root.status==="ACCEPTED_ORIGINAL_REPAIRED_STRICT_COMPILE_BYTES_OFFICIAL_PENDING"&&root.full_kernel_acceptance===false,"Compiled-only independent acceptance preserved");
 ok(root.source.sha256===request.source_sha256&&root.object.sha256===request.object_sha256&&root.object.bytes===649728&&root.compile_receipt.sha256===request.compile_receipt_sha256,"Original source object receipt identity");
 ok(cr.status==="COMPILER_SUCCESS"&&cr.returncode===0&&cr.timeout_seconds===60&&cr.virtual_memory_limit_bytes===8589934592&&cr.object_sha256===root.object.sha256&&cr.object_bytes===root.object.bytes,"Actual strict compile identity and limits");
 const canon=v=>JSON.stringify(Object.fromEntries(Object.entries(v).sort(([a],[b])=>a<b?-1:a>b?1:0)));
 ok(canon(cr.protected_inputs_before)===canon(cr.protected_inputs_after)&&Object.keys(cr.protected_inputs_before).length===820,"All820 actual before/after keys exact");
 const prior=get("compile_preparation/harness/execution_inputs.json"),old=get("compile_preparation/history/original_failure/receipt.json");
 const original=Object.fromEntries(prior.protected_files.map(r=>[r.path,r.sha256]));
 ok(prior.protected_files.length===819&&Object.keys(original).length===819,"Original819 distinct protected keys");
 const target="/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/"+input.target.module.replaceAll(".","/")+".lean";
 ok(canon({...original,[target]:request.source_sha256})===canon(cr.protected_inputs_before),"Successful map is819 original plus repaired source");
 ok(old.status==="COMPILER_ERROR"&&old.returncode===1&&!Object.hasOwn(old,"object_sha256")&&canon(old.protected_inputs_before)===canon(old.protected_inputs_after),"Original failed compile remains failed");
 ok(canon({...original,[target]:input.original_failed_compile.source_sha256})===canon(old.protected_inputs_before),"Only target source differs from original failed protection");
 ok(JSON.stringify(report.original_failed_compilation)===JSON.stringify(root.original_failed_compile),"Failed history same in actual report and independent acceptance");
 ok(report.global_target_compile_ordinal===2&&report.repaired_source_local_attempt===1&&report.compile_helper_invocations===1&&report.new_target_compilations===1&&report.official_replays===0&&report.full_kernel_acceptance===false,"Actual first repaired compile scope without official acceptance");
 const inv=get("compile_preparation/harness/import_inventory.json");
 ok(inv.modules.length===79&&Object.keys(report.complete_closure).length===80,"79 actual imports and80 closure");
 for(const row of inv.modules)ok(report.complete_closure[row.module].source===row.source_sha256&&report.complete_closure[row.module].object===row.object_sha256&&cr.protected_inputs_before["/workspace/scratch/41adaf5a294f/"+row.source]===row.source_sha256&&cr.protected_inputs_before["/workspace/scratch/41adaf5a294f/"+row.object]===row.object_sha256,"Exact compile-time pair "+row.module);
 const scopeReview=parse("independent_scope_template_review.json");
 ok(H(raw["source_scope.py.inc"].text)===scopeReview.scope_sha256&&H(raw["run_first_replay.py.template"].text)===scopeReview.wrapper_template_sha256&&H(ev.helper)===scopeReview.helper_sha256,"Accepted scope/template/helper exact");
 ok(scopeReview.status==="PASS_PROFILE_REACH_DEPTH_FIRST_OFFICIAL_SCOPE_TEMPLATE_SOURCE"&&scopeReview.actual_plan_bound===false&&scopeReview.endpoint_count===8,"Scope remains source-only");
 const preservation=get("original_compile_evidence/preservation_manifest.json");
 ok(preservation.files.length===38&&preservation.raw_receipts_reserialized===false&&preservation.archive_downloads===0,"Original39-file custody retained without new archive claim");
 for(const e of preservation.files){const p="original_compile_evidence/"+e.path,m=manifest.files[p];ok(m&&m.sha256===e.sha256&&m.bytes===e.bytes,"Retained original custody "+e.path);}
 const records=get("original_compile_evidence/custody/ordered_diagnostic_records.json"),selected=preservation.files.filter(r=>r.path.startsWith("raw_selected/"));
 ok(records.length===23&&selected.length===20,"Twenty exact emitted bodies and23 diagnostic observations");
 const selectedMap=new Map(selected.map(r=>[r.path.split("/")[1].split(".")[0],r]));
 for(const x of records)if(x.status==="EXACT_RAW_BYTES"){const a=selectedMap.get(x.role);ok(a&&a.sha256===x.sha256&&a.bytes===x.bytes,"Exact emitted role "+x.role);}
 const absent=records.filter(r=>r.status!=="EXACT_RAW_BYTES").map(r=>r.role).sort();
 ok(JSON.stringify(absent)===JSON.stringify(["coordinator_failure","native_runtime_failed","restoration_failure"]),"Exact original absent roles");
 const decode=get("original_compile_evidence/custody/decode_invocation.json"),readback=get("original_compile_evidence/review/metadata_readback.json");
 ok(decode.original_log_decodes===1&&decode.original_log_fetches===1&&decode.archive_downloads===0&&decode.proof_calls===0&&decode.files===20&&decode.records===23,"Once-only original stdout evidence");
 ok(readback.status==="PASS_ORIGINAL_STRICT_COMPILED_OBJECT_ONLY"&&readback.source_sha256===request.source_sha256&&readback.object_sha256===request.object_sha256&&readback.compile_receipt_sha256===request.compile_receipt_sha256&&readback.original_protected_inputs===819&&readback.actual_compile_protected_inputs===820,"Existing readback schema matches freezer");
 const ready=input.original_runtime_ready.path,fresh=input.fresh_official_runtime_destination;
 ok(ready!==fresh&&ready.slice(0,ready.lastIndexOf("/"))!==fresh&&!Object.keys(original).some(p=>p===fresh||p.startsWith(fresh+"/")),"Fresh official runtime is disjoint from original819 and READY");
 ok(!Object.hasOwn(original,ready)&&H(more["original_compile_evidence/raw_selected/native_runtime_ready.json"].text)===request.original_ready_sha256&&layout.aliases[ready].sha256===request.original_ready_sha256,"Original READY explicitly retained beyond819 baseline");
 for(const[path,r]of Object.entries(layout.aliases)){const m=manifest.files[r.source_package_path];ok(m&&m.sha256===r.sha256&&m.bytes===r.bytes&&(!Object.hasOwn(r,"git_blob")||remote.get(r.source_package_path).git_blob===r.git_blob),"Exact runtime alias "+path);}
 const constants=Object.fromEntries([...source.matchAll(/^([A-Z_]+) = '([^']*)'$/gm)].map(m=>[m[1],m[2]]));
 const ROOT="/workspace/scratch/41adaf5a294f",D=ROOT+"/profile_reach_depth/compile_repair_0001";
 const bases={ROOT,D,RC:ROOT+"/profile_rc_least_witness",INTAKE:D+"/original_compile_evidence",REVERSE:ROOT+"/collector_reverse_correspondence",PROFILE:ROOT+"/inactive_tail_concrete_witness",NATIVE:ROOT+"/inactive_tail_canonicalization/native_witness",G:D+"/official_gate",OLD:ROOT+"/inactive_tail_canonicalization",BRIDGE_ROOT:ROOT+"/anchored_reachable_constructor",REACH:ROOT+"/anchored_reachable_normalization",A:ROOT+"/anchored_successor_normalization"};
 const pinList=source.slice(source.indexOf("for path, pin in ["),source.indexOf("need(sha(path) == pin"));
 const pins=[...pinList.matchAll(/\(([A-Z_]+) \/ '([^']+)', ([A-Z_]+)\)/g)];
 ok(pins.length===39,"All39 literal preparation pin accesses enumerated");
 for(const m of pins){const path=bases[m[1]]+"/"+m[2],actual=layout.aliases[path]?.sha256||original[path];ok(actual===constants[m[3]],"Available literal pin "+path);}
 const oldScope=get("history/accepted_scope_preparation/manifest.json");
 ok(Object.keys(oldScope.files).length===127,"Exact accepted scope127 payloads");
 let prep=0;for(const[path,pin]of Object.entries(oldScope.files)){const p=path.startsWith("compile_preparation/")?path:"history/accepted_scope_preparation/"+path;const actual=manifest.files[p];ok(actual&&actual.sha256===pin.sha256&&actual.bytes===pin.bytes,"Accepted scope/preparation retained "+path);if(path.startsWith("compile_preparation/"))prep++;}
 ok(prep===107,"All107 repaired compile preparation files retained");
 ok(!/\b(?:subprocess|urllib|requests|os\.system|Popen|exec\(|eval\(|runpy)\b/.test(source),"Freezer contains no process/network/dynamic target invocation");
 ok(source.includes("with path.open('xb') as handle:")&&source.includes("Actual plan already prepared; never overwrite")&&source.includes("Existing official history must be preserved separately"),"Exclusive writes and prior-attempt guards unchanged");
 ok(source.includes("for path, pin in files.items():")&&source.includes("Freeze changed protected input"),"Every protected file checked after metadata writes");
 return {checks,checks_passed:checks.length,remote_files:191,raw_files:Object.keys(read).length,source_inverse_operations:37,unchanged_helpers:6,literal_input_pins:39,original_paths:819,actual_compile_keys:820,accepted_imports:79,closure:80,source_only:true,target_calls:0};
};
