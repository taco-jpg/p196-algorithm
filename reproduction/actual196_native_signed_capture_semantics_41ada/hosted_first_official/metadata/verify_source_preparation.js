function verifySignedCaptureOfficialSource(input, H) {
 const {F,A,D,C,derivations}=input, checks=[];
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const serial=x=>JSON.stringify(canonical(x));
 const view=x=>x&&typeof x==="object"?{json_sha256:H(JSON.stringify(x)).sha256,entries:Array.isArray(x)?x.length:Object.keys(x).length}:x;
 const check=(name,actual,expected)=>{const pass=serial(actual)===serial(expected);checks.push({name,pass,actual:view(actual),expected:view(expected)});};
 const yes=(name,value)=>check(name,!!value,true), J=p=>JSON.parse(F[p]);
 for(const [path,pin]of Object.entries(A)){yes("descriptor/"+path,/^[0-9a-f]{64}$/.test(pin.sha256)&&/^[0-9a-f]{40}$/.test(pin.git_blob)&&Number.isSafeInteger(pin.bytes)&&pin.bytes>=0);if(Object.hasOwn(F,path))check("raw/"+path,H(F[path]),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob});}
 for(const [path,d]of Object.entries(derivations)){
  let text=D[path];check("derivation/parent/"+path,H(text),{bytes:d.parent.bytes,sha256:d.parent.sha256,git_blob:d.parent.git_blob});
  for(let i=0;i<d.edits.length;i++){const e=d.edits[i];check("derivation/forward-count/"+path+"/"+i,text.split(e.from).length-1,e.count);text=text.split(e.from).join(e.to);}
  check("derivation/forward/"+path,text,F[path]);
  for(let i=d.edits.length-1;i>=0;i--){const e=d.edits[i];check("derivation/inverse-count/"+path+"/"+i,text.split(e.to).length-1,e.count);text=text.split(e.to).join(e.from);}
  check("derivation/inverse/"+path,text,D[path]);
 }
 const plan=J("plan.json"),seed=J("plan_seed.json"),expected=J("expected/plan.json"),frozen=J("frozen_inputs.json"),binding=J("actual_compile_acceptance.json");
 check("target/module",plan.module,C.module);check("target/source",[plan.source_sha256,plan.source_bytes],[C.source_sha256,13047]);
 check("target/object",[plan.object_sha256,plan.object_bytes],[C.object_sha256,236440]);check("target/endpoints",plan.endpoints,C.endpoints);
 check("target/closure",[plan.accepted_dependencies,plan.target_closure],[90,91]);check("target/prior",[plan.original_protected_paths,plan.original_compile_protection_entries],[201,202]);
 check("target/original-tuple",[plan.original_compile_source,plan.original_compile_run,plan.original_compile_job,plan.original_compile_attempt],[C.original_source,C.original_run,C.original_job,1]);
 check("target/current-ordinal",[plan.current_source_compiler_invocations,plan.global_target_compiler_invocations,plan.prior_failed_source_preserved],[1,1,false]);
 const original=J("original_hosted_compile_source/compile_source/harness/execution_inputs.json"),receipt=J("original_compile_evidence/compiler_stage_receipt.json"),report=J("original_compile_evidence/compiled_only_report.json"),inventory=J("original_hosted_compile_source/compile_source/harness/import_inventory.json"),endpoints=J("original_hosted_compile_source/compile_source/harness/endpoint_plan.json");
 const prior=Object.fromEntries(original.protected_files.map(x=>[x.path,x.sha256]));
 check("original/prior-count",[original.protected_files.length,Object.keys(prior).length],[201,201]);
 const targetPath="anchored_successor_normalization/native/lean/"+C.module.replaceAll(".","/")+".lean",fullPrior={...prior,[C.root+"/"+targetPath]:C.source_sha256};
 check("original/strict-before",receipt.protected_inputs_before,fullPrior);check("original/strict-after",receipt.protected_inputs_after,fullPrior);check("original/strict-count",Object.keys(fullPrior).length,202);
 const pairs=Object.fromEntries(inventory.modules.map(x=>[x.module,{source:x.source_sha256,object:x.object_sha256}]));
 check("imports/count",[inventory.modules.length,Object.keys(pairs).length],[90,90]);check("imports/seed",seed.accepted_module_pins,pairs);
 const direct=["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture","P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause"];
 check("imports/direct",inventory.direct_p196_imports,direct);
 const sourceImports=F["original_compile_evidence/compiler_stage_source_snapshot.lean"].split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.split("--")[0].slice(7).trim().split(/\s+/).filter(x=>x.startsWith("P196.")));
 check("imports/source-text",sourceImports,direct);
 const byName=Object.fromEntries(inventory.modules.map(x=>[x.module,x])),reached=new Set(),todo=[...direct];
 while(todo.length){const name=todo.pop();if(reached.has(name))continue;yes("imports/reachable/"+name,Object.hasOwn(byName,name));if(!Object.hasOwn(byName,name))break;reached.add(name);todo.push(...byName[name].direct_p196_imports);}
 check("imports/exact-graph",[...reached].sort(),Object.keys(pairs).sort());yes("imports/new-target-absent",!Object.hasOwn(pairs,C.module));
 for(const row of inventory.modules){check("imports/source-preserved/"+row.module,prior[C.root+"/"+row.source],row.source_sha256);check("imports/object-preserved/"+row.module,prior[C.root+"/"+row.object],row.object_sha256);}
 const closure={...pairs,[C.module]:{source:C.source_sha256,object:C.object_sha256}};
 check("closure/seed",seed.closures,{[C.group]:closure});check("closure/report",report.complete_closure,closure);check("closure/size",Object.keys(closure).length,91);
 check("endpoints/original",endpoints.endpoints,C.endpoints);check("endpoints/seed",seed.modules[0].endpoints,C.short_endpoints);
 for(const [key,file]of [["independent_acceptance","original_compile_evidence/independent_strict_review.json"],["root_adoption","original_compile_evidence/root_strict_adoption.json"]]){
  const gate=binding[key],body=J(file);yes("strict/gate/"+key,gate&&typeof gate==="object");check("strict/pin/"+key,[gate.descriptor.sha256,gate.descriptor.bytes],[A[file].sha256,A[file].bytes]);
  for(let i=0;i<gate.assertions.length;i++){const a=gate.assertions[i];let value=body;for(const part of a.path)value=value[part];check("strict/selector/"+key+"/"+i,value,a.equals);}
 }
 check("strict/selectors",binding.independent_acceptance.assertions.length+binding.root_adoption.assertions.length,126);check("strict/bound",binding.actual_strict_acceptance_bound,true);
 const fileMap=Object.fromEntries(frozen.files.map(x=>[x.path,{sha256:x.sha256,bytes:x.bytes}]));
 for(const p of ["frozen_inputs.json","freeze_actual_plan.py"])fileMap[C.d+"/official_gate/"+p]={sha256:A[p].sha256,bytes:A[p].bytes};
 check("projection/frozen-count",frozen.files.length,500);check("projection/plan-files",expected.files,fileMap);check("projection/plan-size",Object.keys(expected.files).length,502);
 const expectedFromSeed={...seed,files:Object.fromEntries(Object.keys(fileMap).sort().map(k=>[k,fileMap[k]]))};
 check("projection/complete-plan",expected,expectedFromSeed);check("projection/wrapper",F["expected/run_first_replay.py"],F["run_first_replay.py.template"].replace("__ACTUAL_PLAN_SHA__",A["expected/plan.json"].sha256));
 check("projection/template-slot",F["run_first_replay.py.template"].split("__ACTUAL_PLAN_SHA__").length-1,1);yes("projection/no-expected-slot",!F["expected/run_first_replay.py"].includes("__ACTUAL_PLAN_SHA__"));
 for(const[path,sha]of Object.entries(fullPrior))check("projection/original/"+path,expected.files[path.slice(C.root.length+1)]?.sha256,sha);
 const oldReq=J("original_hosted_compile_source/requirements.json"),req=J("requirements.json"),dest=Object.fromEntries(req.destinations.map(x=>[x.path,x])),oldIndex=J("original_hosted_compile_source/checkout_payload_index.json"),index=J("checkout_payload_index.json");
 check("restoration/counts",[req.destinations.length,Object.keys(dest).length,Object.keys(req.contents).length],[502,502,368]);
 for(const row of oldReq.destinations)check("restoration/original-destination/"+row.path,dest[row.path],row);
 for(const[sha,row]of Object.entries(oldReq.contents))check("restoration/original-content/"+sha,req.contents[sha],row);
 for(const[path,pin]of Object.entries(expected.files)){check("restoration/plan-row/"+path,dest[C.root+"/"+path],{path:C.root+"/"+path,sha256:pin.sha256,bytes:pin.bytes,content_key:pin.sha256});check("restoration/content-size/"+path,req.contents[pin.sha256]?.bytes,pin.bytes);}
 const checkout=Object.fromEntries(index.entries.map(x=>[x.sha256,x]));check("checkout/count",[index.entries.length,Object.keys(checkout).length],[304,304]);
 for(const row of oldIndex.entries)check("checkout/original/"+row.sha256,checkout[row.sha256],row);
 for(const row of index.entries){const pin=A["checkout_payloads/"+row.sha256];check("checkout/alias/"+row.sha256,[pin.git_blob,pin.bytes,pin.sha256],[row.git_blob,row.bytes,row.sha256]);}
 check("checkout/total",index.entries.reduce((n,x)=>n+x.bytes,0),22735833);check("checkout/maximum",Math.max(...index.entries.map(x=>x.bytes)),3154488);
 const projected=Object.fromEntries(Object.entries(expected.files).map(([p,v])=>[p,v.sha256]));
 for(const row of inventory.modules){projected[C.root+"/"+row.source]=row.source_sha256;projected[C.root+"/"+row.object]=row.object_sha256;}
 check("protections/map",J("metadata/expected_protection_map.json").expected_protected,projected);check("protections/count",Object.keys(projected).length,682);check("protections/alias-count",Object.keys(projected).length-Object.keys(expected.files).length,180);
 const shared="PASS_NATIVE_SIGNED_CAPTURE_SEMANTICS_FIRST_REPLAY_SOURCE_REVIEW",hosted="PASS_NATIVE_SIGNED_CAPTURE_SEMANTICS_HOSTED_FIRST_OFFICIAL_PACKET",wrapper=F["run_first_replay.py.template"],coordinator=F["run_first_official.py"],freezer=F["freeze_actual_plan.py"],restore=F["restore_inputs.py"];
 check("status/plan",plan.required_review_status,shared);check("status/hosted-plan",plan.required_hosted_review_status,hosted);yes("status/wrapper",wrapper.includes("review['status'] == '"+shared+"'"));yes("status/coordinator",coordinator.includes("review['status'] == plan['required_review_status']"));yes("status/hosted-coordinator",coordinator.includes("review['hosted_status'] == '"+hosted+"'"));
 yes("status/no-donor-wrapper",!wrapper.includes("PASS_NATIVE_LOOKUP_CLAUSE_CAPTURE_FIRST_REPLAY_SOURCE_REVIEW"));yes("scope/embedded-exact-once",wrapper.split(F["source_scope.py.inc"]).length===2);
 yes("helper/module-prefix",wrapper.includes("helper.NS = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.'"));yes("helper/target-namespace",wrapper.includes("helper.TARGETS = {args.name: ('NativeCNF.NativeSignedCaptureSemantics', row['endpoints'], row['source_sha256'], row['object_sha256'])}"));
 check("helper/qualified-audit-names",C.short_endpoints.map(x=>"Agent104.DFASafety.NativeCNF.NativeSignedCaptureSemantics."+x),C.endpoints);
 for(const p of ["helpers/download_bootstrap_artifacts.py","helpers/restore_runtime_portable.py","replay_owned_module.py"])check("helper/exact/"+p,H(F[p]),H(D[p]));
 const consts={SOURCE:C.source_sha256,OBJECT:C.object_sha256,RECEIPT:C.receipt_sha256,COMPILED_REPORT:C.report_sha256,INPUTS:A["original_hosted_compile_source/compile_source/harness/execution_inputs.json"].sha256,IMPORTS:A["original_hosted_compile_source/compile_source/harness/import_inventory.json"].sha256,ENDPOINTS:A["original_hosted_compile_source/compile_source/harness/endpoint_plan.json"].sha256,HARNESS:A["original_hosted_compile_source/compile_source/harness/compile_new_module.py"].sha256,TEMPLATE:A["run_first_replay.py.template"].sha256,SCOPE:A["source_scope.py.inc"].sha256,INPUT_INVENTORY:A["frozen_inputs.json"].sha256,PLAN_SEED:A["plan_seed.json"].sha256,ACCEPTANCE_BINDING:A["actual_compile_acceptance.json"].sha256,ORIGINAL_READY:C.ready_sha256};
 for(const[k,v]of Object.entries(consts))yes("literal/freezer/"+k,freezer.includes(k+" = '"+v+"'"));
 for(const s of ["INPUT_COUNT = 500","OBJECT_BYTES = 236440","source.stat().st_size == 13047","inventory['original_input_count'] == 201","inventory['original_compile_protection_count'] == 202","binding['accepted_dependencies'] == 90","binding['closure_modules'] == 91","report['original_protected_paths'] == 201","report['actual_compile_protection_entries'] == 202","ready.stat().st_size == 4013"])yes("literal/freezer/"+s,freezer.includes(s));
 for(const s of ["REQUIREMENTS_SHA = '"+A["requirements.json"].sha256+"'","CHECKOUT_INDEX_SHA = '"+A["checkout_payload_index.json"].sha256+"'","CHECKOUT_INDEX_BYTES = "+A["checkout_payload_index.json"].bytes,"CHECKOUT_TREE = '"+index.git_tree+"'","ORIGINAL_REQUIREMENTS_SHA = '"+A["original_hosted_compile_source/requirements.json"].sha256+"'","len(index['entries']) == 304","index['entry_count'] == 304","index['total_payload_bytes'] == 22735833","index['maximum_payload_bytes'] == 3154488","len(contents) == int('368')","requirements['required_paths'] == int('502')","requirements['accepted_dependencies'] == 90","requirements['target_closure'] == 91","'original_protected_paths': 201","'actual_compile_protected_paths': 202"])yes("literal/restorer/"+s,restore.includes(s));
 for(const s of ["PLAN_SHA = '"+A["plan.json"].sha256+"'","review['accepted_dependencies'] == 90","review['protected_paths'] == 502","review['original_protected_paths'] == 201","len(parent_inventory['files']) == 381","plan['official_plan_files'] + 180","restored['original_protected_paths'] == 201","restored['actual_compile_protected_paths'] == 202","len(closure) == 91"])yes("literal/coordinator/"+s,coordinator.includes(s));
 const dispatch=J("metadata/dispatch_contract.json");check("dispatch/count",dispatch.required_named_digests.length,14);
 for(const row of dispatch.required_named_digests){yes("dispatch/source-field/"+row.field,coordinator.includes("'"+row.field+"':"));if(row.path!=="source_manifest.json")yes("dispatch/current-file/"+row.field,!!A[row.path]);}
 const parent=J("history/parent_source_inventory.json");check("parent/count",parent.files.length,381);check("parent/commit",parent.commit,C.source_commit);check("parent/prefix",parent.prefix,C.source_prefix);
 for(const row of parent.files)check("parent/exact/"+row.path,[A["original_hosted_compile_source/"+row.path].git_blob,A["original_hosted_compile_source/"+row.path].sha256,A["original_hosted_compile_source/"+row.path].bytes],[row.git_blob,row.sha256,row.bytes]);
 const dc=J("decoder/decoder_contract.json"),dq=J("decoder/review_request.json"),producer=F["print_retained_diagnostics.py"],decoder=F["decoder/decode_owned_official_stdout.js"],paths={ROOT:C.root,D:C.root+"/"+C.d,STATE:C.root+"/"+C.d+"/hosted_first_official",GATE:C.root+"/"+C.d+"/official_gate",ATTEMPT:C.root+"/"+C.d+"/official_gate/transport_kernel_verification/"+C.group+"/attempt_0001",PACKAGE:"/home/runner/work/p196-algorithm/p196-algorithm/"+C.prefix};
 const pyRows=[...producer.matchAll(/^        \('([^']+)', (package|STATE|D|GATE|ATTEMPT) \/ '([^']+)', (?:workspace|ROOT)\),$/gm)].map(m=>({role:m[1],path:paths[m[2]==="package"?"PACKAGE":m[2]]+"/"+m[3]}));
 const jsRows=[...decoder.matchAll(/^    \['([^']+)',(PACKAGE|STATE|D|GATE|ATTEMPT)\+'([^']+)'\],?$/gm)].map(m=>({role:m[1],path:paths[m[2]]+m[3]}));
 check("protocol/producer-paths",pyRows,dc.fixed_roles);check("protocol/decoder-paths",jsRows,dc.fixed_roles);check("protocol/count",dc.fixed_roles.length,25);check("protocol/unique",new Set(dc.fixed_roles.map(x=>x.path)).size,25);
 check("protocol/caps",[dc.maximum_file_bytes,dc.maximum_total_bytes,dc.chunk_bytes,dc.maximum_input_utf8_bytes],[4194304,16777216,3072,67108864]);
 yes("protocol/whole-utf8-before-split",decoder.indexOf("const MAX_ORIGINAL_LOG_UTF8_BYTES=67108864")>=0&&decoder.indexOf("const MAX_ORIGINAL_LOG_UTF8_BYTES=67108864")<decoder.indexOf("log.split("));yes("protocol/whole-utf8-before-json",decoder.indexOf("const MAX_ORIGINAL_LOG_UTF8_BYTES=67108864")<decoder.indexOf("JSON.parse("));
 for(const k of ["original_source_commit","original_run_id","original_job_id","original_attempt","original_log_sha256","original_log_bytes"])check("protocol/future/"+k,dc[k],null);
 check("protocol/genuine-strict",dc.genuine_strict_acceptance_bound,true);check("protocol/no-proof-acceptance",dc.proof_acceptance,false);check("protocol/request-contract",dq.required_review_fields.contract_sha256,A["decoder/decoder_contract.json"].sha256);
 const budget=J("export_budget.json"),chunks=Math.ceil(16777216/3072)+24,base64=4*Math.ceil(16777216/3)+4*24,frames=chunks+52;
 check("budget/chunks",budget.conservative_file_chunk_bound,chunks);check("budget/base64",budget.conservative_base64_bytes_bound,base64);check("budget/frames",budget.conservative_protocol_frame_bound,frames);check("budget/protocol",budget.conservative_producer_protocol_bytes_bound,base64+2048*frames+65536);
 yes("budget/below-complete-input-cap",budget.conservative_producer_protocol_bytes_bound<67108864);check("budget/actual-sizes-unbound",budget.actual_official_body_sizes,null);
 for(const k of ["actual_freezer_receipt","actual_official_run","actual_official_job","actual_official_artifact","actual_official_receipt","actual_activation_source","actual_official_attempt","actual_official_decoder_binding","actual_official_source"])check("future/"+k,plan[k],null);
 check("future/permission",plan.execution_authorized,false);check("future/recompiles",[plan.source_recompiles,plan.old_import_compiles,plan.old_proof_replays],[0,0,0]);
 return {schema:"p196-native-signed-capture-first-official-source-checks-v1",count:checks.length,all_pass:checks.every(x=>x.pass),failures:checks.filter(x=>!x.pass),checks,source_only:true,old_validator_replays:0,subject_calls:0,decoder_calls:0,freezer_calls:0,original_calls:0,execution_authorized:false};
}
