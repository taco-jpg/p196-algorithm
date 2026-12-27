function validateConcrete21CurrentMetadata(files,c,counts,hashes){
 const checks=[];const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const check=(id,pass,expected,actual)=>checks.push({id,pass:!!pass,expected,actual});
 const same=(id,a,b)=>check(id,eq(a,b),b,a);
 const json=p=>JSON.parse(files[p].raw),pin=p=>files[p].pin,has=(p,s)=>check("source/"+p+"/"+s.slice(0,95),files[p].raw.includes(s),s,files[p].raw.includes(s));
 const ROOT="/workspace/scratch/41adaf5a294f",D=ROOT+"/"+c.runtime_directory,BASE=ROOT+"/anchored_successor_normalization/native/lean";
 const target=BASE+"/"+c.module.replaceAll(".","/")+".lean";
 const plan=json("plan.json"),req=json("requirements.json"),inv=json("compile_source/harness/import_inventory.json"),accepted=json("accepted_imports.json");
 const inputs=json("compile_source/harness/execution_inputs.json"),endpoint=json("compile_source/harness/endpoint_plan.json"),projection=json("accepted_dependency_projection.json");
 const api=json("compile_source/independent_source_API_review.json"),oldInv=json("reference/accepted_Mixed/import_inventory.json"),oldReq=json("reference/accepted_Mixed/requirements.json");
 const full=json("reference/accepted_Mixed/Root_FULL.json"),oldCompile=json("reference/accepted_Mixed/compile_receipt.json"),oldReport=json("reference/accepted_Mixed/compiled_only_report.json");
 const index=json("checkout_payload_index.json"),transport=json("checkout_transport_contract.json"),contract=json("compile_source/first_compile_contract.json");
 const evidence=json("metadata/current_restoration_evidence.json"),shape=json("expected_official_protection_shape.json");
 const diag=json("owned_decoder/binding_contract.json"),intake=json("original_intake_contract.json"),stdout=json("stdout_export_contract.json");
 const src=files["compile_source/"+c.name+".lean.txt"].raw;
 same("source/pin",pin("compile_source/"+c.name+".lean.txt"),c.source);
 same("source/direct_imports",src.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.split("--")[0].trim().split(/\s+/).slice(1).filter(x=>x.startsWith("P196."))),c.direct);
 same("source/existing_axiom_print_count",src.split("\n").filter(l=>l.startsWith("#print axioms ")).length,5);
 same("source/API_alias",files["compile_source/independent_source_API_review.json"].raw,files["reference/current_source_Root_API_adoption.json"].raw);
 for(const[k,v]of Object.entries({module:c.module,source_commit:c.source_commit,target_source:target.slice(ROOT.length+1),target_object:target.slice(ROOT.length+1,-5)+".olean",direct_imports:c.direct,accepted_imports:19,total_closure:20,endpoints:c.endpoints,source_review_status:"PASS_CANDIDATE110_CONCRETE21_CHECKPOINT_SOURCE_API",compiler_calls:0,full_kernel_acceptance:false,execution_authorized:false}))same("API/"+k,api[k],v);
 same("API/exact_source",api.source,{bytes:c.source.bytes,sha256:c.source.sha256,git_blob:c.source.git_blob});
 check("API/recovery_disclosure",api.completed_review.missing_raw_review_records_are_not_reconstructed===true&&api.completed_review.validator_replayed_after_reset===false,true,api.completed_review);
 same("donor/FULL_status",full.status,"FULL_ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_KERNEL_FRESH_THREE_ENDPOINT_AXIOMS");
 for(const k of ["root_full_acceptance","full_kernel_acceptance","accepted_imports_unchanged","protected_inputs_unchanged"])same("donor/"+k,full[k],true);
 same("donor/counts",[full.accepted_dependencies,full.complete_target_closure,oldInv.modules.length],[42,43,42]);
 same("donor/compile_identity",full.compile.receipt_sha256,pin("reference/accepted_Mixed/compile_receipt.json").sha256);
 same("donor/report_identity",full.compile.report_sha256,pin("reference/accepted_Mixed/compiled_only_report.json").sha256);
 same("donor/compile_scope",[oldCompile.status,oldCompile.returncode,oldCompile.protected_inputs_unchanged],["COMPILER_SUCCESS",0,true]);
 same("donor/report_binding",[oldReport.compile_receipt_sha256,oldReport.source_sha256,oldReport.object_sha256],[full.compile.receipt_sha256,full.source_sha256,full.object_sha256]);
 same("inventory/current",[inv.status,inv.module,inv.accepted_dependency_modules,inv.required_dependency_modules,inv.pending_full_dependency_modules,inv.prospective_total_module_closure],["ALL_19_P196_IMPORTS_FULL_ACCEPTED_NEW_TARGET_UNCOMPILED",c.module,19,19,0,20]);
 same("inventory/direct",inv.direct_p196_imports,c.direct);
 same("projection/modules",projection.modules,inv.modules);
 same("projection/counts",[projection.accepted_modules,projection.total_closure,projection.physical_import_paths],[19,20,38]);
 const by=new Map(inv.modules.map(r=>[r.module,r])),oldBy=new Map(oldInv.modules.map(r=>[r.module,r]));
 same("inventory/unique",by.size,19);
 const reached=new Set(),todo=[...c.direct];let missing=[];
 while(todo.length){const n=todo.pop();if(reached.has(n))continue;if(!by.has(n)){missing.push(n);continue;}reached.add(n);todo.push(...by.get(n).direct_p196_imports);}
 same("closure/missing",missing,[]);same("closure/exact",[...reached].sort(),[...by.keys()].sort());same("closure/target_absent",by.has(c.module),false);
 const oldDest=new Map(oldReq.destinations.map(r=>[r.path,r])),currentDest=new Map(req.destinations.map(r=>[r.path,r]));
 const importFiles=[],expectedDest=[],expectedContents={};
 for(const r of inv.modules){
  same("import/"+r.module+"/complete_row",r,oldBy.get(r.module));
  same("import/"+r.module+"/accepted_closure",oldReport.complete_closure[r.module],{source:r.source_sha256,object:r.object_sha256});
  for(const role of ["source","object"]){
   const path=ROOT+"/"+r[role],sha=r[role+"_sha256"],bytes=r[role+"_bytes"],row=oldDest.get(path),locator=oldReq.contents[sha];
   same("import/"+r.module+"/"+role+"/current_destination",currentDest.get(path),row);
   same("import/"+r.module+"/"+role+"/pin",[row.sha256,row.content_key,row.bytes],[sha,sha,bytes]);
   same("import/"+r.module+"/"+role+"/locator",req.contents[sha],locator);
   same("import/"+r.module+"/"+role+"/protected_before",oldCompile.protected_inputs_before[path],sha);
   same("import/"+r.module+"/"+role+"/protected_after",oldCompile.protected_inputs_after[path],sha);
   same("import/"+r.module+"/"+role+"/kind",locator.kind,role==="source"?"git_blob":"artifact_member");
   if(role==="source")same("import/"+r.module+"/source_git",locator.blob,r.source_git_blob);
   importFiles.push({path,sha256:sha,bytes});expectedDest.push(row);expectedContents[sha]=locator;
  }
 }
 same("accepted/import_rows",accepted.protected_files,importFiles);
 same("accepted/status",[accepted.status,accepted.accepted_dependency_modules,accepted.required_dependency_modules,accepted.target_closure_modules],["FROZEN_19_FULL_ACCEPTED_SOURCE_OBJECT_IMPORTS",19,19,20]);
 same("runtime/count",evidence.runtime_destinations.length,2);
 for(const row of evidence.runtime_destinations){same("runtime/"+row.content_key+"/destination",row,oldDest.get(row.path));same("runtime/"+row.content_key+"/kind",oldReq.contents[row.content_key].kind,"runtime_manifest_field");expectedDest.push(row);expectedContents[row.content_key]=oldReq.contents[row.content_key];}
 same("evidence/count",evidence.evidence.length,11);
 for(const row of evidence.evidence){
  same("evidence/"+row.package_path+"/pin",{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},pin(row.package_path));
  const d={path:ROOT+"/"+row.destination,sha256:row.sha256,bytes:row.bytes,content_key:row.sha256};expectedDest.push(d);
  expectedContents[row.sha256]={destination:row.destination,bytes:row.bytes,sha256:row.sha256,kind:"git_blob",blob:row.git_blob,repository:"taco-jpg/p196-algorithm",origin:"EXACT_CURRENT_CHECKOUT_METADATA"};
  same("evidence/"+row.package_path+"/destination",currentDest.get(d.path),d);
 }
 same("requirements/all_destinations",req.destinations,expectedDest);same("requirements/all_locators",req.contents,expectedContents);
 same("requirements/counts",[req.required_paths,req.destinations.length,currentDest.size,req.distinct_payloads,Object.keys(req.contents).length],[51,51,51,51,51]);
 same("requirements/bytes",[req.required_bytes,req.unique_bytes],[req.destinations.reduce((n,r)=>n+r.bytes,0),Object.values(req.contents).reduce((n,r)=>n+r.bytes,0)]);
 same("requirements/old_artifacts",req.artifacts,oldReq.artifacts);same("requirements/old_runtime",req.runtime,oldReq.runtime);
 same("requirements/runtime_destination",req.new_runtime_destination,D+"/hosted_runtime");
 same("requirements/target_object_absent",req.destinations.some(r=>r.path===target.slice(0,-5)+".olean"),false);
 same("requirements/scope",[req.accepted_dependencies,req.required_dependencies,req.pending_full_dependencies,req.target_closure,req.source_api_review_pending,req.compiler_calls,req.checker_calls],[19,19,0,20,false,0,0]);
 same("inputs/current_rows",inputs.protected_files,req.destinations.map(r=>({path:r.path,sha256:r.sha256,bytes:r.bytes})));
 same("inputs/scope",[inputs.status,inputs.module,inputs.source_sha256,inputs.source_bytes,inputs.dependency_count,inputs.complete_closure_count,inputs.requirements_sha256],["FROZEN_FULL_IMPORTS_AND_CONCRETE21_SOURCE",c.module,c.source.sha256,21139,19,20,pin("requirements.json").sha256]);
 const wanted=Object.values(req.contents).filter(r=>r.kind==="git_blob").map(r=>({bytes:r.bytes,git_blob:r.blob,sha256:r.sha256})).sort((a,b)=>a.sha256.localeCompare(b.sha256));
 same("checkout/entries",index.entries,wanted);
 same("checkout/counts",[index.entry_count,index.entries.length,plan.checkout_payload_count],[30,30,30]);
 same("checkout/sum",[index.total_payload_bytes,plan.checkout_payload_bytes],[wanted.reduce((n,r)=>n+r.bytes,0),803857]);
 same("checkout/max",[index.maximum_payload_bytes,plan.checkout_maximum_payload_bytes],[Math.max(...wanted.map(r=>r.bytes)),218799]);
 same("checkout/origin",index.origin_requirements,{path:"requirements.json",...pin("requirements.json")});
 same("checkout/git_tree",index.git_tree,hashes.treeId(index.entries));same("checkout/plan_tree",plan.checkout_payload_tree,index.git_tree);
 same("endpoint/qualified",endpoint.endpoints.map(r=>r.qualified_name),c.endpoints);
 same("endpoint/short",endpoint.endpoints.map(r=>r.name),c.endpoints.map(e=>e.split(".").pop()));
 same("endpoint/count_source",[endpoint.endpoint_count,endpoint.module,endpoint.source],[5,c.module,c.source]);
 const guard=files["require_actual_dependencies.py"].raw;
 const parsed={};for(const line of guard.split("\n")){const m=/^([A-Z_]+) = json.loads\((.+)\)$/.exec(line);if(m)parsed[m[1]]=JSON.parse(JSON.parse(m[2]));}
 const constants={MODULE:c.module,SOURCE_PIN:c.source,SOURCE_COMMIT:c.source_commit,SOURCE_PATH:"compile_source/"+c.name+".lean.txt",SOURCE_API:{path:"compile_source/independent_source_API_review.json",...pin("compile_source/independent_source_API_review.json")},ROOT_API:{path:"reference/current_source_Root_API_adoption.json",...pin("reference/current_source_Root_API_adoption.json")},SOURCE_API_COMMIT:plan.source_api_review_commit,SOURCE_API_EXPECTED:api,DIRECT:c.direct,ENDPOINTS:c.endpoints,DONOR_FULL:{path:"reference/accepted_Mixed/Root_FULL.json",...pin("reference/accepted_Mixed/Root_FULL.json")},DONOR_FULL_STATUS:full.status,DONOR_INVENTORY:{path:"reference/accepted_Mixed/import_inventory.json",...pin("reference/accepted_Mixed/import_inventory.json")},DONOR_REQUIREMENTS:{path:"reference/accepted_Mixed/requirements.json",...pin("reference/accepted_Mixed/requirements.json")},DONOR_COMPILE:{path:"reference/accepted_Mixed/compile_receipt.json",...pin("reference/accepted_Mixed/compile_receipt.json")},DONOR_REPORT:{path:"reference/accepted_Mixed/compiled_only_report.json",...pin("reference/accepted_Mixed/compiled_only_report.json")},RUNTIME_DESTINATIONS:evidence.runtime_destinations,RESTORATION_EVIDENCE:evidence.evidence,RUNTIME_DIRECTORY:c.runtime_directory,COUNTS:counts};
 for(const[k,v]of Object.entries(constants))same("guard/constant/"+k,parsed[k],v);
 for(const s of ["source_api == SOURCE_API_EXPECTED and root_api == SOURCE_API_EXPECTED","old_by_name.get(name) == row","reached == set(by_name) and MODULE not in reached","requirements['destinations'] == destinations and requirements['contents'] == contents","old_report['complete_closure'].get(name) == pins[name]","old_compile['protected_inputs_before'].get(path) == pin","old_compile['protected_inputs_after'].get(path) == pin","locator['kind'] == 'artifact_member'","len(imports) == 38","len(ENDPOINTS) == 5","plan['prospective_official_protection_entries'] == COUNTS['protected_paths'] + 23"])has("require_actual_dependencies.py",s);
 const dispatch={
  plan_sha256:"plan.json",coordinator_sha256:"run_first_compile.py",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",compile_contract_sha256:"compile_source/first_compile_contract.json",source_api_review_sha256:"compile_source/independent_source_API_review.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",accepted_donor_FULL_sha256:"reference/accepted_Mixed/Root_FULL.json",accepted_donor_inventory_sha256:"reference/accepted_Mixed/import_inventory.json",accepted_donor_requirements_sha256:"reference/accepted_Mixed/requirements.json",source_Root_API_adoption_sha256:"reference/current_source_Root_API_adoption.json",dependency_projection_sha256:"accepted_dependency_projection.json",official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",owned_decoder_contract_sha256:"owned_decoder/binding_contract.json"
 };
 for(const[key,path]of Object.entries(dispatch)){if(key!=="plan_sha256"&&key!=="coordinator_sha256")same("plan/current_digest/"+key,plan[key],pin(path).sha256);has("run_first_compile.py","'"+key+"':");}
 const bindingBlock=files["run_first_compile.py"].raw.split("    bindings = {\n")[1].split("\n    }")[0];const actualKeys=Array.from(bindingBlock.matchAll(/^\s*'([^']+)':/gm),m=>m[1]);
 same("dispatch/27_named_keys",actualKeys.sort(),[...Object.keys(dispatch),"source_manifest_sha256"].sort());
 has("run_first_compile.py","PLAN_SHA = '"+pin("plan.json").sha256+"'");
 same("plan/scope",[plan.module,plan.source_sha256,plan.source_bytes,plan.endpoint_count,plan.accepted_dependencies,plan.target_closure,plan.protected_paths,plan.distinct_payloads,plan.prospective_compile_protection_entries,plan.prospective_official_protection_entries],[c.module,c.source.sha256,21139,5,19,20,51,51,52,74]);
 same("plan/endpoints",plan.endpoints,c.endpoints);
 for(const row of plan.compile_source_files)same("compile_input_descriptor/"+row.path,row,{path:row.path,...pin("compile_source/"+row.path)});
 same("contract/prints",[contract.target_axiom_print_commands,contract.new_target_axiom_print_commands_added,contract.existing_source_axiom_prints_preserved,contract.target_source_modified_for_audit],[5,0,true,false]);
 same("plan/prints",[plan.target_axiom_print_commands,plan.new_target_axiom_print_commands_added,plan.existing_source_axiom_prints_preserved,plan.target_source_modified_for_audit],[5,0,true,false]);
 for(const [key,p]of [["harness_sha256","compile_source/harness/compile_new_module.py"],["execution_inputs_sha256","compile_source/harness/execution_inputs.json"],["inventory_sha256","compile_source/harness/import_inventory.json"],["endpoint_plan_sha256","compile_source/harness/endpoint_plan.json"],["requirements_sha256","requirements.json"],["accepted_import_receipt_sha256","accepted_imports.json"]])same("contract/digest/"+key,contract[key],pin(p).sha256);
 const currentScopes={
 "restore_inputs.py":["REQUIREMENTS_SHA = '"+pin("requirements.json").sha256+"'","CHECKOUT_INDEX_SHA = '"+pin("checkout_payload_index.json").sha256+"'","CHECKOUT_INDEX_BYTES = int('"+pin("checkout_payload_index.json").bytes+"')","CHECKOUT_TREE = '"+index.git_tree+"'","len(index['entries']) == int('30')","index['total_payload_bytes'] == int('803857')","index['maximum_payload_bytes'] == int('218799')","len(contents) == int('51')","requirements['required_paths'] == int('51')","requirements['accepted_dependencies'] == 19","'source_object_import_pairs': 19"],
 "install_new_source.py":["hexdigest()=='"+pin("compile_source/first_compile_contract.json").sha256+"'","contract['protected_paths']==int('51')","contract['source_review_status']=='PASS_CANDIDATE110_CONCRETE21_CHECKPOINT_SOURCE_API'","not target.exists() and not target.with_suffix('.olean').exists()","assert before==after","'compiler_calls':0,'checker_calls':0"],
 "compile_source/harness/compile_new_module.py":['if sha(rp)!="'+pin("accepted_imports.json").sha256+'"','if sha(extra_path)!="'+pin("compile_source/harness/execution_inputs.json").sha256+'"','data["accepted_dependency_modules"]!=19','data["target_closure_modules"]!=20','if len(rows)!=38','if len(rows)!=int("51")','"-j1",f"-s{args.stack_kib}","-DwarningAsError=true"','resource.RLIMIT_AS,(8*1024**3,8*1024**3)','timeout=args.seconds','"official_replay":False,"old_import_build":False','protected_after==protected_before'],
 "run_first_compile.py":["PROTECTED_COUNT = int('51')","len(new_closure) == 20","checked(stage / 'source.lean.snapshot', plan['source_sha256'], 21139)","checked(TARGET, plan['source_sha256'], 21139)","'accepted_dependencies': 19","'target_axiom_print_commands': 5","'new_target_axiom_print_commands_added': 0","official['fresh_endpoint_audits'] == 5","review['status'] == plan['required_review_status']","review['decoder_status'] == plan['required_decoder_status']","len(parent_inventory['files']) == 3","state['compile_helper_invocations'] = 1","state['official_helper_invocations'] = 1"],
 "official/run_same_object.py":["SOURCE_BYTES = 21139","endpoint['endpoint_count'] == 5","len(inventory['modules']) == 19","len(original) == int('52')","len(before) == int('74')","'PASS_CANDIDATE110_CONCRETE21_CHECKPOINT_HOSTED_FIRST_COMPILE_AND_OFFICIAL_PACKET'","fresh_endpoint_audits=5","'fresh_endpoint_audits': 5","helper.NS = 'P196.FoldedDFAMonitor.NativeRefinements.'","not G.exists() and not G.is_symlink()","step['stage'], step['command']","all(type(step['returncode']) is int and step['returncode'] == 0","save_completed_step_receipts(rec, rp, binding, before)","'source_recompile': False","query = 'import ' + MODULE"],
 "official/replay_owned_module.py":["names=['Agent104.DFASafety.'+space+'.'+e for e in eps]","m=NS+name","timeout=60","'-j1','-s262144','-DwarningAsError=true'","'source_recompile':False","'sorryAx'in text or 'Lean.ofReduceBool'in text"]
 };
 for(const[p,ss]of Object.entries(currentScopes))for(const s of ss)has(p,s);
 same("helper/target_module","P196.FoldedDFAMonitor.NativeRefinements."+c.name,c.module);
 same("helper/target_endpoints",endpoint.endpoints.map(r=>"Agent104.DFASafety.NativeRefinements."+c.name+"."+r.name),c.endpoints);
 same("official/original_map",shape.original_fixed_files,inputs.protected_files);
 same("official/shape_counts",[shape.original_fixed_count,shape.newly_bound_count,shape.expected_complete_count],[51,23,74]);
 same("official/shape_unique",new Set([...shape.original_fixed_files,...shape.newly_bound_paths].map(r=>r.path)).size,74);
 for(const row of shape.newly_bound_paths){same("official/future_pin/"+row.path,[row.sha256,row.bytes],[null,null]);}
 const stage="/tmp/p196_candidate110_concrete21_checkpoint_first_compile_staging/"+c.name+"/attempt_0001",state=D+"/hosted_first_compile",pkg="$GITHUB_WORKSPACE/"+c.package;
 const expectedBound=[target,target.slice(0,-5)+".olean",...["receipt.json","started.json","source.lean.snapshot","module.olean","compiler.log","mirrors.json"].map(p=>stage+"/"+p),state+"/compiled_only_report.json",state+"/compile_invocation.json",D+"/first_compile_installation.json",...["compile_new_module.py","execution_inputs.json","import_inventory.json","endpoint_plan.json"].map(p=>D+"/harness/"+p),D+"/first_compile_contract.json",D+"/hosted_runtime/NATIVE_RUNTIME_READY.json",...["plan.json","source_manifest.json","dispatch.json","independent_hosted_review.json","official/run_same_object.py","official/replay_owned_module.py"].map(p=>pkg+"/"+p)];
 same("official/23_current_bound_paths",shape.newly_bound_paths.map(r=>r.path),expectedBound);
 same("official/fresh_query",plan.fresh_imported_audit_query,"import "+c.module+"\n"+c.endpoints.map(e=>"#print axioms "+e+"\n").join(""));
 for(const [key,v]of Object.entries({planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:5,first_timeout_seconds:60,official_timeout_per_step:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true}))same("plan/resource/"+key,plan[key],v);
 same("diagnostic/current_pins",[diag.decoder,diag.producer],[{path:"owned_decoder/decode_owned_original.js",...pin("owned_decoder/decode_owned_original.js")},{path:"print_retained_diagnostics.py",...pin("print_retained_diagnostics.py")}]);
 const decoder=files["owned_decoder/decode_owned_original.js"].raw,producer=files["print_retained_diagnostics.py"].raw;
 const decoderRoles=Array.from(decoder.split("  const selections=[")[1].split("\n  ];")[0].matchAll(/\['([^']+)',([^\n]+)\]/g),m=>({role:m[1],expression:m[2]}));
 const producerRoles=Array.from(producer.split("    selections = [")[1].split("\n    ]")[0].matchAll(/\('([^']+)', ([A-Z]+|package) \/ '([^']+)', ([A-Z]+|workspace)\)/g),m=>({role:m[1],expression:(m[2]==="package"?"PACKAGE":m[2])+"+'/"+m[3]+"'",root:m[4]}));
 same("diagnostic/role_count",[decoderRoles.length,producerRoles.length,diag.role_count],[37,37,37]);
 same("diagnostic/ordered_roles",decoderRoles,producerRoles.map(({role,expression})=>({role,expression})));
 same("diagnostic/contract_roles",diag.roles,decoderRoles.map(({role,expression})=>({role,javascript_path_expression:expression})));
 for(const [key,v]of Object.entries({maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,maximum_original_utf8_bytes:67108864,role_count:37})){same("diagnostic/contract/"+key,diag[key],v);same("diagnostic/intake/"+key,intake[key],v);}
 same("diagnostic/source_scope",diag.scope,{module:c.module,source:c.source,endpoint_count:5,endpoints:c.endpoints,accepted_dependencies:19,prospective_target_closure:20,pending_FULL_dependencies:0});
 for(const p of ["owned_decoder/binding_contract.json","original_intake_contract.json"]){const v=json(p);for(const k of Object.keys(v).filter(k=>k.startsWith("actual_")))same("actual-null/"+p+"/"+k,v[k],null);}
 for(const k of ["actual_source_commit","actual_run_id","actual_job_id","actual_compile_receipt","actual_object","actual_kernel_receipt","actual_axiom_receipt"])same("actual-null/plan/"+k,plan[k],null);
 same("intake/one_closed_attempt",[intake.original_log_request_budget,intake.decoder_invocation_budget,intake.archive_read_budget,intake.original_log_requests,intake.decoder_invocations,intake.archive_reads],[1,1,0,0,0,0]);
 for(const s of ['if(!line.includes(\'"kind":"OWNED_\'))continue;','v.files_planned===37&&v.maximum_file_bytes===4194304&&v.maximum_total_bytes===16777216&&v.chunk_bytes===3072','MAX_ORIGINAL_LOG_UTF8_BYTES=67108864','if(code>=0xD800&&code<=0xDFFF)throw Error'])has("owned_decoder/decode_owned_original.js",s);
 check("diagnostic/whole_utf8_precedes_split",decoder.indexOf("originalLogUtf8Bytes>MAX_ORIGINAL_LOG_UTF8_BYTES")<decoder.indexOf("log.split"),true,true);
 for(const s of ["sort_keys=True","os.O_RDONLY | os.O_NOFOLLOW","REFUSED_FILE_CHANGED_DURING_READ","MAX_FILE_BYTES = 4 * 1024 * 1024","MAX_TOTAL_BYTES = 16 * 1024 * 1024","CHUNK_BYTES = 3072"])has("print_retained_diagnostics.py",s);
 for(const s of ["branches: ["+c.branch+"]","PACKAGE: "+c.package,"persist-credentials: false","cancel-in-progress: false","python3 -B -E \"$PACKAGE/run_first_compile.py\"","python3 -B -E \"$PACKAGE/print_retained_diagnostics.py\"","retention-days: 30","include-hidden-files: true"])has("workflow.yml.draft",s);
 same("workflow/no_job_runner_temp",files["workflow.yml.draft"].raw.slice(0,files["workflow.yml.draft"].raw.indexOf("    steps:")).includes("runner.temp"),false);
 for(const[p,q]of [["download_bootstrap_artifacts.py","helpers/download_bootstrap_artifacts.py"],["restore_runtime_portable.py","helpers/restore_runtime_portable.py"]])same("bootstrap/alias/"+p,files[p].raw,files[q].raw);
 const parent=json("history/parent_source_inventory.json");
 same("parent/source_scope",[parent.commit,parent.prefix,parent.files.length],[c.source_commit,c.source_prefix,3]);
 const parentAliases={"Candidate110Concrete21Checkpoint.lean":"compile_source/"+c.name+".lean.txt","source_manifest.json":"reference/source_manifest.json","correction.json":"reference/source_correction.json"};
 for(const r of parent.files){const p=parentAliases[r.path];check("parent/known/"+r.path,!!p,Object.keys(parentAliases),r.path);if(p)same("parent/exact/"+r.path,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob},pin(p));}
 for(const[p,v]of [["plan.json",plan],["requirements.json",req],["scope_and_acceptance_contract.json",json("scope_and_acceptance_contract.json")]]){same("source_only/"+p,v.source_only,true);same("execution_authorized/"+p,v.execution_authorized,false);}
 return {schema:"p196-concrete21-current-data-and-source-predicates-v1",status:checks.every(r=>r.pass)?"PASS_CURRENT_METADATA_AND_EXECUTABLE_PREDICATES":"FAIL_CURRENT_METADATA_AND_EXECUTABLE_PREDICATES",passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass).length,checks,dispatch_paths:dispatch,canonical_counts:counts,source_only:true,subject_program_evaluations:0,compiler_calls:0,checker_calls:0,decoder_calls:0,original_requests:0,old_validators_replayed:0};
}