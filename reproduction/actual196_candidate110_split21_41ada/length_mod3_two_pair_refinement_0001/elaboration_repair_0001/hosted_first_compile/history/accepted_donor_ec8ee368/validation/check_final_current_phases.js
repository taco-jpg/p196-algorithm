function checkGenericLengthFinalPhase(phase,s,donor,H){
 const checks=[];function canon(x){if(x===undefined)return"UNDEFINED";if(x===null||typeof x!=="object")return JSON.stringify(x);if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";}
 const ck=(id,actual,expected)=>{checks.push({id,phase,status:canon(actual)===canon(expected)?"PASS":"FAIL",actual:actual===undefined?{undefined:true}:actual,expected:expected===undefined?{undefined:true}:expected});};
 const yes=(id,a)=>ck(id,a,true),f=s.files,c=s.config,J=path=>JSON.parse(f[path].raw),pin=path=>f[path].pin,text=path=>f[path].raw,p=J("plan.json"),ep=J("compile_source/harness/endpoint_plan.json");
 try{
 if(phase==="current_bindings"){
  for(const[field,path]of Object.entries(s.digest_paths))ck("plan current digest "+field,p[field],pin(path).sha256);
  for(const path of["owned_decoder/binding_contract.json","owned_decoder/role_projection.json","stdout_export_contract.json","original_intake_contract.json"]){
   const o=J(path);for(const field of["decoder","producer","current_role_projection","fixed_role_projection"])if(o[field])ck(path+" "+field,{bytes:o[field].bytes,sha256:o[field].sha256,git_blob:o[field].git_blob},pin(o[field].path));
  }
  const cc=J("compile_source/first_compile_contract.json");
  for(const[field,path]of Object.entries({harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",requirements_sha256:"requirements.json",accepted_import_receipt_sha256:"accepted_imports.json"}))ck("compile contract digest "+field,cc[field],pin(path).sha256);
  ck("compile contract exact Root API",cc.source_review_sha256,c.Root_source_API.sha256);
  ck("compile source file count",p.compile_source_files.length,7);
  for(const row of p.compile_source_files)ck("compile installed file "+row.path,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},pin("compile_source/"+row.path));
  const named=J("metadata/named_dispatch_fields.json");
  ck("27 dispatch digest selectors",named.bindings.length,27);
  for(const row of named.bindings){
   ck("named dispatch current identity "+row.field,row.identity,row.path==="source_manifest.json"?null:pin(row.path));
   if(row.path!=="source_manifest.json")ck("operations required dispatch digest "+row.field,s.required_operations_fields[row.field],pin(row.path).sha256);
  }
  ck("dispatch bindings exact",J("activation_dispatch_contract.json").bindings,named.bindings);
  ck("dispatch expected schema",J("activation_dispatch_contract.json").expected_dispatch_schema,p.dispatch_schema);
  ck("dispatch expected mode",J("activation_dispatch_contract.json").expected_dispatch_mode,p.dispatch_mode);
  ck("ops consumer count",J("activation_dispatch_contract.json").required_review_fields_count,Object.keys(s.required_operations_fields).length);
  ck("decoder consumer count",J("activation_dispatch_contract.json").required_decoder_review_fields_count,Object.keys(s.required_decoder_fields).length);
  const fields={module:c.module,endpoint_count:5,endpoints:c.endpoints,source_sha256:c.source.sha256,source_bytes:6869,source_git_blob:c.source.git_blob,accepted_dependencies:13,target_closure:14,physical_import_paths:26,protected_paths:35,distinct_payloads:34,prospective_compile_protection_entries:36,prospective_official_protection_entries:58,checkout_payload_count:19,checkout_payload_bytes:1236002,checkout_maximum_payload_bytes:800836,Root_source_API_commit:c.Root_source_API_commit};
  for(const[k,v]of Object.entries(fields)){ck("plan exact current scalar "+k,p[k],v);ck("review exact current scalar "+k,s.required_operations_fields[k],v);}
  for(const[k,v]of Object.entries({planned_new_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:5,first_timeout_seconds:60,official_timeout_per_step:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,old_import_compiles:0,old_proof_replays:0,source_only:true,execution_authorized:false,target_compiled:false,full_kernel_acceptance:false,compiler_calls:0,checker_calls:0,decoder_calls:0,original_requests:0,workflow_activations:0,ref_mutations:0,P196:"UNRESOLVED"}))ck("plan bound resource/scope "+k,p[k],v);
  ck("operations expected status",s.required_operations_fields.status,c.operations_status);ck("decoder expected status",s.required_decoder_fields.status,c.decoder_status);
  ck("fresh endpoint plan names",ep.endpoints.map(x=>x.name),c.short_endpoints);ck("fresh qualified endpoint plan",ep.endpoints.map(x=>x.qualified_name),c.endpoints);
  for(const path of["source_only_boundary.json","scope_and_acceptance_contract.json"]){const o=J(path);ck("metadata distinct payloads "+path,o.payload_locators,34);ck("metadata compile protects "+path,o.compile_protections,36);ck("metadata official protects "+path,o.official_protections,58);}
  for(const field of["actual_source_commit","actual_run_id","actual_job_id","actual_object","actual_compile_receipt","actual_kernel_receipt","actual_axiom_receipt"]){ck("plan no invented actual "+field,p[field],null);ck("required no invented actual "+field,s.required_operations_fields[field],null);}
 }
 if(phase==="current_executable_predicates"){
  const harness=text("compile_source/harness/compile_new_module.py"),rest=text("restore_inputs.py"),coord=text("run_first_compile.py"),guard=text("require_actual_dependencies.py"),wrapper=text("official/run_same_object.py"),helper=text("official/replay_owned_module.py"),wf=text("workflow.yml.draft"),installer=text("install_new_source.py");
  const has=(id,body,needle)=>yes(id,body.includes(needle));
  has("operative harness current accepted-import hash",harness,'if sha(rp)!="'+pin("accepted_imports.json").sha256+'"');
  has("operative harness current execution-input hash",harness,'if sha(extra_path)!="'+pin("compile_source/harness/execution_inputs.json").sha256+'"');
  has("operative harness 26 pair-path count",harness,'if len(rows)!=26 or len({row["path"] for row in rows})!=26:');
  has("operative harness 35 total protection paths",harness,'if len(rows)!=35 or len({row["path"] for row in rows})!=35:');
  has("operative harness current module runtime",harness,c.runtime+"/accepted_imports.json");
  has("operative harness exact compiler",harness,p.runtime.compiler_sha256);
  has("restorer current requirements pin",rest,"REQUIREMENTS_SHA = '"+pin("requirements.json").sha256+"'");
  has("restorer current origin requirements pin",rest,"ORIGINAL_REQUIREMENTS_SHA = '"+pin("requirements.json").sha256+"'");
  has("restorer current checkout digest",rest,"CHECKOUT_INDEX_SHA = '"+pin("checkout_payload_index.json").sha256+"'");
  has("restorer current checkout byte size",rest,"CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes);
  has("restorer current checkout tree",rest,"CHECKOUT_TREE = '"+c.checkout.tree+"'");
  has("restorer exact paths/distinct split",rest,"len(rows) == len({x['path'] for x in rows}) == int('35') and len(contents) == int('34')");
  has("restorer main current paths",rest,"requirements['required_paths'] == int('35')");
  has("restorer nineteen entries",rest,"len(index['entries']) == 19");
  has("restorer nineteen actual count",rest,"index['entry_count'] == 19");
  has("restorer current payload sum",rest,"index['total_payload_bytes'] == 1236002");
  has("restorer unchanged max bound",rest,"index['maximum_payload_bytes'] == 800836");
  ck("all restorer Git regex widths",Array.from(rest.matchAll(/re\.fullmatch\('\[0-9a-f\]\{(\d+)\}'/g)).map(x=>Number(x[1])),[40,64,64,40,40,64]);
  ck("coordinator Git width gates",Array.from(coord.matchAll(/re\.fullmatch\('\[0-9a-f\]\{(\d+)\}'/g)).map(x=>Number(x[1])),[40,40]);
  has("coordinator current exact plan",coord,"PLAN_SHA = '"+pin("plan.json").sha256+"'");
  has("coordinator current API SHA",coord,"plan['source_api_review_sha256'] == '"+c.source_API.sha256+"'");
  has("coordinator current source SHA/bytes",coord,"plan['source_sha256'] == '"+c.source.sha256+"' and plan['source_bytes'] == 6869");
  has("coordinator nine source parent paths",coord,"len(parent_inventory['files']) == 9");
  has("coordinator genuine parent key",coord,"parent_inventory['commit'] == plan['compile_preparation_commit']");
  has("coordinator exact endpoint list",coord,"plan['endpoints'] == "+JSON.stringify(c.endpoints));
  has("coordinator current status",coord,"plan['status'] == '"+p.status+"'");
  has("coordinator exact acceptance prerequisites",coord,"'PASS_EXACT_ACCEPTED_CORE_IMPORT_BINDING'");
  has("coordinator independent review must match",coord,"dispatch['expected_parent'] == review['reviewed_commit']");
  has("coordinator parent exact sole",coord,"[row['sha'] for row in commit['parents']] == [dispatch['expected_parent']]");
  has("coordinator single attempt",coord,"run['run_attempt'] == 1");
  has("coordinator named dispatch checks",coord,"review[key] == value and dispatch[key] == value");
  has("coordinator fresh endpoint count",coord,"official['fresh_endpoint_audits'] == 5");
  has("coordinator compile resource command",coord,"'--group', GROUP, '--seconds', '60', '--stack-kib', '262144'");
  has("coordinator warnings fatal",coord,"'-DwarningAsError=true'");
  has("installer current compile contract pin",installer,"hexdigest()=='"+pin("compile_source/first_compile_contract.json").sha256+"'");
  has("installer current source SHA",installer,"=='"+c.source.sha256+"'");
  has("installer current sourceAPI status",installer,"contract['source_review_status']=='"+c.source_API_status+"'");
  has("installer unchanged 35 protections",installer,"contract['protected_paths']==35");
  has("guard actual Root subject selector",guard,"source_review['reviewed_source_commit']");
  has("guard actual Root reviewed source",guard,"root_review['reviewed_source_commit'] == plan['compile_preparation_commit']");
  has("guard raw aliases byte-identical",guard,"root_review_raw == source_review_raw");
  has("guard honest dual API aliases",guard,"contracts['source_API_roles_alias_one_exact_Root_record'] is True");
  has("guard exact current Root schema",guard,"root_review['schema'] == 'p196.root.generic_length_modulo_memory0001.source_api_review.v1'");
  has("guard exact Root compiler counter schema",guard,"type(root_review['compiler_invocations']) is int and root_review['compiler_invocations'] == 0");
  has("guard exact Root null-object schema",guard,"root_review['actual_object'] is None");
  has("guard exact typed source API fields",guard,"type(source_review[key]) is type(expected)");
  has("guard source bytes",guard,"binding['source_bytes'] == plan['source_bytes'] == 6869");
  has("guard 34 distinct contents",guard,"binding['distinct_payloads'] == len(contents) == 34");
  has("guard checkout count",guard,"len(git_rows) == 19 and len(index['entries']) == 19");
  has("guard exact 26 import receipt",guard,"len(import_receipt['protected_files']) == 26");
  has("guard actual canonical evidence map",guard,"{row['path']: row for row in protected} == expected");
  has("wrapper source bytes",wrapper,"SOURCE_BYTES = 6869");
  has("wrapper source SHA",wrapper,"SOURCE_SHA = '"+c.source.sha256+"'");
  has("wrapper exact current review status",wrapper,"'"+c.operations_status+"'");
  has("wrapper short endpoint names",wrapper,'["run_erasure", "acceptance_iff", "length_from_start", "current_aliases_separated", "original196_invariant_lifts"]');
  has("wrapper current import/closure",wrapper,"inventory['prospective_total_module_closure'] == 14 and len(inventory['modules']) == 13");
  has("wrapper original35",wrapper,"len(inputs['protected_files']) == int('35')");
  has("wrapper compile36",wrapper,"len(original) == int('36')");
  has("wrapper official58",wrapper,"len(before) == int('58')");
  has("wrapper exact fresh endpoint invocation keyword",wrapper,"fresh_endpoint_audits=5");
  has("wrapper receipt current5",wrapper,"'fresh_endpoint_audits': 5");
  has("wrapper stage order",wrapper,"['official_kernel_replay', 'imported_axiom_audit'][ordinal]");
  has("wrapper no prior attempt",wrapper,"need(not G.exists() and not G.is_symlink()");
  has("wrapper protected stability",wrapper,"after == before");
  ck("unchanged exact accepted official helper",pin("official/replay_owned_module.py"),donor["official/replay_owned_module.py"].pin);
  has("helper 60 second stages",helper,"timeout=60");
  has("helper 8GiB bounds",helper,"resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))");
  has("helper fresh audit fatal warnings",helper,"'-j1','-s262144','-DwarningAsError=true'");
  has("workflow actual source custody prefix",wf,"            "+c.source_prefix+"\n");
  has("workflow distinct exact branch",wf,"branches: ["+c.branch+"]");
  has("workflow distinct exact concurrency",wf,"group: "+c.branch.replace("research/","research-"));
  has("workflow no concurrency cancellation",wf,"cancel-in-progress: false");
  has("workflow read-only permissions",wf,"permissions:\n  contents: read\n  actions: read");
  has("workflow exact package",wf,"PACKAGE: "+c.package);
  has("workflow current coordinator",wf,'python3 -B -E "$PACKAGE/run_first_compile.py" --package "$PACKAGE"');
  has("workflow exact current source path",wf,"/"+c.module.replaceAll(".","/")+".lean");
  ck("both root/helper bootstrap alias pins",["download_bootstrap_artifacts.py","restore_runtime_portable.py"].map(x=>[pin(x),pin("helpers/"+x)]),["download_bootstrap_artifacts.py","restore_runtime_portable.py"].map(x=>[p.bootstrap_helpers[x.startsWith("download")?"downloader":"runtime_restorer"],p.bootstrap_helpers[x.startsWith("download")?"downloader":"runtime_restorer"]].map(y=>({bytes:y.bytes,sha256:y.sha256,git_blob:y.git_blob}))));
 }
 if(phase==="decoder_and_intake"){
  const dec=text("owned_decoder/decode_owned_original.js"),prod=text("print_retained_diagnostics.py"),projection=J("owned_decoder/role_projection.json"),bc=J("owned_decoder/binding_contract.json"),stdout=J("stdout_export_contract.json"),intake=J("original_intake_contract.json"),old=donor["owned_decoder/decode_owned_original.js"].raw;
  ck("current decoder function",/function (decode\w+OwnedCompileAndOfficialDiagnostics)\(log\)/.exec(dec)?.[1],c.decoder_function);
  ck("ordered 37 canonical roles",projection.roles.length,37);ck("unique 37 canonical role names",new Set(projection.roles.map(x=>x.role)).size,37);
  ck("producer/decoder role names",stdout.roles.map(x=>x.role),bc.roles.map(x=>x.role));
  ck("canonical/current order",projection.roles.map(x=>x.role),bc.roles.map(x=>x.role));
  const variables=projection.variables;
  const expectedVariables={ROOT:"/workspace/scratch/41adaf5a294f",D:"/workspace/scratch/41adaf5a294f/"+c.runtime,STATE:"/workspace/scratch/41adaf5a294f/"+c.runtime+"/hosted_first_compile",STAGING:c.staging+"/"+c.name+"/attempt_0001",ATTEMPT:"/workspace/scratch/41adaf5a294f/"+c.runtime+"/compile_history/"+c.name+"/attempt_0001",PACKAGE:"/home/runner/work/p196-algorithm/p196-algorithm/"+c.package,GATE:"/workspace/scratch/41adaf5a294f/"+c.runtime+"/official_gate",OFFICIAL:"/workspace/scratch/41adaf5a294f/"+c.runtime+"/official_gate/transport_kernel_verification/"+c.name+"/attempt_0001"};
  ck("current symbolic path variables",variables,expectedVariables);
  for(let i=0;i<projection.roles.length;i++){
   const r=projection.roles[i],m=/^([A-Z]+)\+'([^']+)'$/.exec(r.javascript_expression),py=/^([A-Za-z]+) \/ '([^']+)'$/.exec(r.python_expression);
   ck("role ordinal "+r.role,r.index,i);
   yes("decoder exact expression "+r.role,dec.includes("['"+r.role+"',"+r.javascript_expression+"]"));
   yes("producer exact expression "+r.role,prod.includes("('"+r.role+"', "+r.python_expression+", "+r.python_root+")"));
   ck("role JS projection "+r.role,m&&variables[m[1]]+m[2],r.canonical_expected_path);
   ck("role Python projection "+r.role,py&&(py[1]==="package"?variables.PACKAGE:variables[py[1]])+"/"+py[2],r.canonical_expected_path);
   ck("contract exact expression "+r.role,bc.roles[i].javascript_path_expression,r.javascript_expression);
   ck("stdout exact expression "+r.role,stdout.roles[i].python_path_expression,r.python_expression);
  }
  for(const o of[bc,stdout,intake])for(const[k,v]of Object.entries({role_count:37,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,maximum_original_utf8_bytes:67108864}))ck("bound"+o.schema+" "+k,o[k],v);
  for(const o of[bc,stdout,intake])ck("exact current protocol "+o.schema,o.protocol,c.protocol);
  const extractPrefix=x=>x.slice(0,x.indexOf("function decode")),extractGate=x=>x.slice(x.indexOf("  const MAX_ORIGINAL_LOG_UTF8_BYTES"),x.indexOf("  const alphabet=")),extractHelpers=x=>x.slice(x.indexOf("  const alphabet="),x.indexOf("  const ROOT="));
  ck("unchanged hash helper bytes",H.pinText(extractPrefix(dec)),H.pinText(extractPrefix(old)));
  ck("unchanged complete UTF8 gate",H.pinText(extractGate(dec)),H.pinText(extractGate(old)));
  ck("unchanged owned byte helpers",H.pinText(extractHelpers(dec)),H.pinText(extractHelpers(old)));
  ck("whole UTF8 gate size",H.pinText(extractGate(dec)).bytes,566);
  yes("full UTF8 preparse gate precedes protocol parse",dec.indexOf("Full original UTF8 log exceeds")<dec.indexOf("JSON.parse"));
  for(const needle of["v.bytes<=4194304&&total+v.bytes<=16777216","v.chunks===Math.ceil(v.bytes/3072)","records.length===37","original_proof_stage_status:'NOT_INFERRED'","proof_acceptance:false"])yes("decoder fixed guard "+needle,dec.includes(needle));
  ck("maximum two predecode metadata headers",intake.bounded_predecoder_metadata_gate.maximum_headers,2);
  ck("maximum per-header8192",intake.bounded_predecoder_metadata_gate.maximum_header_bytes_each,8192);
  ck("key order independent",intake.bounded_predecoder_metadata_gate.kind_key_order_independent,true);
  ck("whole raw custody before headers",intake.bounded_predecoder_metadata_gate.whole_original_UTF8_bytes_SHA256_Git_before_headers,true);
  ck("no payload in metadata gate",intake.bounded_predecoder_metadata_gate.payload_chunks_or_terminal_inspected,false);
  ck("single original/single decoder/no archive",[intake.original_log_request_budget,intake.decoder_invocation_budget,intake.archive_read_budget],[1,1,0]);
  for(const field of["actual_source_commit","actual_run_id","actual_job_id","actual_attempt","actual_workspace","raw_log","artifact"])ck("actual intake pending "+field,intake[field],null);
  for(const field of["actual_provider_workspace","actual_source_commit","actual_run_id","actual_job_id","actual_attempt","actual_log_sha256","actual_log_bytes","actual_original_binding_review","independent_decoder_source_review","current_operations_commit","current_plan","current_source_manifest"])ck("decoder binding pending "+field,bc[field],null);
  ck("accepted donor proof reviews not replayed",bc.accepted_donor.accepted_checks_replayed,0);
  ck("decoder evaluation count",bc.decoder_invocations,0);ck("producer evaluation count",stdout.producer_invocations,0);
 }
 }catch(e){checks.push({id:"CHECKER_EXCEPTION",phase,status:"FAIL",error:String(e),source_programs_executed:0});}
 return{phase,checks,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status!=="PASS").length,source_programs_executed:0,old_validators_replayed:0};
}
return checkGenericLengthFinalPhase;
