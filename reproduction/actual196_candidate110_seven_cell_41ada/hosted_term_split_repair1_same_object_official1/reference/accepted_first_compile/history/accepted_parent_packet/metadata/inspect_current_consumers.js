function inspectSevenCellCurrentConsumers(input,H){
 const {config:C,raws:F,data:A,programsB:B,programsC:D}=input,checks=[],observations=[];
 const J=p=>JSON.parse(F[p]),pin=p=>H.pinText(F[p]);
 const eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b});
 const yes=(id,p,detail)=>checks.push({id,pass:!!p,actual:detail??p,expected:true});
 const plan=J("plan.json"),req=J("requirements.json"),idx=J("checkout_payload_index.json"),transport=J("checkout_transport_contract.json"),contract=J("compile_source/first_compile_contract.json"),epi=J("compile_source/harness/endpoint_plan.json"),execution=J("compile_source/harness/execution_inputs.json"),dc=J("decoder/new_source_contract.json"),projection=J("decoder/role_projection.json"),intake=J("original_intake_binding_contract.json"),ac=J("acceptance_contracts.json"),binding=J("dependency_binding.json");
 const runtimeRoot="/workspace/scratch/41adaf5a294f/"+C.runtime;
 const coordinator=F["run_first_compile.py"],guard=F["require_actual_dependencies.py"],restorer=F["restore_inputs.py"],installer=F["install_new_source.py"],harness=F["compile_source/harness/compile_new_module.py"],workflow=F["workflow.yml.draft"],decoder=F["decoder/decode_owned_original.js"],producer=F["print_retained_diagnostics.py"];
 for(const [k,p]of Object.entries(D.program_digest_pairs))eq("Current plan program/data pin "+k,plan[k],pin(p).sha256);
 for(const row of plan.compile_source_files)eq("Current installer source-file identity "+row.path,{sha256:row.sha256,bytes:row.bytes},{sha256:pin("compile_source/"+row.path).sha256,bytes:pin("compile_source/"+row.path).bytes});
 eq("Installer contract literal",(installer.match(/contract_raw\)\.hexdigest\(\)==\'([0-9a-f]{64})\'/)||[])[1],pin("compile_source/first_compile_contract.json").sha256);
 eq("Harness execution-input literal",(harness.match(/sha\(extra_path\)!="([0-9a-f]{64})"/)||[])[1],pin("compile_source/harness/execution_inputs.json").sha256);
 eq("Harness accepted-import literal",(harness.match(/sha\(rp\)!="([0-9a-f]{64})"/)||[])[1],pin("accepted_imports.json").sha256);
 eq("Coordinator plan literal",(coordinator.match(/PLAN_SHA = '([0-9a-f]{64})'/)||[])[1],pin("plan.json").sha256);
 for(const key of ["REQUIREMENTS_SHA","ORIGINAL_REQUIREMENTS_SHA"])eq("Restorer "+key,(restorer.match(new RegExp("^"+key+" = '([0-9a-f]{64})'","m"))||[])[1],pin("requirements.json").sha256);
 eq("Restorer checkout digest",(restorer.match(/CHECKOUT_INDEX_SHA = '([0-9a-f]{64})'/)||[])[1],pin("checkout_payload_index.json").sha256);
 eq("Restorer checkout bytes",Number((restorer.match(/CHECKOUT_INDEX_BYTES = ([0-9]+)/)||[])[1]),pin("checkout_payload_index.json").bytes);
 eq("Restorer checkout tree",(restorer.match(/CHECKOUT_TREE = '([0-9a-f]{40})'/)||[])[1],idx.git_tree);
 const total=idx.entries.reduce((n,r)=>n+r.bytes,0),maximum=Math.max(...idx.entries.map(r=>r.bytes));
 eq("Current checkout count",idx.entries.length,20);eq("Current checkout declared sum",idx.total_payload_bytes,total);eq("Current checkout plan sum",plan.checkout_payload_bytes,total);eq("Current checkout transport sum",transport.checkout.total_payload_bytes,total);
 eq("Current checkout declared maximum",idx.maximum_payload_bytes,maximum);eq("Current checkout plan maximum",plan.checkout_maximum_payload_bytes,maximum);eq("Current checkout transport maximum",transport.checkout.maximum_payload_bytes,maximum);
 yes("Current executable checkout sum",restorer.includes("index['total_payload_bytes'] == "+total),total);
 yes("Current executable checkout maximum",restorer.includes("index['maximum_payload_bytes'] == "+maximum)&&restorer.includes("0 <= row['bytes'] <= "+maximum),maximum);
 yes("Current executable checkout count",restorer.includes("len(index['entries']) == 20")&&restorer.includes("index['entry_count'] == 20"),20);
 yes("Current dependency checkout count",guard.includes("len(git_rows) == 20")&&guard.includes("transport['checkout']['unique_payloads'] == 20"),20);
 eq("Current requirement count",req.destinations.length,35);eq("Current requirement unique payloads",Object.keys(req.contents).length,35);
 eq("Current protection count",execution.protected_files.length,35);eq("Current target additive count",plan.prospective_compile_protection_entries,36);
 eq("Current restored/input path mapping",execution.protected_files,req.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})));
 eq("Current requirement exact byte sum",req.required_bytes,req.destinations.reduce((n,r)=>n+r.bytes,0));eq("Current requirement unique byte sum",req.unique_bytes,Object.values(req.contents).reduce((n,r)=>n+r.bytes,0));
 yes("Current executable protection counts",coordinator.includes("PROTECTED_COUNT = int('35')")&&installer.includes("contract['protected_paths']==35")&&harness.includes('len(rows)!=35')&&restorer.includes("int('35')")&&guard.includes("len(protected) == len({row['path'] for row in protected}) == 35"),35);
 for(const row of req.destinations){const r=req.contents[row.content_key];eq("Current locator binding "+row.path,{bytes:r?.bytes,sha256:r?.sha256},{bytes:row.bytes,sha256:row.sha256});if(r?.kind==="git_blob")yes("Current Git row checkout "+row.path,idx.entries.some(i=>i.sha256===r.sha256&&i.git_blob===r.blob&&i.bytes===r.bytes),row.content_key);}
 eq("Current source identity",pin("compile_source/"+C.name+".lean.txt"),{bytes:3410,sha256:"dbfe322ea7f8a0b2fe11b7e9ef354cd9b4946ddbe5be53bf84008eff8027847b",git_blob:"cbfa7fa56dce45e52babc5baab9c6cf1ac7911d4"});
 for(const x of [plan,contract,epi,binding]){eq("Current source SHA "+x.schema,x.source_sha256,A.source_pin.sha256);eq("Current source bytes "+x.schema,x.source_bytes,3410);}
 yes("Current executable source-size guards",guard.includes("plan['source_bytes'] == 3410")&&coordinator.includes("checked(TARGET, plan['source_sha256'], 3410)"),3410);
 eq("Current compile source command",plan.compiler_command,["python3","-B",C.runtime+"/harness/compile_new_module.py",C.module,"--group",C.name,"--seconds","60","--stack-kib","262144"]);
 yes("Unchanged strict command controls",coordinator.includes("'-j1', '-s262144', '-DwarningAsError=true'")&&harness.includes('"virtual_memory_limit_bytes":8*1024**3')&&harness.includes('"timeout_seconds":args.seconds'),true);
 eq("Current fixed time and VM",[plan.first_timeout_seconds,contract.compiler_timeout_seconds,plan.address_space_limit_bytes,contract.address_space_limit_bytes,plan.lean_threads,plan.stack_kib],[60,60,8589934592,8589934592,1,262144]);
 const target="/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/"+C.module.replaceAll(".","/")+".lean";
 yes("Fresh target path outside old map",!execution.protected_files.some(r=>r.path===target||r.path===target.replace(/\.lean$/,".olean")),target);
 yes("Reviewed target source separately protected",execution.protected_files.some(r=>r.path===runtimeRoot+"/reviewed_input/"+C.name+".lean.txt"&&r.sha256===A.source_pin.sha256),true);
 yes("Current RootAPI separately protected",execution.protected_files.some(r=>r.path===runtimeRoot+"/source_Root_API_review.json"&&r.sha256===A.Root_API_pin.sha256),true);
 eq("Current RootAPI plan pin",plan.Root_source_api_review_sha256,pin("reference/current_Root_source_API_review.json").sha256);
 eq("Current RootAPI contract descriptor",ac.Root_source_api.actual_review,binding.Root_source_api_review);
 yes("Current RootAPI executable selector loop",guard.includes("for key, expected in root_contract['required_fields'].items():")&&guard.includes("root_review['independent_review']['record']['sha256'] == plan['source_api_review_sha256']"),true);
 for(const [section,p]of [["source_api","compile_source/independent_source_API_review.json"],["Root_source_api","reference/current_Root_source_API_review.json"]])for(const [k,v]of Object.entries(ac[section].required_fields))eq("Current exact "+section+" selector "+k,J(p)[k],v);
 eq("Current parent source count",plan.parent_source_files,6);eq("Current parent inventory count",J("history/parent_source_inventory.json").files.length,6);
 yes("Current executable parent count",coordinator.includes("len(parent_inventory['files']) == 6"),6);
 eq("Current parent source prefix",plan.parent_source_prefix,C.source_prefix);
 yes("Workflow current source prefix",workflow.includes(C.source_prefix)&&!workflow.includes(C.project+"/source_preparation"),C.source_prefix);
 yes("Workflow read-only permissions",workflow.includes("  contents: read\n  actions: read\n")&&!workflow.includes("contents: write"),true);
 yes("Workflow one owned branch",workflow.includes("branches: ["+C.branch+"]")&&workflow.includes("PACKAGE: "+C.prefix),C.branch);
 yes("Workflow current canonical target",workflow.includes(target)&&workflow.includes(target.replace(/\.lean$/,".olean")),target);
 eq("Current ordered endpoints",plan.endpoints,C.endpoints);eq("Current endpoint plan",epi.endpoints,C.endpoints);eq("Current compile contract endpoints",contract.endpoints,C.endpoints);
 for(const ep of C.endpoints){yes("Current coordinator endpoint "+ep,coordinator.includes("'"+ep+"'"),ep);yes("Unchanged target axiom-print endpoint "+ep,F["compile_source/"+C.name+".lean.txt"].includes("#print axioms "+ep),ep);}
 eq("Current fresh target stages",[plan.hosted_target_compile_limit,plan.old_import_compiles,plan.old_proof_replays,plan.official_replays,plan.fresh_imported_axiom_audits,plan.full_kernel_acceptance],[1,0,0,0,0,false]);
 for(const k of ["first_compile_run_id","first_compile_job_id","first_compile_source_commit","first_compile_artifact_id","actual_compile_receipt","actual_object","actual_compiled_only_report","independent_hosted_review_sha256"])eq("Current future actual slot "+k,plan[k],null);
 for(const k of ["actual_source_commit","actual_run_id","actual_job_id","actual_attempt","actual_event","actual_original_log","actual_artifact","actual_workspace"])eq("Current decoder actual slot "+k,intake[k],null);
 eq("Current decoder projection producer",projection.producer_sha256,pin("print_retained_diagnostics.py").sha256);eq("Current decoder projection source",projection.decoder_sha256,pin("decoder/decode_owned_original.js").sha256);
 eq("Current decoder role count",projection.roles.length,23);eq("Current decoder descriptor",dc.decoder.sha256,plan.decoder_sha256);
 eq("Current decoder guard status",dc.required_review_status,plan.required_decoder_review_status);yes("Current decoder source gate consumed",coordinator.includes("review['decoder_status'] == plan['required_decoder_review_status']"),true);
 eq("Current decoder intake plan",intake.plan.sha256,pin("plan.json").sha256);eq("Current decoder intake coordinator",intake.coordinator.sha256,pin("run_first_compile.py").sha256);
 eq("Current decoder intake projection",intake.fixed_role_projection.sha256,pin("decoder/role_projection.json").sha256);
 eq("Current decoder bounds",[dc.maximum_file_bytes,dc.maximum_total_bytes,dc.chunk_bytes,dc.maximum_original_log_utf8_bytes],[4194304,16777216,3072,67108864]);
 yes("Key-order-independent protocol selector retained",decoder.includes("if(!line.includes('\"kind\":\"OWNED_'))continue;"),true);
 yes("Whole-input preparse gate retained",decoder.indexOf("Full original UTF8 log exceeds")<decoder.indexOf("log.split")&&decoder.indexOf("log.split")<decoder.indexOf("JSON.parse(line.slice"),true);
 const helpers=[["sha256Bytes","function sha256Bytes(input) {","\nfunction decode"],["encode","  function encode(bytes) {","  function decode(value) {"],["decode","  function decode(value) {","  const ROOT="],["sameObject","  function sameObject(a,b) {","  function header(v)"],["header","  function header(v) {","  const files="]];
 const helperRecords=[];
 for(const [name,start,end]of helpers){const take=s=>{const a=s.indexOf(start),b=s.indexOf(end,a+start.length);return a>=0&&b>a?s.slice(a,b):null;};const old=take(input.parent_decoder),now=take(decoder);yes("Unchanged byte helper "+name,typeof old==="string"&&old===now,name);helperRecords.push({name,bytes:now===null?null:H.pinText(now).bytes,sha256:now===null?null:H.pinText(now).sha256,unchanged:old===now});}
 const takeGate=s=>{const a=s.indexOf("  const MAX_ORIGINAL_LOG_UTF8_BYTES="),z=s.indexOf("  const alphabet=",a);return s.slice(a,z);};eq("Unchanged whole UTF8 gate",takeGate(decoder),takeGate(input.parent_decoder));eq("Whole UTF8 gate byte count",H.pinText(takeGate(decoder)).bytes,566);
 const planKeys=[...new Set([...coordinator.matchAll(/\bplan\['([^']+)'\]/g),...guard.matchAll(/\bplan\['([^']+)'\]/g)].map(m=>m[1]))];for(const k of planKeys)yes("Current consumed plan selector "+k,Object.hasOwn(plan,k),k);
 const bindStart=coordinator.indexOf("    bindings = {"),bindEnd=coordinator.indexOf("    for key, value in bindings.items():",bindStart),span=coordinator.slice(bindStart,bindEnd);
 const dispatch=[];for(const m of span.matchAll(/'([A-Za-z0-9_]+)':\s*([^\n,}]+)/g)){const key=m[1],expression=m[2].trim();let value=null;if(expression==="PLAN_SHA")value=pin("plan.json").sha256;else if(expression==="digest(Path(__file__))")value=pin("run_first_compile.py").sha256;else if(expression==="digest(package / 'source_manifest.json')")value="__CURRENT_SOURCE_MANIFEST_SHA256__";else if(expression==="digest(package / 'original_intake_binding_contract.json')")value=pin("original_intake_binding_contract.json").sha256;else{const z=expression.match(/^plan\['([^']+)'\]$/);if(z)value=plan[z[1]];}yes("Current dispatch literal "+key,typeof value==="string"&&value.length>0,{key,expression});dispatch.push({key,expression,value});}
 eq("Current dispatch digest count",dispatch.length,26);
 const schemaCases=[["binding['schema'] == '",binding.schema,guard],["contracts['schema'] == '",ac.schema,guard],["source_inventory['schema'] == '",J("reference/accepted_source_inventory.json").schema,guard],["import_receipt['schema'] == '",J("accepted_imports.json").schema,guard],["index['schema'] == '",idx.schema,restorer],["contract['schema']=='",contract.schema,installer]];
 for(const [prefix,value,s]of schemaCases)yes("Current executable schema "+value,s.includes(prefix+value+"'"),value);
 const unchanged=[];
 function functions(s){const marks=[...s.matchAll(/^(?:def|class) ([A-Za-z0-9_]+)/gm)].map(m=>({name:m[1],at:m.index}));return Object.fromEntries(marks.map((m,i)=>[m.name,s.slice(m.at,i+1<marks.length?marks[i+1].at:s.length)]));}
 for(const der of [...B.derivations,...D.derivations]){const old=der.path==="print_retained_diagnostics.py"?input.parent_producer:input.donor[der.path];if(!old||!der.path.endsWith(".py"))continue;const x=functions(old),y=functions(F[der.path]);for(const [name,s]of Object.entries(x))if(y[name]===s)unchanged.push({path:der.path,name,...H.pinText(s)});}
 return{schema:"p196-candidate110-seven-cell-new-consumer-source-checks-v1",source_only:true,status:checks.every(r=>r.pass)?"PASS_NEW_CURRENT_SOURCE_DATA_COMPARISONS":"INCOMPLETE_NEW_SOURCE_DATA_COMPARISONS",checks,passes:checks.filter(r=>r.pass).length,failures:checks.filter(r=>!r.pass),helpers:helperRecords,dispatch_fields:dispatch,dispatch_source_sha256:pin("run_first_compile.py").sha256,unchanged_top_level_blocks:unchanged,subject_calls:0,decoder_calls:0,producer_calls:0,compiler_calls:0,proof_calls:0,old_validator_replays:0,original_log_requests:0,original_archive_requests:0};
}
