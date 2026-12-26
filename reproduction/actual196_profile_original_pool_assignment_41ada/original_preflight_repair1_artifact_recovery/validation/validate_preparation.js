function validateOriginalPoolRecoveryPreparation(files,H){
 const checks=[],failures=[],stable=v=>Array.isArray(v)?"["+v.map(stable).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}":JSON.stringify(v);
 function eq(name,actual,expected){const pass=stable(actual)===stable(expected);checks.push({name,pass});if(!pass)failures.push({name,actual,expected});}
 const ok=(n,v)=>eq(n,v,true),J=n=>JSON.parse(files[n]),pin=n=>H.identity(files[n]);
 const script=files["export_original_compile_evidence.py"],decoder=files["decode_original_compile_stdout.js"],workflow=files["workflow.yml.draft"];
 const plan=J("plan.json"),S=J("selection_contract.json"),D=J("decoder_contract.json"),budget=J("export_budget.json");
 const failure=J("reference/log_transport_failure.json"),B=J("reference/closed_original_intake_binding.json"),activation=J("reference/original_activation_commit.json");
 const OP=J("reference/original_hosted_plan.json"),I=J("reference/original_import_inventory.json"),E=J("reference/original_execution_inputs.json"),peer=J("parent/independent_review.json");
 const expected={original_run:51920499791,original_job:160526351542,original_attempt:1,original_source:"86a38b1aeb1c601dcf3558f6fa46fdf205fed8c6",original_artifact:17900593497,original_artifact_bytes:40844369,original_artifact_sha256:"f583a38fac473cf99b662c5be5095ca85e0f7c9eae2f3c2798a6822120df912e",original_archive_download_limit:1,central_directory_read_limit:1,selected_member_limit:7,selected_member_bytes_limit:8388608,stdout_raw_bytes_limit:10485760,maximum_directory_entries:16384,previously_acquired_original_body_reads:0,original_log_request_attempts:1,original_raw_log_received:false,original_log_retries:0,original_decoder_invocations:0,proof_calls:0,git_write_calls:0};
 for(const [name,path]of Object.entries({collector:"export_original_compile_evidence.py",workflow:"workflow.yml.draft",decoder:"decode_original_compile_stdout.js"})){
  const d=J("derivations/"+name+".json");let x=files["parent/"+path];eq(name+" parent pin",pin("parent/"+path),d.parent);eq(name+" current pin",pin(path),d.current);
  eq(name+" operation count",d.operation_count,d.operations.length);eq(name+" replacement count",d.replacement_count,d.operations.reduce((a,x)=>a+x.count,0));
  for(let i=0;i<d.operations.length;i++){const o=d.operations[i];eq(name+" forward occurrence "+i,x.split(o.before).length-1,o.count);x=x.split(o.before).join(o.after);}
  eq(name+" complete forward",x,files[path]);
  for(let i=d.operations.length-1;i>=0;i--){const o=d.operations[i];eq(name+" inverse occurrence "+i,x.split(o.after).length-1,o.count);x=x.split(o.after).join(o.before);}
  eq(name+" complete inverse",x,files["parent/"+path]);eq(name+" source executions",d.source_evaluations,0);
 }
 function pythonBlock(text,name){const lines=text.split("\n"),a=lines.findIndex(x=>x.startsWith("def "+name+"("));if(a<0)return null;let b=a+1;while(b<lines.length&&!/^(?:def |class |if __name__)/.test(lines[b]))b++;return lines.slice(a,b).join("\n").trimEnd();}
 const pyNames=["need","sha","strict_json","fields","safe_name","immutable","emit","export_bytes","download_original_artifact"];
 for(const n of pyNames){const old=pythonBlock(files["parent/export_original_compile_evidence.py"],n);ok("Python helper present "+n,old!==null);eq("Python helper unchanged "+n,pythonBlock(script,n),old);}
 function span(t,a,b){const i=t.indexOf(a),j=t.indexOf(b,i+a.length);if(i<0||j<0)throw Error("Metadata helper span");return t.slice(i,j);}
 for(const[n,a,b]of [["sha256Bytes","function sha256Bytes(input) {","function utf8Bytes(text)"],["encode","  function encode(bytes) {","  function decode(value) {"],["decode","  function decode(value) {","  const files={"]])eq("Decoder helper unchanged "+n,span(decoder,a,b),span(files["parent/decode_original_compile_stdout.js"],a,b));
 eq("UTF8 encoder unchanged",decoder.split("\n").find(x=>x.startsWith("function utf8Bytes(")),files["parent/decode_original_compile_stdout.js"].split("\n").find(x=>x.startsWith("function utf8Bytes(")));
 const sl=script.match(/^SELECTED = json\.loads\(r'''([^\n]+)'''\)$/m),il=script.match(/^IDENTITY = json\.loads\(r'''([^\n]+)'''\)$/m);
 ok("Literal selected rows",!!sl);ok("Literal identity",!!il);if(sl)eq("Source exact selected rows",JSON.parse(sl[1]),S.selected_members);if(il)eq("Source exact identity",JSON.parse(il[1]),expected);
 for(const [key,value]of Object.entries(expected))for(const[n,obj]of [["plan",plan],["selection",S],["decoder",D]])eq(n+" identity "+key,obj[key],value);
 eq("Original failure hash",pin("reference/log_transport_failure.json").sha256,"d125edd52d7c533f3350617e6a7662bff989ca221b3931ccbaf35e24ccbe4c90");
 eq("Original failure bytes",pin("reference/log_transport_failure.json").bytes,4240);
 eq("Original closed binding Git",pin("reference/closed_original_intake_binding.json").git_blob,"ac6b39fa0a843f8d57e2e377e20d570fcf408748");
 eq("Exact complete failure binding",failure.binding,B);
 const constants={ARTIFACT:17900593497,SIZE:40844369,SHA:expected.original_artifact_sha256,ORIGINAL_SOURCE:expected.original_source,ORIGINAL_RUN:51920499791,ORIGINAL_JOB:160526351542,ORIGINAL_PARENT:"69fefb2506bcd12871b6c31411bb77f4ba9cc3dd",ORIGINAL_BRANCH:S.original_branch,ORIGINAL_WORKFLOW:S.original_workflow,ARTIFACT_NAME:S.original_artifact_name};
 function scalar(t){t=t.trim();if(/^'[^']*'$/.test(t))return t.slice(1,-1);if(t==="True")return true;if(t==="False")return false;if(t==="None")return null;if(/^\d+$/.test(t))return Number(t);if(t==="'sha256:' + SHA")return"sha256:"+constants.SHA;if(Object.prototype.hasOwnProperty.call(constants,t))return constants[t];throw Error("Unsupported flat metadata literal "+t);}
 let selectors=0;
 for(const[expression,record]of [["failure",failure],["original_binding",B],["original_binding['artifact']",B.artifact],["original_binding['artifact']['workflow_run']",B.artifact.workflow_run]]){
  const marker="fields("+expression+", {",a=script.indexOf(marker),b=script.indexOf("}",a+marker.length);ok("Source literal guard exists "+expression,a>=0&&b>a);
  const keys=new Set();for(const field of script.slice(a+marker.length,b).split(",")){if(!field.trim())continue;const m=field.trim().match(/^'([^']+)':\s*([\s\S]+)$/);if(!m||keys.has(m[1]))throw Error("Flat field shape");keys.add(m[1]);eq("Exact consumed JSON "+expression+"."+m[1],record[m[1]],scalar(m[2]));selectors++;}
 }
 eq("Original activation",activation.sha,expected.original_source);eq("Original single operations parent",activation.parents.map(x=>x.sha),[constants.ORIGINAL_PARENT]);
 for(const[k,v]of Object.entries({original_log_requests:1,decoder_invocations:0,original_artifact_reads:0,original_intake_closed:true,actual_compiler_receipt:null,actual_object:null,proof_acceptance:false}))eq("Closed observed "+k,B[k],v);
 eq("Unknown log cause",failure.cause,"UNKNOWN");eq("No log retry",failure.log_retry_authorized,false);
 eq("Exact7758 source bytes",pin("reference/original_source.lean.txt").bytes,7758);
 eq("Exact source hash",pin("reference/original_source.lean.txt").sha256,"ba68556396cafdc1f32da8734ca113b3ccb386b75e1b2e79623cc5bc77aa8599");
 eq("Source member pin",S.selected_members[2].expected_sha256,pin("reference/original_source.lean.txt").sha256);
 eq("Inventory member pin",S.selected_members[6].expected_sha256,pin("reference/original_import_inventory.json").sha256);
 eq("Inventory member size",S.selected_members[6].maximum_bytes,pin("reference/original_import_inventory.json").bytes);
 eq("Current89 import rows",I.modules.length,89);eq("Unique89 import names",new Set(I.modules.map(x=>x.module)).size,89);
 eq("Current89/90 scope",[OP.accepted_dependencies,OP.target_closure],[89,90]);
 eq("Current original two endpoints",OP.endpoint_count,2);eq("Recovery same two endpoints",plan.expected_endpoint_count,2);
 eq("Current2853 full input rows",E.protected_files.length,2853);eq("Current2853 unique paths",new Set(E.protected_files.map(x=>x.path)).size,2853);
 ok("Every original input descriptor present",E.protected_files.every(x=>typeof x.path==="string"&&/^[0-9a-f]{64}$/.test(x.sha256)&&Number.isSafeInteger(x.bytes)&&x.bytes>=0));
 eq("Current input-map exact pin",pin("reference/original_execution_inputs.json").sha256,plan.original_execution_inputs_sha256);
 eq("Expected2854 compile protections",OP.prospective_compile_protection_entries,2854);eq("Recovered map expectation",plan.prospective_original_protection_entries,2854);
 const ST="tmp/p196_profile_original_pool_assignment_first_compile_staging/ProfileOriginalPoolAssignment/attempt_0001",D0="workspace/scratch/41adaf5a294f/profile_original_pool_assignment/first_compile";
 const paths=[ST+"/receipt.json",ST+"/module.olean",ST+"/source.lean.snapshot",ST+"/compiler.log",D0+"/hosted_first_compile/compiled_only_report.json",D0+"/first_compile_installation.json",D0+"/harness/import_inventory.json"];
 eq("Exactly seven selected roles",S.selected_members.map(x=>x.role),["compile_receipt","compiled_object","source_snapshot","compiler_log","compiled_only_report","installation_receipt","import_inventory"]);
 for(let i=0;i<paths.length;i++){const x=S.selected_members[i];eq("Exact owned path "+x.role,x.candidates,[paths[i]]);ok("Exact member bounds "+x.role,Number.isSafeInteger(x.minimum_bytes)&&Number.isSafeInteger(x.maximum_bytes)&&x.minimum_bytes>=0&&x.maximum_bytes>=x.minimum_bytes&&x.maximum_bytes<=4194304);}
 for(const suffix of ["/tmp/p196_profile_original_pool_assignment_first_compile_staging","/"+D0+"/harness","/"+D0+"/first_compile_installation.json"])ok("Original upload includes "+suffix,files["reference/original_workflow.yml.txt"].includes(suffix));
 ok("Original harness staging root",files["reference/original_harness.py.txt"].includes("/tmp/p196_profile_original_pool_assignment_first_compile_staging"));
 ok("Original installer preserves inventory",files["reference/original_installer.py.txt"].includes("'import_inventory.json'"));
 const labels=["provider/export_source_commit.json","provider/export_source_runs.json","provider/original_run.json","provider/original_artifact.json","selected_directory_metadata.json",...S.selected_members.map(x=>"original/"+x.role),"execution_receipt.json"];
 eq("Thirteen source labels",JSON.parse(decoder.match(/const allowed=(\[[^\n]+\]); let lastRole/)[1]),labels);eq("Thirteen contract labels",D.labels,labels);
 eq("Decoder exact selections",JSON.parse(decoder.match(/const selections=(\[[^\n]+\]);/)[1]),S.selected_members);
 eq("Decoder exact maxima",JSON.parse(decoder.match(/const limits=(\[[^\n]+?\]), minimum=/)[1]),D.limits);
 eq("Decoder exact minima",JSON.parse(decoder.match(/minimum=(\[[^\n]+\]);/)[1]),D.minimum);
 for(const token of ["const logPin=","JSON.parse(","log.split("])ok("Whole UTF8 bound before "+token,decoder.indexOf("for(const point of log)")<decoder.indexOf(token));
 ok("Unpaired surrogates rejected",decoder.includes("code>=0xD800&&code<=0xDFFF"));
 ok("Full UTF8 count ties raw log hash",decoder.includes("logPin.bytes===originalLogUtf8Bytes&&logPin.bytes<=33554432"));
 eq("Whole raw log cap",decoder.match(/MAX_ORIGINAL_LOG_UTF8_BYTES=(\d+)/)[1],"33554432");
 eq("Shared producer decoder protocol",script.includes("PREFIX = '"+D.protocol+"'")&&decoder.includes("prefix='"+D.protocol+"'"),true);
 for(const[name,re,n]of [["ZipFile site",/with zipfile\.ZipFile\(archive\)/g,1],["Directory site",/saved\.infolist\(\)/g,1],["Selected read site",/saved\.open\(info, 'r'\)/g,1],["Original acquisition site",/download_original_artifact\(archive\)/g,1]])eq(name,(script.match(re)||[]).length,n);
 ok("Archive size and hash before ZIP use",script.includes("count == SIZE and digest.hexdigest() == SHA")&&script.indexOf("download_original_artifact(archive)")<script.indexOf("with zipfile.ZipFile(archive)"));
 ok("Seven and aggregate checked before body reads",script.indexOf("need(len(chosen) == 7 and total <= MAX_SELECTED_TOTAL")<script.indexOf("saved.open(info, 'r')"));
 ok("Only exact unique member lookup",script.includes("x.filename in row['candidates']")&&script.includes("len(matches) == 1"));
 ok("No full or broad body extraction",!/\bextract(?:all)?\(|saved\.read\(/.test(script));
 ok("No original log API",!script.includes("fetch_workflow_job_logs")&&!script.includes("/logs"));
 ok("No subject evaluator",!/\bsubprocess\b|\bimportlib\b|\bexec\(|\beval\(|\bos\.system\(/.test(script));
 ok("No proof helper invocation",!script.includes("lean4checker")&&!script.includes("compile_new_module.py"));
 for(const token of ["'unselected_body_reads': 0","'other_member_bodies_read': 0","not out.exists() and not out.is_symlink()","need(len(raw_record) <= 65536","'original_receipts_reserialized': False","'original_log_transport_cause': 'UNKNOWN'"])ok("Collector boundary "+token,script.includes(token));
 for(const token of ["permissions:\n  contents: read\n  actions: read\n","persist-credentials: false","actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/setup-python@a26af69be951a213d495a4c3e4e4022e16d87065","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02","timeout-minutes: 15","if: always()","path: ${{ runner.temp }}/p196_original_pool_assignment_artifact_recovery_51920499791/","paths:\n      - "+plan.workflow_path])ok("Workflow boundary "+token,workflow.includes(token));
 ok("No write permissions",!/\bwrite\b/.test(workflow));eq("No active workflow prepared",Object.keys(files).some(k=>k.startsWith(".github/workflows/")),false);
 for(const[k,path]of Object.entries({script_sha256:"export_original_compile_evidence.py",workflow_sha256:"workflow.yml.draft",decoder_sha256:"decode_original_compile_stdout.js",decoder_contract_sha256:"decoder_contract.json",selection_contract_sha256:"selection_contract.json",export_budget_sha256:"export_budget.json"}))eq("Named file digest "+k,plan[k],pin(path).sha256);
 eq("Decoder contract source digest",D.decoder_sha256,pin("decode_original_compile_stdout.js").sha256);
 eq("Collector contract constant",script.match(/^SELECTION_CONTRACT_SHA = '([0-9a-f]{64})'$/m)[1],pin("selection_contract.json").sha256);
 for(const k of ["recovery_source","recovery_run","recovery_job","recovery_attempt","log_sha256","log_bytes","provider_run","provider_job","independent_review_sha256"])eq("Unbound actual "+k,D.actual_binding_template[k],null);
 for(const k of ["original_file_count","actual_original_compile_receipt_sha256","actual_original_object_sha256","actual_original_object_bytes","actual_original_compile_status","actual_original_protected_count"])eq("Unknown original result "+k,plan[k],null);
 eq("Budget labels",budget.per_file_upper_bounds.map(x=>x.label),labels);
 for(let i=0;i<budget.per_file_upper_bounds.length;i++){const x=budget.per_file_upper_bounds[i];eq("Raw budget "+x.label,x.maximum_raw_bytes,D.limits[i]);eq("Base64 padding "+x.label,x.base64_upper_bytes,4*Math.ceil(x.maximum_raw_bytes/3));eq("Chunk rounding "+x.label,x.maximum_chunks,Math.ceil(x.maximum_raw_bytes/3072));}
 eq("Base64 sum",budget.sum_per_file_base64_upper_bound,budget.per_file_upper_bounds.reduce((a,x)=>a+x.base64_upper_bytes,0));
 eq("Chunk sum",budget.maximum_modeled_chunks,budget.per_file_upper_bounds.reduce((a,x)=>a+x.maximum_chunks,0));
 eq("Aggregate selected plus metadata",budget.aggregate_raw_maximum,budget.maximum_selected_raw_bytes+budget.metadata_raw_maximum);
 ok("Aggregate within stdout bound",budget.aggregate_raw_maximum<=budget.producer_hard_raw_limit);ok("Protocol envelope within whole log cap",budget.conservative_protocol_envelope_bytes<budget.maximum_accepted_recovery_log_bytes);
 eq("Adopted parent verdict",peer.status,"PASS_ORIGINAL_NUMERIC_EXTENSION_SELECTED_COMPILE_RECOVERY_SOURCE");
 eq("Adopted parent exact source",peer.reviewed_commit,"d548b49b2fb1c0bfa851f39ab11ce3bc54bf148e");
 for(const[k,path]of Object.entries({script_sha256:"export_original_compile_evidence.py",decoder_sha256:"decode_original_compile_stdout.js",workflow_sha256:"workflow.yml.draft"}))eq("Parent peer pin "+k,peer[k],pin("parent/"+path).sha256);
 for(const[path,row]of Object.entries(J("validation/reference_identities.json").references))for(const k of ["git_blob","sha256","bytes"])eq("Exact retained source "+path+" "+k,pin(path)[k],row[k]);
 return{schema:"p196-original-pool-recovery-source-validation-v1",status:failures.length?"FAIL_SOURCE_METADATA_CHECK":"PASS_ALL_SOURCE_METADATA_CHECKS",all_checks_pass:failures.length===0,checks:checks.length,failed_checks:failures.length,results:checks,failures,new_observation_JSON_selectors_checked:selectors,unchanged_python_helpers:pyNames.length,unchanged_decoder_byte_helpers:3,additional_unchanged_UTF8_encoder:1,exact_source_derivatives:3,collector_calls:0,decoder_calls:0,original_log_reads:0,original_artifact_reads:0,archive_directory_reads:0,compiler_calls:0,checker_calls:0,proof_calls:0,source_AST_calls:0,source_only:true,execution_authorized:false};
}
