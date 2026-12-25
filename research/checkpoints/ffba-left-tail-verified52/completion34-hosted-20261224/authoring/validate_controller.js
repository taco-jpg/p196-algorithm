function validate34(p,H,extract){
 const C=[],ok=(n,v,d)=>{C.push({name:n,status:v?"PASS":"FAIL",detail:d});if(!v)throw Error(n);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),B=s=>unescape(encodeURIComponent(s)).length;
 const literal=n=>JSON.parse(p.runner.split("\n").find(l=>l.startsWith(n+" = ")).slice(n.length+3));
 const embedded=n=>{const s=p.runner.split("\n").find(l=>l.startsWith(n+" = json.loads("));return JSON.parse(JSON.parse(s.slice((n+" = json.loads(").length,-1)));};
 const control=JSON.parse(p.control),binding=JSON.parse(p.binding),aggregate=JSON.parse(p.aggregate),expected=new Map();
 for(const[k,v]of Object.entries(p.pins))ok("Current pin "+k,literal(k)===v,v);
 ok("Full target rows",eq(embedded("REVIEWED_TARGET_ROWS"),p.manifest.targets),27);
 ok("Full scope",eq(embedded("TARGET_SCOPE"),p.manifest.scope)&&eq(aggregate.scope,p.manifest.scope),true);
 ok("Full original context",eq(embedded("ACCEPTED_CONTEXT"),p.manifest.accepted_context)&&eq(aggregate.accepted_context,p.manifest.accepted_context),true);
 ok("Current statuses",p.manifest.status==="FROZEN_SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"&&aggregate.status==="PASS_CLOUD_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING",true);
 for(const[path,t]of Object.entries(p.sourceFiles))expected.set(p.sourcePrefix+"/"+path,{sha256:H(t),bytes:B(t)});
 for(const r of p.intakeFiles)expected.set(p.intakePrefix+"/"+r.relative_path,{sha256:r.sha256,bytes:r.bytes});
 for(const[path,t]of Object.entries(p.controls))expected.set(path,{sha256:H(t),bytes:B(t)});
 expected.set(p.downloader.path,{sha256:p.downloader.sha256,bytes:p.downloader.bytes});
 ok("Complete distinct input partition",expected.size===p.inputCount&&control.files.length===p.inputCount&&new Set(control.files.map(r=>r.path)).size===p.inputCount,true);
 for(const r of control.files){const e=expected.get(r.path);ok("Input "+r.path,!!e&&r.sha256===e.sha256&&r.bytes===e.bytes,r.sha256);}
 for(const r of binding.actual_tree_file_readbacks){const e=expected.get(r.path);ok("Source tree "+r.relative_path,!!e&&r.sha256===e.sha256&&r.source_sha256===e.sha256&&r.bytes===e.bytes&&r.utf8_bytes===e.bytes&&r.exact===true,r.git_blob_sha);}
 ok("465/current486/8/1 partition",Object.keys(p.sourceFiles).length===465&&p.intakeFiles.length===p.intakeCount&&Object.keys(p.controls).length===8,true);
 ok("Two roots and17 direct tuples",binding.new_registry_roots.length===2&&eq(binding.new_registry_roots,aggregate.source_packet.roots)&&binding.accepted_direct_dependencies.length===17&&eq(binding.accepted_direct_dependencies,p.manifest.accepted_direct_dependencies),true);
 const accepted=new Map(p.core.pairs.map(r=>[r.module,r]));ok("486 accepted modules excluded",accepted.size===486&&p.manifest.targets.every(r=>!accepted.has(r.module)),486);
 for(const r of p.manifest.accepted_direct_dependencies)ok("Accepted tuple "+r.module,eq(r,accepted.get(r.module)),r.object_sha256);
 ok("27/57 registry",eq(p.registry.Completion34.modules,p.manifest.targets.map(r=>r.module))&&eq(p.registry.Completion34.endpoints,p.manifest.targets.flatMap(r=>r.endpoints))&&p.registry.Completion34.endpoints.length===57,true);
 for(const n of ["gate_targets","read_plan","main"])ok("Protected "+n,extract(p.runner,n)===extract(p.baseline33,n)&&extract(p.runner,n)===extract(p.baseline13,n),H(extract(p.runner,n)));
 ok("486 adapter and parser",p.runner.includes('INTAKE_DIR/"intake_reuse486.py"')&&p.validator.includes('PARSER_RELATIVE=="'+p.parser+'"'),true);
 ok("Original33 artifact only",p.workflow.includes('"id":17847905705,"size_in_bytes":462905302,"sha256":"45f7518aaa4283cb0564c8ec9b446127b7244ef34a5687c98bfe37fa0adc3d21"')&&!p.workflow.includes("17844436344"),true);
 ok("Single34 push branch",p.workflow.includes("'on':\n  push:\n    branches:\n      - research/ffba-completion34-20261224\n")&&!p.workflow.includes("workflow_dispatch"),true);
 ok("Blocking validation precedes download",p.workflow.indexOf("Validate the exact source and controller interfaces before intake")<p.workflow.indexOf("Download the original partially successful completion33 artifact")&&!p.workflow.includes("continue-on-error"),true);
 ok("Resource limits preserved",p.workflow.includes("    timeout-minutes: 360\n")&&p.workflow.includes("        timeout-minutes: 330\n")&&p.workflow.includes("ulimit -v 8388608")&&p.workflow.includes("ulimit -t 1200")&&p.validator.includes('"address_space_bytes":8589934592,"cpu_seconds":1200,"lean_threads":1,"wall_seconds":1200'),true);
 ok("Always preservation",p.workflow.split("        if: always()\n").length===3&&p.workflow.includes("BEGIN_FULL_RECEIPT ")&&p.workflow.includes("END_FULL_RECEIPT ")&&p.workflow.includes("FAILED_AND_BLOCKED_NOT_ACCEPTED")&&p.workflow.includes("static_review_validation.log"),true);
 ok("Current marker and manifest hash",p.workflow.includes("EXACT486_AND_COMPLETION34_ACTUAL_CHECKOUT_INPUTS_PASS")&&p.workflow.includes(H(p.control)),true);
 ok("No draft binding placeholders",![p.runner,p.validator,p.workflow,p.control].some(t=>/PENDING_(?:ACTUAL|ROOT_ADOPTED|ROOT_REVIEWED|EXACT_REVIEWED|FINAL|SOURCE34)/.test(t)),true);
 return{schema:"p196-completion34-author-controller-validation/v1",status:"PASS_CLOUD_TEXT_DATA_SOURCE_CONTROL_AND_INTERFACE",execution_context:"CLOUD_V8_TEXT_ONLY_NATIVE_ENVIRONMENT_OFFLINE",checks:C,check_count:C.length,python_ast_executed:false,general_yaml_parser_executed:false,adapter_runtime_executed:false,compiler_calls:0,checker_calls:0,prepare_calls:0,read_intake_calls:0,artifact_downloads:0,proof_calls:0,numeric_queries:0,ref_updates:0,p196_decided:false};
}
