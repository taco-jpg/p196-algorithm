const {H}=require("./hash_runtime.js");
function stable(x){return Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;}
function canonical(value){return JSON.stringify(stable(value)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractNative119(source,audit,namespace){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const pubs=ds.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},order={},counts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced explicit binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing result separator");return names;
 }
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],n=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete source/audit");
  const es=examples[i].index+examples[i][0].length,ee=audit.indexOf(":=",es);
  rawPublic[n]=source.slice(start,end);rawExpanded[n]=audit.slice(es,ee);fullPublic[n]=rawPublic[n].trim();fullExpanded[n]=rawExpanded[n].trim();
  order[n]=binders(rawPublic[n]);counts[n]=order[n].length;
  const next=i+1<examples.length?examples[i+1].index:audit.length;
  const body=audit.slice(ee,next).split(/^(?:#print|end\s)/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}

function receiverBlocks(s){const d=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return Object.fromEntries(d.map((m,i)=>[m[1],s.slice(m.index,d[i+1]?.index??s.length)]));}
function methods(s){const b=receiverBlocks(s).NativeGate,d=[...b.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return Object.fromEntries(d.map((m,i)=>[m[1],b.slice(m.index,d[i+1]?.index??b.length)]));}
function diffJson(b,a,p=[]){if(JSON.stringify(b)===JSON.stringify(a))return[];const obj=x=>x&&typeof x==="object"&&!Array.isArray(x);if(obj(b)&&obj(a)){let out=[];for(const k of new Set([...Object.keys(b),...Object.keys(a)])){const be=Object.hasOwn(b,k),ae=Object.hasOwn(a,k);if(!be||!ae)out.push({path:p.concat(k),before_exists:be,after_exists:ae,...(be?{before:b[k]}:{}),...(ae?{after:a[k]}:{})});else out.push(...diffJson(b[k],a[k],p.concat(k)));}return out;}return[{path:p,before_exists:true,after_exists:true,before:b,after:a}];}
function applyFrames(input,frames,inverse=false){let x=JSON.parse(JSON.stringify(input));for(const f of inverse?[...frames].reverse():frames){const from=inverse?"after":"before",to=inverse?"before":"after";if(!f.path.length){if(JSON.stringify(x)!==JSON.stringify(f[from]))throw Error("Root frame");x=JSON.parse(JSON.stringify(f[to]));continue;}let at=x;for(const k of f.path.slice(0,-1))at=at[k];const k=f.path.at(-1);if(Object.hasOwn(at,k)!==f[from+"_exists"]||(f[from+"_exists"]&&JSON.stringify(at[k])!==JSON.stringify(f[from])))throw Error("Frame precondition");if(f[to+"_exists"])at[k]=JSON.parse(JSON.stringify(f[to]));else delete at[k];}return x;}
function objectOrders(b,a,p=[]){const obj=x=>x&&typeof x==="object"&&!Array.isArray(x);if(!obj(b)||!obj(a))return[];const out=[];if(JSON.stringify(Object.keys(b))!==JSON.stringify(Object.keys(a)))out.push({path:p,before:Object.keys(b),after:Object.keys(a)});for(const k of Object.keys(b))if(Object.hasOwn(a,k))out.push(...objectOrders(b[k],a[k],p.concat(k)));return out;}
function restoreOrders(input,orders,inverse=false){const key=inverse?"before":"after",by=new Map(orders.map(o=>[JSON.stringify(o.path),o[key]]));function walk(x,p=[]){if(Array.isArray(x))return x.map((v,i)=>walk(v,p.concat(i)));if(!x||typeof x!=="object")return x;const order=by.get(JSON.stringify(p))||Object.keys(x);if(order.length!==Object.keys(x).length||order.some(k=>!Object.hasOwn(x,k)))throw Error("Order keys");return Object.fromEntries(order.map(k=>[k,walk(x[k],p.concat(k))]));}return walk(input);}

function jsonBytes(value){return JSON.stringify(stable(value),null,2).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";}

function checkTask16Receiver(input){
 const files=input.files, checks=[], test=(id,passed)=>checks.push({id,passed:!!passed});
 const eq=(a,b)=>canonical(a)===canonical(b), get=k=>{if(typeof files[k]!=="string")throw Error("Missing complete input "+k);return files[k];};
 const cur=n=>get("current/"+n), parsed=n=>JSON.parse(cur(n)), pair=x=>({bytes:x.bytes,sha256:x.sha256});
 const plan=parsed("RECEIVE_PLAN.json"), contract=parsed("REVIEW_CONTRACT.json"), authority=parsed("INPUT_AUTHORITY.json"), delta=parsed("CONTROL_DELTA.json"), fb=parsed("FUNCTION_BINDINGS.json"), sb=parsed("STAGE_RECORD_BINDINGS.json");
 const c=parsed("cases/run-52229843513/CASE.json"), scope=parsed("cases/run-52229843513/ORIGINAL_SCOPE.json"), p=c.providers[0];
 const result=JSON.parse(get("authority/result")), recovery=JSON.parse(get("authority/recovery")), originalStatic=JSON.parse(get("authority/parser_input_static")), union=JSON.parse(get("authority/union"));
 const receiver=cur("receive_originals.py"), validator=cur("validate_originals.py"), workflow=cur("workflow_candidate.yml.txt"), producer=get("authority/native_program");
 const module="P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound", sourceName="cases/run-52229843513/sources/OneSixHighThirdIncomingBound.lean.txt",auditName="cases/run-52229843513/audits/OneSixHighThirdIncomingBound.lean.txt";
 test("Current schema and unarmed plan",plan.schema==="p196-one-bundle-task16-binary-receiver-plan-v1"&&plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING");
 test("Five activation values remain null",["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
 test("Exact Root-owned inactive preparation parent",plan.prepared_input_parent===plan.last_known_inactive_parent&&plan.prepared_input_parent==="5c7810f318212de6b41be858fc4132f6d1aca79e");
 test("Source author distinct from two future controls",plan.source_author==="V1 /root/v1_minimal_review"&&contract.author===plan.source_author&&contract.two_distinct_non_author_reviewers_required);
 test("Current report schema and directory",contract.report_schema==="p196-one-bundle-task16-binary-receiver-control-review-v1"&&contract.report_directory===delta.current_prefix+"/control-reviews/");
 test("Current core contract pins",eq(contract.receiver_pin,H(receiver))&&eq(contract.validator_pin,H(validator))&&eq(contract.workflow_pin,H(workflow))&&eq(contract.prepared_plan_pin,H(cur("RECEIVE_PLAN.json"))));
 test("Exact literal baseline authority",delta.baseline_commit==="83bcc030a61f0104e9604da3b3dce11f9b2cfecf"&&delta.baseline_source_commit==="077b22d049d8d885f8512120b1b9f18cda7fa7f9"&&authority.baseline_receiver.final===delta.baseline_commit);
 for(const [key,name] of [["receiver","receive_originals.py"],["workflow","workflow_candidate.yml.txt"]]){
  const d=delta[key], before=get("baseline/"+name),after=cur(name);
  test(key+" complete baseline pin",eq(H(before),d.baseline));test(key+" complete current pin",eq(H(after),d.current));
  let f=before,b=after;
  for(let i=0;i<d.replacements.length;i++){const r=d.replacements[i],n=f.split(r.before).length-1;test(key+" forward frame "+i,n===r.count&&n>0);if(n!==r.count)throw Error("Forward frame "+i);f=f.split(r.before).join(r.after);}
  for(let i=d.replacements.length-1;i>=0;i--){const r=d.replacements[i],n=b.split(r.after).length-1;test(key+" reverse frame "+i,n===r.count&&n>0);if(n!==r.count)throw Error("Reverse frame "+i);b=b.split(r.after).join(r.before);}
  test(key+" complete forward equality",f===after);test(key+" complete inverse equality",b===before);
 }
 test("Only sixteen receiver and two workflow frames",delta.receiver.replacements.length===16&&delta.workflow.replacements.length===2);
 const oldBlocks=receiverBlocks(get("baseline/receive_originals.py")),newBlocks=receiverBlocks(receiver);
 test("Complete twenty-six receiver blocks",Object.keys(oldBlocks).length===26&&eq(Object.keys(oldBlocks),Object.keys(newBlocks))&&fb.receiver_blocks.length===26);
 for(const b of fb.receiver_blocks)test("Whole receiver block "+b.name,eq(H(oldBlocks[b.name]),b.before)&&eq(H(newBlocks[b.name]),b.after)&&(oldBlocks[b.name]===newBlocks[b.name])===b.whole_literal);
 test("Twenty-two unchanged complete blocks",fb.unchanged_receiver_blocks.length===22&&eq(fb.unchanged_receiver_blocks,fb.receiver_blocks.filter(x=>x.whole_literal).map(x=>x.name)));
 test("Entire14690-byte validator literal",validator===get("baseline/validate_originals.py")&&H(validator).bytes===14690&&eq(H(validator),fb.validator_pin));
 test("Entire current original5290-byte stage literal",methods(producer).stage===cur("NativeGate.stage.py.txt")&&cur("NativeGate.stage.py.txt")===get("baseline/NativeGate.stage.py.txt")&&H(cur("NativeGate.stage.py.txt")).bytes===5290&&eq(H(cur("NativeGate.stage.py.txt")),fb.stage_pin));
 test("Both original three-per-module receipt expressions literal",(receiver.match(/3 \* len\(verified\)/g)||[]).length===2);
 test("Batch three receipts precisely",newBlocks.publish_batch.includes('"original_stage_receipts": 3,')&&delta.receipt_count_invariant.batch_literal===3&&delta.receipt_count_invariant.per_module===3&&sb.accepted_receipts.length===3);
 test("Only original52229843513 artifact18023991399 whitelisted",receiver.includes("ORIGINAL_IDS = ((52229843513, 18023991399),)")&&newBlocks.api===oldBlocks.api);
 test("Current exact one-provider ten-member count",newBlocks.review_gate.includes('sum(len(row["providers"]) for row in cases) == 1')&&newBlocks.review_gate.includes('config["selected_member_count"] == 10 and config["full_endpoint_count"] == 2'));
 test("Current exact one-provider two-endpoint batch",newBlocks.publish_batch.includes('"group_count": 1, "selected_module_count": 1, "selected_member_count": 10')&&newBlocks.review_gate.includes('require(len(set(modules)) == 1'));
 test("Distinct controls exclude this source author",newBlocks.review_gate.includes('report["reviewer"] != "V1 /root/v1_minimal_review"')&&newBlocks.review_gate.includes("require(len(reviewers) == 2"));
 test("Only exact six activation fields may change",newBlocks.review_gate.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 test("Control pins bind both programs and current workflow/plan",["report[\"receiver_sha256\"]","report[\"validator_sha256\"]","report[\"workflow_sha256\"]","report[\"prepared_plan_sha256\"]"].every(x=>newBlocks.review_gate.includes(x)));
 test("Original receive, extraction and persisted failure custody literal",newBlocks.receive===oldBlocks.receive&&newBlocks.copy_bounded===oldBlocks.copy_bounded&&newBlocks.record_state===oldBlocks.record_state);
 test("Immutable publication programs literal",newBlocks.publish_blob===oldBlocks.publish_blob&&newBlocks.publish_files===oldBlocks.publish_files&&newBlocks.tree_lookup===oldBlocks.tree_lookup);
 test("Only git subprocesses in receiver",!receiver.includes("subprocess.Popen")&&!receiver.includes("subprocess.run")&&(receiver.match(/subprocess\.check_output/g)||[]).length===2&&newBlocks.git_show===oldBlocks.git_show&&newBlocks.actual_head===oldBlocks.actual_head);
 test("No native import, checker, archive or log execution during preparation",input.execution_boundary?.receiver_executed===false&&input.execution_boundary?.original_requests===0&&input.execution_boundary?.native_processes===0);
 test("Literal group descriptor contract",newBlocks.publish_group.includes('"schema": "p196-verified-original-modules-receiving-v2"')&&newBlocks.publish_group.includes('"original_partition": case["original_partition"]'));
 test("Source-only workflow candidate path",plan.workflow_path===".github/workflows/research-serotine95-receive-task16-binary.yml"&&workflow.includes("serotine95-receive-task16-binary-original"));
 test("Push-only one-attempt workflow boundary",workflow.includes("  push:")&&!workflow.includes("workflow_dispatch")&&receiver.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 test("No concurrent native or prior receiver",eq(contract.forbidden_active_workflows,plan.forbidden_active_workflows)&&plan.forbidden_active_workflows.length===17&&plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-native122-two.yml")&&plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml"));
 test("Workflow resource limits unchanged",["ulimit -v 1048576","ulimit -s 65536","ulimit -t 180","timeout --signal=TERM --kill-after=10s 600","timeout-minutes: 12","cancel-in-progress: false"].every(x=>workflow.includes(x)));
 test("Workflow compiles Python syntax only",workflow.includes("python3 -m py_compile")&&!/lake build|lean4checker|(^|\s)lean\s/.test(workflow));
 test("Exactly one original request and no retry",plan.original_download_limit===1&&plan.per_original_download_limit===1&&plan.automatic_retry===false&&plan.native_processes===0&&plan.accepted_proof_replays===0&&plan.forbidden_ref_mutation===true);
 test("Plan complete selected counts",plan.group_count===1&&plan.selected_module_count===1&&plan.selected_member_count===10&&plan.full_endpoint_count===2&&eq(plan.module_order,[module]));
 test("Plan single case exact full pin",plan.cases.length===1&&plan.cases[0].case_id===c.case_id&&plan.cases[0].path==="cases/run-52229843513/CASE.json"&&eq(plan.cases[0].pin,H(cur(plan.cases[0].path))));
 for(const [name,pin]of Object.entries(plan.input_pins))test("Complete plan input pin "+name,eq(H(cur(name)),pin));
 test("Frozen entire original scope retained",cur("cases/run-52229843513/ORIGINAL_SCOPE.json")===get("authority/frozen_scope")&&eq(scope,c.original_scope)&&eq(H(get("authority/frozen_scope")),c.original_scope_pin)&&eq(scope,originalStatic.scope));
 test("Scope remains original three modules seven endpoints",scope.new_module_count===3&&scope.new_endpoint_count===7&&scope.targets.length===3&&scope.old_module_count===122);
 test("Only accepted Task16 selected",c.providers.length===1&&p.module===module&&p.original_target_index===1&&scope.targets[0].module===module);
 test("Original partial partition literal",eq(c.original_partition,result.partition)&&eq(c.original_partition.accepted,[module])&&c.original_partition.failed.length===1&&c.original_partition.failed[0].endsWith(".OneSixFourteenEightIncoming")&&c.original_partition.unattempted.length===1&&c.original_partition.unattempted[0].endsWith(".OneSixFourteenEightReturnObstruction")&&c.original_partition.incomplete_unaccepted.length===0);
 test("No failed or unattempted acceptance",result.full_cohort_native_acceptance===false&&result.partial_acceptance_verified===true&&result.accepted_module_count===1&&result.accepted_endpoint_count===2&&result.checks_passed===166&&result.checks_failed===0);
 test("No original full-cohort promotion",c.full_cohort_acceptance_present===false&&c.original_conclusion===result.original_job_conclusion&&c.original_conclusion==="failure");
 test("Original accepted record exact",eq(p.accepted_record,result.accepted[0])&&eq(c.original_accepted_records,result.accepted)&&eq(recovery.accepted,result.accepted));
 const accepted=p.accepted_record, id=result.identity;
 test("Actual original identity unchanged",eq(id,originalStatic.identity)&&id.run_id===52229843513&&id.job_id===161514930156&&id.run_attempt===1&&id.head==="38a676a75b266fde3f19d72efe302870facc50cc");
 test("Case original identity",c.original.run_id===id.run_id&&c.original.job_id===id.job_id&&c.original.run_attempt===id.run_attempt&&c.original.head===id.head);
 test("Actual accepted source packet binding",accepted.source_commit===id.head&&accepted.original_source_packet_commit===scope.source_commit&&scope.source_commit==="65194f8a1a949a994deab4d84d8315c98649cb70"&&c.original_source_packet_commit===scope.source_commit);
 test("Official result statuses",accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.module===module&&accepted.explicit_imported_types===2);
 test("Exact accepted object930080",eq(p.object,{bytes:930080,sha256:"ca323f857060ca2c6bdf558eb12b9854e36acc3cdeb5194aba9ad5a10a751e34"})&&eq(p.object,accepted.object));
 test("Source origin31142 and original auditc5de",p.source_authority.commit==="31142d47cb053264f0baf435107dcfe16ec932f3"&&p.audit_authority.commit==="c5de7bedfc04f42525c383222aef38fa60c7c1ad");
 test("Entire accepted source unchanged",cur(sourceName)===get("authority/source")&&cur(sourceName)===get("authority/frozen_source")&&eq(H(cur(sourceName)),p.source)&&p.source.bytes===9292&&p.source.sha256===accepted.source_sha256&&p.source.bytes===accepted.source_bytes);
 test("Entire accepted audit unchanged",cur(auditName)===get("authority/audit")&&cur(auditName)===get("authority/frozen_audit")&&eq(H(cur(auditName)),p.audit)&&p.audit.bytes===1204);
 const extracted=extractNative119(cur(sourceName),cur(auditName),module),ft=originalStatic.fullTypes.modules.find(x=>x.module===module);
 test("Original full type record exact",eq(p.full_type,ft)&&eq(p.endpoints,ft.endpoints)&&eq(accepted.endpoints,ft.endpoints));
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])test("Complete current type map "+key,eq(extracted[key],ft[key]));
 test("Two exact6/7 imported callers",extracted.example_count===2&&eq(Object.values(extracted.explicit_argument_counts),[6,7]));
 for(const endpoint of ft.endpoints)test("Exact imported call "+endpoint,extracted.calls[endpoint].endpoint===endpoint&&eq(extracted.calls[endpoint].args,ft.argument_order[endpoint]));
 test("Source and audit axiom commands retained",scope.targets[0].source_axiom_resolved_endpoints.every(x=>cur(sourceName).includes(x.split(".").at(-1)))&&scope.targets[0].audit_axiom_commands.every(x=>cur(auditName).includes(x)));
 test("Allowed original axiom set",eq(Object.keys(accepted.observed_axioms).sort(),ft.endpoints.slice().sort())&&Object.values(accepted.observed_axioms).every(a=>a.length===3&&eq(a.slice().sort(),["Classical.choice","Quot.sound","propext"])));
 test("No canonical authority invented",accepted.trace===null&&accepted.canonical_replay_key===null&&accepted.canonical_verifier_invoked===false&&accepted.ledger_written===false&&p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT");
 test("No original accepted rebuild or replay",accepted.old_module_builds===0&&accepted.old_module_replays===0&&accepted.old_mathematical_credit===0);
 test("Complete122 historical object membership",Object.keys(c.expected_old_objects).length===122&&eq(c.expected_old_objects,originalStatic.expectedOldObjects)&&union.provider_count===122);
 const expectedBy=Object.fromEntries(union.providers.map(x=>[x.module,pair(x.object)]));
 test("Exact complete122 union object map",eq(expectedBy,c.expected_old_objects));
 for(const [m,pin]of Object.entries(c.expected_old_objects))test("Historical original object "+m,eq(expectedBy[m],pin));
 test("Whole original context and official checker hashes",c.dependency_context_sha256===accepted.dependency_context_sha256&&c.dependency_context_sha256==="d7c5197359656b0651b9d6b8e2f23b66aebef4b38d8140edc7bdc8d2ed462958"&&c.runtime.checker_sha256===accepted.checker.sha256&&c.runtime.checker_sha256===originalStatic.expectedCheckerSha256);
 test("Exact two accepted direct imports",eq(p.imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"])&&eq(p.imports,scope.targets[0].imports)&&eq(p.imports,cur(sourceName).match(/^import .+$/gm).map(x=>x.slice(7))));
 for(const m of p.imports){const u=union.providers.find(x=>x.module===m);test("Direct accepted source/object "+m,eq(p.direct_dependency_pins[m],{source:pair(u.source),object:pair(u.object)}));}
 const srcMap=Object.fromEntries(scope.targets.map(x=>[x.module,x.source_sha256])),before=Object.fromEntries(scope.targets.map(x=>[x.module,null])),after={...before,[module]:p.object};
 test("Saved stages exactly original accepted3",p.saved_stage_records.length===3&&sb.accepted_receipts.length===3&&sb.bindings.length===3&&eq(sb.accepted_receipts,accepted.stage_receipts)&&eq(sb.bindings,result.stage_record_bindings.filter(x=>x.name.startsWith("01-"))));
 for(const [i,kind]of ["compile","replay","audit"].entries()){
  const name="01-"+kind,stage=p.saved_stage_records[i],saved=result.stages.find(x=>x.name===name),r=accepted.stage_receipts[i],pin=H(jsonBytes(stage)),sp=sb.serialized_record_pins[i],{name:omitted,...exact}=saved;
  test(name+" omit only marker name",eq(stage,exact)&&omitted===name&&!("name"in stage));
  test(name+" complete original serialized hash",pin.sha256===r.sha256&&sp.name===name&&eq(pin,{bytes:sp.bytes,sha256:sp.sha256,git_blob:sp.git_blob}));
  test(name+" exact PASS identity",stage.kind===kind&&stage.module===module&&stage.status==="PASS"&&r.name===name&&r.status==="PASS"&&stage.returncode===0);
  test(name+" failure flags absent",stage.failure===null&&stage.warning_seen===false&&stage.timed_out===false&&stage.interrupted===false);
  test(name+" complete original source maps",eq(stage.source_hashes_before,srcMap)&&eq(stage.source_hashes_after,srcMap));
  test(name+" exact same-object history",eq(stage.object_hashes_before,kind==="compile"?before:after)&&eq(stage.object_hashes_after,after));
  test(name+" official context and dependency objects",stage.dependency_context_sha256===c.dependency_context_sha256&&eq(stage.direct_dependency_bindings,Object.fromEntries(p.imports.map(m=>[m,p.direct_dependency_pins[m].object]))));
  const lean=c.runtime.context_path.replace(/\/context$/,"")+"/runtime-extraction/runtime/toolchain/bin/lean",obj=module.replaceAll(".","/");
  const expectedCommand=kind==="compile"?[lean,...c.runtime.flags,"-o",obj+".olean",obj+".lean"]:kind==="replay"?[accepted.checker.path,"-v",module]:[lean,...c.runtime.flags,"ImportedAudit1.lean"];
  test(name+" exact original command",eq(stage.command,expectedCommand)&&stage.cwd===c.runtime.context_path);
  test(name+" original single-thread environment",stage.environment.LEAN_PATH===c.runtime.context_path&&stage.environment.LC_ALL==="C"&&["LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"].every(k=>stage.environment[k]==="1"));
  test(name+" original resource limits",stage.address_space_limit_bytes===c.runtime.address_space_limit_bytes&&stage.cpu_affinity.length===1&&Number.isInteger(stage.cpu_affinity[0])&&stage.cpu_affinity[0]>=0&&["elapsed_seconds","aggregate_wall_seconds"].every(k=>Number.isFinite(stage[k])&&stage[k]>=0&&stage[k]<=c.runtime.max_native_wall_seconds));
 }
 const artifact=recovery.artifacts.artifacts.find(x=>x.id===18023991399);
 test("Exact Root-held artifact metadata",eq(authority.artifact_metadata,artifact)&&artifact.workflow_run.head_sha===id.head&&artifact.workflow_run.id===id.run_id&&artifact.expired===false);
 test("Exact8740182 outer ZIP pin",c.original.artifact_id===18023991399&&c.original.zip_bytes===8740182&&c.original.zip_sha256==="b39580c49a5060e9922faa4d1220c55f0895511b0fcab5166ae9005eb1a70dc6"&&artifact.size_in_bytes===c.original.zip_bytes&&artifact.digest==="sha256:"+c.original.zip_sha256);
 test("Exact8756790 inner bundle pin",c.original.tar_bytes===8756790&&c.original.tar_sha256==="90ecb0a9782c5b267524429ede95b83aaf34221671f1055c2b2774b3116b54cc"&&c.original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz"&&recovery.bundle_markers[0].includes(c.original.tar_sha256));
 test("Original terminal/parser permanently closed",c.original_terminal_latch===c.saved_parser_latch&&c.saved_parser_latch==="CLOSED_SPENT1"&&recovery.log_requests===1&&recovery.parser_executions===1&&recovery.log_channel_closed===true&&recovery.parser_channel_closed===true);
 test("Only Root original latch unrequested",c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1&&recovery.archive_requests===0);
 test("Exact three shared metadata roles",eq(c.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
 const mp=module.replaceAll(".","/"),paths={source:"actual-target-files/"+mp+".lean",object:"actual-target-files/"+mp+".olean",audit:"original-target-inputs/"+module+"/audit.lean.txt",accepted_record:"accepted-modules/"+module+".json",compile_receipt:"stages/01-compile.json",replay_receipt:"stages/01-replay.json",audit_receipt:"stages/01-audit.json"};
 test("Exact seven Task16 roles and ten total members",eq(p.member_paths,paths)&&Object.keys(p.member_paths).length===7&&c.selected_member_count===10&&new Set([...Object.values(paths),...Object.values(c.shared_member_paths)]).size===10);
 test("No failed Task32 or unattempted Task33 path selected",Object.values(paths).every(x=>!x.includes("OneSixFourteenEight")));
 const nonshared=p.source.bytes+p.audit.bytes+p.object.bytes+H(jsonBytes(accepted)).bytes+p.saved_stage_records.reduce((n,s)=>n+H(jsonBytes(s)).bytes,0);
 test("Measured complete selected nonshared bound",nonshared===953197&&authority.caps.known_selected_nonshared_bytes===nonshared);
 test("Exact selected cap and object maximum",c.limits.max_selected_total_bytes===nonshared+3*1048576&&c.limits.max_selected_total_bytes===4098925&&c.limits.max_object_bytes===930080);
 test("Exact archive byte caps",c.limits.max_zip_bytes===8740182&&c.limits.max_zip_uncompressed_bytes===8756790&&c.limits.max_tar_gzip_bytes===8756790);
 test("Generic extraction limits unchanged",c.limits.max_zip_members===32&&c.limits.max_tar_members===4096&&c.limits.max_total_uncompressed_bytes===134217728&&c.limits.max_metadata_bytes===1048576);
 test("Exact receiving-only output prefix",c.output_prefix===plan.output_prefix+"/"+c.case_id&&plan.output_prefix==="research/checkpoints/serotine95-received-task16-binary-original");
 test("No parser, original or native execution by this author",authority.original_parser_invocations===0&&authority.original_endpoint_requests_by_author===0&&authority.original_archive_requests===0&&authority.source_author_original_log_reads===0&&authority.native_processes===0&&authority.accepted_proof_replays===0&&authority.ref_mutations===0);
 const failures=checks.filter(x=>!x.passed);
 return {schema:"p196-task16-binary-receiver-author-source-checks-v1",status:failures.length?"FAIL":"AUTHOR_SOURCE_COMPLETE_CURRENT_CONTROLS_PENDING",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,original_parser_reexecuted:false,receiver_executed:false,validator_executed_on_originals:false,native_processes:0,original_endpoint_requests:0,accepted_proof_replays:0,ref_mutations:0,source_author:"V1 /root/v1_minimal_review",original196_status:"UNDECIDED"};
}
module.exports={checkTask16Receiver};
