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
function checkReceiver122(input){
 const files=input.files,meta=input.metadata,checks=[];
 const test=(id,p)=>checks.push({id,passed:!!p}),eq=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b));
 const get=k=>{if(typeof files[k]!=="string")throw Error("Missing complete input "+k);return files[k];};
 const current=n=>get("current/"+n),parsed=n=>JSON.parse(current(n)),pair=o=>({bytes:o.bytes,sha256:o.sha256});
 const authority=parsed("INPUT_AUTHORITY.json"),plan=parsed("RECEIVE_PLAN.json"),contract=parsed("REVIEW_CONTRACT.json"),delta=parsed("CONTROL_DELTA.json"),ledger=parsed("FUNCTION_BINDINGS.json"),manifest=parsed("CURRENT_FILE_MANIFEST.json"),stages=parsed("STAGE_RECORD_BINDINGS.json");
 const casePath="cases/run-52218702024/CASE.json",c=parsed(casePath),scope=parsed("cases/run-52218702024/ORIGINAL_SCOPE.json");
 const saved=JSON.parse(get("authority/original_result")),capture=JSON.parse(get("authority/original_capture")),recovery=JSON.parse(get("authority/original_recovery")),union=JSON.parse(get("authority/existing_provider_union")),oldCase=JSON.parse(get("baseline/CASE.json"));
 const receiver=current("receive_originals.py"),validator=current("validate_originals.py"),workflow=current("workflow_candidate.yml.txt"),producer=get("authority/source_packet");
 const modules=["P196.Actual196NongrowthAdjacency.SixteenNineSmallOldestForwardFourthProfile","P196.Actual196NongrowthAdjacency.TwoFourteenFourteenWidthFourteen"];
 test("Actual immutable source and approved sole parent",meta.source_core==="077b22d049d8d885f8512120b1b9f18cda7fa7f9"&&meta.source_tree==="03aa74682c1744f5061413077794803e5c1b0924"&&meta.source_commit_metadata.sha===meta.source_core&&meta.source_commit_metadata.tree.sha===meta.source_tree&&eq(meta.source_commit_metadata.parents.map(p=>p.sha),["5ee345fc1a0d4c7da62d6327765d7ea8ed649a10"]));
 test("Actual exact nineteen source-only additions",meta.actual_source_changes.length===19&&meta.actual_source_changes.every(x=>x.status==="added"&&x.path.startsWith(meta.source_prefix+"/")));
 test("Complete nineteen actual source leaves",Object.keys(meta.actual_source_leaves).length===19&&Object.keys(files).filter(k=>k.startsWith("current/")).length===19);
 for(const[name,leaf]of Object.entries(meta.actual_source_leaves)){const p=H(current(name));test("Actual Git source leaf "+name,leaf.path===meta.source_prefix+"/"+name&&leaf.sha===p.git_blob&&leaf.bytes===p.bytes&&leaf.type==="blob"&&leaf.mode==="100644"&&meta.actual_source_changes.some(x=>x.path===leaf.path&&x.sha===leaf.sha));}
 test("Manifest records exactly eighteen nonself bodies",manifest.manifest_self_excluded===true&&Object.keys(manifest.files).length===18);
 for(const[name,pin]of Object.entries(manifest.files))test("Complete source manifest "+name,eq(H(current(name)),pin));
 test("Corrected receiver9361 baseline",delta.baseline_commit==="9361e670427edc5d0db11a834d62db2846a3c406"&&authority.baseline_receiver.source_commit===delta.baseline_commit&&delta.baseline_prefix==="research/checkpoints/serotine95-receive-native119-three-original"&&delta.current_prefix===meta.source_prefix);
 for(const[key,name]of [["receiver","receive_originals.py"],["workflow","workflow_candidate.yml.txt"]]){
  const d=delta[key],old=get("baseline/"+name),now=current(name);test(key+" complete baseline pin",eq(H(old),d.baseline));test(key+" complete current pin",eq(H(now),d.current));
  let forward=old,inverse=now;
  for(let i=0;i<d.replacements.length;i++){const f=d.replacements[i],n=forward.split(f.before).length-1;test(key+" exact forward frame "+i,n===f.count);if(n!==f.count)throw Error("Forward frame occurrence "+key+"/"+i);forward=forward.split(f.before).join(f.after);}
  for(let i=d.replacements.length-1;i>=0;i--){const f=d.replacements[i],n=inverse.split(f.after).length-1;test(key+" exact inverse frame "+i,n===f.count);if(n!==f.count)throw Error("Inverse frame occurrence "+key+"/"+i);inverse=inverse.split(f.after).join(f.before);}
  test(key+" whole forward equality",forward===now);test(key+" whole inverse equality",inverse===old);
 }
 test("Exactly16 receiver plus2 workflow frames",delta.receiver.replacements.length===16&&delta.workflow.replacements.length===2);
 const oldBlocks=receiverBlocks(get("baseline/receive_originals.py")),newBlocks=receiverBlocks(receiver);
 test("All26 receiver blocks accounted",Object.keys(oldBlocks).length===26&&eq(Object.keys(oldBlocks),Object.keys(newBlocks))&&ledger.receiver_blocks.length===26);
 for(const b of ledger.receiver_blocks)test("Complete receiver block "+b.name,eq(H(oldBlocks[b.name]),b.before)&&eq(H(newBlocks[b.name]),b.after)&&(oldBlocks[b.name]===newBlocks[b.name])===b.whole_literal);
 test("Exactly22 whole literal blocks",ledger.receiver_blocks.filter(b=>b.whole_literal).length===22&&eq(ledger.unchanged_receiver_blocks,ledger.receiver_blocks.filter(b=>b.whole_literal).map(b=>b.name)));
 test("Literal14690 validator",validator===get("baseline/validate_originals.py")&&H(validator).bytes===14690&&eq(H(validator),ledger.validator_pin));
 test("Literal5290 original native stage",methods(producer).stage===current("NativeGate.stage.py.txt")&&H(current("NativeGate.stage.py.txt")).bytes===5290&&eq(H(current("NativeGate.stage.py.txt")),ledger.stage_pin));
 test("Both three-per-module expressions preserved",(receiver.match(/3 \* len\(verified\)/g)||[]).length===2&&!receiver.includes("9 * len(verified)")&&!receiver.includes("6 * len(verified)"));
 test("Only batch receipt total is six",newBlocks.publish_batch.includes('"original_stage_receipts": 6,')&&delta.receipt_count_invariant.per_module===3&&delta.receipt_count_invariant.per_module_expression_count===2&&delta.receipt_count_invariant.batch_literal===6&&delta.receipt_count_invariant.independently_saved_pass_receipts===6);
 test("Exact current original read whitelist",receiver.includes("ORIGINAL_IDS = ((52218702024, 18019411690),)")&&newBlocks.api===oldBlocks.api);
 test("Two distinct current nonauthor controls",newBlocks.review_gate.includes('report["reviewer"] != "Native117 /root/native117_retry"')&&newBlocks.review_gate.includes('require(len(reviewers) == 2')&&contract.two_distinct_non_author_reviewers_required===true);
 test("Six activation fields unchanged protocol",newBlocks.review_gate.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 test("Prepared plan remains inactive",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
 test("Current plan and control schema",plan.schema==="p196-one-bundle-native122-two-receiver-plan-v1"&&contract.report_schema==="p196-one-bundle-native122-two-receiver-control-review-v1"&&receiver.includes(contract.report_schema));
 test("Fixed two modules three endpoints seventeen members one group",plan.group_count===1&&plan.selected_module_count===2&&plan.full_endpoint_count===3&&plan.selected_member_count===17&&plan.cases.length===1&&eq(plan.module_order,modules));
 test("Nine complete prepared input pins",Object.keys(plan.input_pins).length===9);
 for(const[name,pin]of Object.entries(plan.input_pins))test("Complete prepared input "+name,eq(H(current(name)),pin));
 test("Contract complete program and prepared-plan pins",eq(contract.receiver_pin,H(receiver))&&eq(contract.validator_pin,H(validator))&&eq(contract.workflow_pin,H(workflow))&&eq(contract.prepared_plan_pin,H(current("RECEIVE_PLAN.json"))));
 test("Case exact source pin",plan.cases[0].path===casePath&&plan.cases[0].case_id===c.case_id&&eq(plan.cases[0].pin,H(current(casePath))));
 test("Only immutable Git mutation APIs",eq(plan.allowed_api_mutations,["git/blobs","git/trees","git/commits"])&&plan.forbidden_ref_mutation===true);
 test("One persisted archive request without retry",plan.original_download_limit===1&&plan.per_original_download_limit===1&&plan.automatic_retry===false&&plan.native_processes===0&&plan.accepted_proof_replays===0);
 const latch=newBlocks.receive.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})'),persist=newBlocks.receive.indexOf("record_state()",latch),acquire=newBlocks.receive.indexOf('with api("actions/artifacts/');
 test("Persisted closed latch precedes archive acquisition",latch>=0&&persist>latch&&acquire>persist);
 test("Current native and former receiver workflows forbidden",plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml")&&plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-native119-three.yml")&&eq(plan.forbidden_active_workflows,contract.forbidden_active_workflows));
 test("No scoped workflow present in actual source",plan.forbidden_active_workflows.concat(plan.workflow_path).every(p=>!meta.source_workflow_metadata.some(x=>x.path===p)));
 test("Workflow remains bounded candidate text",workflow.includes("ulimit -v 1048576")&&workflow.includes("ulimit -t 180")&&workflow.includes("timeout --signal=TERM --kill-after=10s 600")&&workflow.includes("timeout-minutes: 12")&&workflow.includes("cancel-in-progress: false"));
 test("Original terminal and parser closed",c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1"&&authority.original_terminal_latch===c.original_terminal_latch&&authority.saved_parser_latch===c.saved_parser_latch);
 test("Root-owned archive remains unrequested",eq(c.archive_latch,authority.archive_latch)&&c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1);
 test("Documentary current archive authority",c.archive_latch.evidence.includes("8b1eb08fb0707dc6063cb8063fc76ff85f65dd90")&&c.archive_latch.evidence.includes("52218702024/job161479278375")&&c.archive_latch.evidence.includes("artifact18019411690")&&!c.archive_latch.evidence.includes("18014523882"));
 const identity={run_id:52218702024,job_id:161479278375,head:"94401a2397ec23a9ae9c95b230c1de0e8d072721",run_attempt:1};
 test("Saved exact original run job head attempt",eq(saved.identity,identity)&&eq(capture.identity,identity)&&Object.entries(identity).every(([k,v])=>c.original[k]===v));
 test("Saved formal full acceptance225 separately attributed",saved.checks_passed===225&&saved.checks_failed===0&&saved.transcript_valid===true&&saved.full_cohort_native_acceptance===true&&saved.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&saved.checks.length===225&&saved.checks.every(x=>x.pass===true));
 test("Saved complete two-module three-endpoint six-stage acceptance",saved.accepted_module_count===2&&saved.accepted_endpoint_count===3&&saved.native_stage_count===6&&saved.stages.length===6&&saved.accepted.length===2&&saved.failed_stages.length===0);
 test("Original entire partition preserved",eq(c.original_partition,saved.partition)&&eq(c.original_partition,{accepted:modules,failed:[],incomplete_unaccepted:[],unattempted:[]})&&c.full_cohort_acceptance_present===true);
 test("Recovery closed channels and counts",recovery.original_log_requests===1&&recovery.original_parser_invocations===1&&recovery.artifact_requests===0&&capture.original_log_requests===1&&capture.parser_executions===1&&capture.original_artifact_requests===0);
 test("Log pin is metadata only and agrees",eq(capture.terminal_pin,authority.original_log_pin)&&saved.terminal_log_bytes===authority.original_log_pin.bytes&&saved.terminal_log_sha256===authority.original_log_pin.sha256&&eq(recovery.original_log,authority.original_log_pin));
 const artifact=capture.artifact_metadata.artifacts.find(x=>x.id===18019411690);
 test("Complete saved archive metadata",eq(artifact,authority.artifact_metadata)&&artifact.name===c.original.artifact_name&&artifact.size_in_bytes===c.original.zip_bytes&&artifact.digest==="sha256:"+c.original.zip_sha256&&artifact.workflow_run.id===identity.run_id&&artifact.workflow_run.head_sha===identity.head);
 test("Exact outer archive pin",c.original.artifact_id===18019411690&&c.original.zip_bytes===10513883&&c.original.zip_sha256==="e51ecf5f9545fc412f5276cef5a5880eb4e8862bc002ddf4f267a3db406f9d2d");
 test("Exact Root-supplied inner transport pin",c.original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz"&&c.original.tar_bytes===10556108&&c.original.tar_sha256==="ef53b206c67781e3f0504fa27e435cc4a244d323275a42cb6450ebef004744e5"&&authority.bundle_transport_receipt.bytes===c.original.tar_bytes&&authority.bundle_transport_receipt.sha256===c.original.tar_sha256&&authority.bundle_transport_authority.preparation_read_original_log===false);
 test("Complete original frozen scope and whole bytes",current("cases/run-52218702024/ORIGINAL_SCOPE.json")===get("authority/original_scope")&&eq(c.original_scope,scope)&&eq(c.original_scope_pin,H(get("authority/original_scope"))));
 test("Original producer source authority",c.original_source_packet_commit==="2e41cd746530afd284d926065223b7e140f4f080"&&scope.source_commit===c.original_source_packet_commit&&authority.source_packet.commit===c.original_source_packet_commit&&recovery.source_core===c.original_source_packet_commit&&eq(H(producer),{bytes:authority.source_packet.bytes,sha256:authority.source_packet.sha256,git_blob:authority.source_packet.git_blob}));
 test("Original122 context and two-target scope",c.original_old_module_count===122&&scope.old_module_count===122&&scope.new_module_count===2&&scope.new_endpoint_count===3&&scope.new_native_stages===6&&scope.targets.length===2&&union.provider_count===122&&union.source_object_files===244&&union.providers.length===122);
 const by=Object.fromEntries(union.providers.map(p=>[p.module,p]));
 test("Unique original122 union and exact historical set",Object.keys(by).length===122&&eq(union.order,union.providers.map(p=>p.module))&&eq(Object.keys(c.expected_old_objects).sort(),Object.keys(by).sort())&&modules.every(m=>!by[m]));
 for(const row of union.providers)test("Historical original object "+row.module,eq(c.expected_old_objects[row.module],pair(row.object)));
 test("Original official runtime unchanged",eq(c.runtime,oldCase.runtime)&&c.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&c.runtime.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 test("Producer and literal validator bind official context",producer.includes('self.lean=self.bound["toolchain"]["lean"]["path"]')&&producer.includes('self.checker=self.bound["toolchain"]["checker"]["path"]')&&validator.includes('context["toolchain"]["checker"]["sha256"] == runtime["checker_sha256"]')&&validator.includes('context["toolchain"]["lean"]["sha256"] == runtime["lean_sha256"]'));
 test("Original strict flags and resource caps",eq(c.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&c.runtime.address_space_limit_bytes===8589934592&&c.runtime.max_native_wall_seconds===1200);
 test("Exact three shared original members",eq(c.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
 test("Complete literal original accepted records",eq(c.original_accepted_records,saved.accepted)&&eq(c.providers.map(p=>p.module),modules)&&c.providers.length===2);
 const selected=new Set(Object.values(c.shared_member_paths)),sourceMap=Object.fromEntries(c.providers.map(p=>[p.module,p.source.sha256])),stagePins=[];
 let knownBytes=0;
 for(let i=0;i<c.providers.length;i++){
  const p=c.providers[i],m=p.module,short=m.split(".").at(-1),target=scope.targets[i],source=get("authority/sources/"+i),audit=get("authority/audits/"+i),accepted=JSON.parse(get("authority/acceptances/"+i)),genuine=JSON.parse(get("authority/genuines/"+i));
  test(m+" same original target index and module",p.original_target_index===i+1&&target.module===m&&eq(p.endpoints,target.endpoints)&&eq(accepted.endpoints,p.endpoints));
  for(const[role,body,folder]of [["source",source,"sources"],["audit",audit,"audits"]]){
   const pin=H(body),origin=authority[role==="source"?"source_origins":"audit_origins"][i];
   test(m+" exact "+role+" bytes and authority",body===current("cases/"+c.case_id+"/"+folder+"/"+short+".lean.txt")&&eq(p[role],pin)&&eq(p[role+"_authority"],origin)&&origin.commit===target[role+"_origin_commit"]&&origin.path===target[role+"_origin_path"]&&pin.bytes===target[role+"_bytes"]&&pin.sha256===target[role+"_sha256"]&&pin.git_blob===target[role+"_git_blob"]);
  }
  test(m+" exact complete accepted record",eq(p.accepted_record,accepted)&&eq(accepted,saved.accepted[i])&&accepted.status==="STANDALONE_ACCEPTED_MODULE");
  test(m+" original acceptance and source/object identity",accepted.source_commit===identity.head&&accepted.original_source_packet_commit===c.original_source_packet_commit&&accepted.source_bytes===p.source.bytes&&accepted.source_sha256===p.source.sha256&&eq(accepted.object,p.object)&&accepted.dependency_context_sha256===c.dependency_context_sha256&&accepted.checker.sha256===c.runtime.checker_sha256);
  const api=extractNative119(source,audit,m);
  test(m+" full explicit endpoint and example count",api.example_count===p.endpoints.length&&eq(api.public_names,p.endpoints)&&p.full_type.module===m&&eq(p.full_type.endpoints,p.endpoints)&&accepted.explicit_imported_types===p.endpoints.length);
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])test(m+" complete "+key,eq(api[key],p.full_type[key])&&eq(api[key],genuine[key]));
  test(m+" exact target caller maps",eq(api.argument_order,target.argument_order)&&eq(api.explicit_argument_counts,target.explicit_argument_counts));
  test(m+" actual prior genuine source authority",genuine.source_origin_commit===target.source_origin_commit&&genuine.audit_origin_commit===target.audit_origin_commit&&genuine.status==="SOURCE_API_PASS_NATIVE_PENDING"&&genuine.checks_failed===0&&genuine.checks_passed>0);
  for(const ep of p.endpoints){
   test(ep+" complete raw and full imported type",api.raw_public_types[ep]===api.raw_expanded_types[ep]&&api.full_public_types[ep]===api.full_expanded_types[ep]);
   test(ep+" exact same imported caller",api.calls[ep].endpoint===ep&&eq(api.calls[ep].args,api.argument_order[ep])&&api.calls[ep].args.length===api.explicit_argument_counts[ep]);
   test(ep+" only accepted observed axioms",eq([...accepted.observed_axioms[ep]].sort(),["Classical.choice","Quot.sound","propext"].sort()));
  }
  test(m+" standalone authority has no promotion",p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&accepted.canonical_replay_key===null&&accepted.trace===null&&accepted.old_module_builds===0&&accepted.old_module_replays===0&&accepted.old_mathematical_credit===0&&accepted.canonical_verifier_invoked===false&&accepted.ledger_written===false);
  const imports=[...source.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  test(m+" exact direct import order",eq(imports,p.imports)&&eq(imports,target.imports)&&eq(Object.keys(p.direct_dependency_pins),imports));
  for(const dep of imports)test(m+" same original dependency pair "+dep,!!by[dep]&&eq(p.direct_dependency_pins[dep],{source:pair(by[dep].source),object:pair(by[dep].object)}));
  const stem=m.replace(/\./g,"/"),index=String(i+1).padStart(2,"0"),expectedPaths={source:"actual-target-files/"+stem+".lean",object:"actual-target-files/"+stem+".olean",audit:"original-target-inputs/"+m+"/audit.lean.txt",accepted_record:"accepted-modules/"+m+".json",compile_receipt:"stages/"+index+"-compile.json",replay_receipt:"stages/"+index+"-replay.json",audit_receipt:"stages/"+index+"-audit.json"};
  test(m+" exact seven original member roles",eq(p.member_paths,expectedPaths));
  for(const name of Object.values(p.member_paths)){test("Unique selected original path "+name,!selected.has(name)&&!name.startsWith("/")&&!name.split("/").includes(".."));selected.add(name);}
  test(m+" three complete saved stage records",p.saved_stage_records.length===3&&accepted.stage_receipts.length===3);
  knownBytes+=p.source.bytes+p.audit.bytes+p.object.bytes+H(jsonBytes(accepted)).bytes;
  for(let j=0;j<3;j++){
   const kind=["compile","replay","audit"][j],name=index+"-"+kind,savedRecord=saved.stages.find(s=>s.name===name),record=p.saved_stage_records[j],withoutName=Object.fromEntries(Object.entries(savedRecord).filter(([k])=>k!=="name")),pin=H(jsonBytes(record)),receipt=accepted.stage_receipts[j],binding=stages.serialized_record_pins.find(x=>x.name===name);
   stagePins.push({name,...pin,status:"PASS"});knownBytes+=pin.bytes;
   test(name+" complete saved record equality",eq(record,withoutName)&&record.module===m&&record.kind===kind);
   test(name+" exact original serialized receipt",receipt.name===name&&receipt.status==="PASS"&&receipt.sha256===pin.sha256&&eq(binding,{name,...pin,status:"PASS"}));
   test(name+" original successful admission flags",record.status==="PASS"&&record.returncode===0&&record.timed_out===false&&record.interrupted===false&&record.failure===null&&record.warning_seen===false);
   test(name+" both full source maps",eq(record.source_hashes_before,sourceMap)&&eq(record.source_hashes_after,sourceMap));
   const before=Object.fromEntries(c.providers.map((q,k)=>[q.module,k<i||k===i&&j>0?q.object:null])),after=Object.fromEntries(c.providers.map((q,k)=>[q.module,k<=i?q.object:null]));
   test(name+" exact same object maps",eq(record.object_hashes_before,before)&&eq(record.object_hashes_after,after));
   test(name+" original exact context and direct objects",record.dependency_context_sha256===c.dependency_context_sha256&&eq(record.direct_dependency_bindings,Object.fromEntries(imports.map(dep=>[dep,p.direct_dependency_pins[dep].object]))));
   const cmd=record.command,env=record.environment;
   test(name+" strict original command",kind==="replay"?cmd.length===3&&cmd[0]===accepted.checker.path&&cmd[1]==="-v"&&cmd[2]===m:cmd[0].endsWith("/toolchain/bin/lean")&&eq(cmd.slice(1,5),c.runtime.flags)&&eq(cmd.slice(5),kind==="compile"?["-o",stem+".olean",stem+".lean"]:["ImportedAudit"+(i+1)+".lean"]));
   test(name+" strict original execution resources",eq(record.cpu_affinity,[0])&&record.address_space_limit_bytes===8589934592&&record.cwd===c.runtime.context_path&&env.LEAN_PATH===c.runtime.context_path&&env.LEAN_NUM_THREADS==="1"&&env.KERNEL_REPLAY_JOBS==="1"&&env.KERNEL_REPLAY_BATCH_SIZE==="1"&&record.elapsed_seconds>=0&&record.elapsed_seconds<=1200&&record.aggregate_wall_seconds>=0&&record.aggregate_wall_seconds<=1200);
  }
 }
 test("Exact seventeen distinct members",selected.size===17&&c.selected_member_count===17&&authority.selected_member_count===17);
 test("Complete exact six receipt bindings",eq(stagePins,stages.serialized_record_pins)&&eq(stages.bindings,saved.stage_record_bindings)&&eq(stages.accepted_receipts,saved.accepted.flatMap(p=>p.stage_receipts))&&authority.original_stage_receipt_count===6);
 test("Exact two accepted object pins",eq(c.providers.map(p=>p.object),[{bytes:5731064,sha256:"2701a900be44ef7b285b4a95ce702ced9b236c0f43e82869754f6a37d957118f"},{bytes:655640,sha256:"597dca63ae8932cf8655d2eea11012cdf646d9bf11778102869223860b27919f"}]));
 test("Measured object maximum",c.limits.max_object_bytes===5731064&&Math.max(...c.providers.map(p=>p.object.bytes))===c.limits.max_object_bytes);
 test("Exact archive caps",c.limits.max_zip_bytes===c.original.zip_bytes&&c.limits.max_zip_uncompressed_bytes===c.original.tar_bytes&&c.limits.max_tar_gzip_bytes===c.original.tar_bytes);
 test("Conservative exact selected aggregate cap",knownBytes===6443256&&knownBytes===authority.caps.known_selected_nonshared_bytes&&c.limits.max_metadata_bytes===1048576&&c.limits.max_selected_total_bytes===knownBytes+3*c.limits.max_metadata_bytes&&c.limits.max_selected_total_bytes===9588984&&eq(c.limits,authority.caps.limits));
 for(const[k,value]of Object.entries(c.limits))if(k!=="max_object_bytes")test("Other cap not increased "+k,value<=oldCase.limits[k]);
 test("Exact unchanged expansion and entry caps",c.limits.max_zip_members===32&&c.limits.max_tar_members===4096&&c.limits.max_total_uncompressed_bytes===134217728);
 test("Output prefix fixed and prospective count124",c.output_prefix===plan.output_prefix+"/"+c.case_id&&plan.output_prefix==="research/checkpoints/serotine95-received-native122-two-original"&&authority.prospective_import_provider_count===124);
 const historical=parsed("AUTHOR_CHECKS.json");
 test("Earlier354 result remains separately attributed",historical.checks_passed===354&&historical.checks_failed===0&&historical.checks.length===354&&historical.checks.every(x=>x.passed)&&meta.recovery_disclosure.includes("unpublished checker was lost"));
 test("Preparation endpoint native and ref counters remain zero",authority.source_author_original_log_reads===0&&authority.native_processes===0&&authority.accepted_proof_replays===0&&authority.original_archive_requests===0&&authority.ref_mutations===0);
 const failures=checks.filter(x=>!x.passed);
 return {schema:"p196-native122-two-receiver-recovered-author-checks-v1",status:failures.length?"FAIL":"AUTHOR_SOURCE_COMPLETE_CURRENT_CONTROLS_PENDING",checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,previous_published_author_checks:354,previous_checker_reexecuted:false,recovery_disclosure:meta.recovery_disclosure,original_endpoint_requests:0,original_parser_invocations:0,original_log_body_reads:0,archive_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,ref_mutations:0,original196_status:"UNDECIDED"};
}
module.exports={checkReceiver122};
