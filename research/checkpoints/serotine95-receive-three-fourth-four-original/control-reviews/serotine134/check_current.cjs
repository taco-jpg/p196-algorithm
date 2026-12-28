"use strict";
function checkCurrent(I,H){
const checks=[],ck=(name,ok)=>checks.push({name,pass:!!ok}),canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),py=v=>(JSON.stringify(canon(v),null,2)+"\n").replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
const R=Object.fromEntries(I.references.map(r=>[r.alias,r])),J=a=>JSON.parse(R[a].text),core=p=>R["core:"+p].text,pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),pair=x=>({bytes:x.bytes,sha256:x.sha256});
for(const r of I.references)ck("whole:"+r.alias,eq(H(r.text),r.pin));
const P=J("core:RECEIVE_PLAN.json"),C=J("core:"+I.expected.case_path),SC=J("core:"+I.expected.scope_path),A=J("core:INPUT_AUTHORITY.json"),D=J("core:CONTROL_DELTA.json"),M=J("core:CORE_MANIFEST.json"),SB=J("core:STAGE_RECORD_BINDINGS.json"),B=J("actual-binding"),BC=J("bound-contract"),CC=J("core:REVIEW_CONTRACT.json"),RES=J("result"),META=J("artifactMetadata"),U=J("runtime:PROVIDER_UNION126.json"),TI=J("runtime:FULL_TYPE_INVENTORY.json"),S=core("receive_originals.py"),V=core("validate_originals.py"),W=core("workflow_candidate.yml.txt"),ST=core("NativeGate.stage.py.txt"),RT=R["runtime:prepare_next_history_gate.py"].text,BS=R["baseline:receive_originals.py"].text,BW=R["baseline:workflow_candidate.yml.txt"].text;
const cm=J("core-metadata"),bm=J("binding-metadata"),cd=J("core-diff"),bd=J("binding-diff"),tree=J("actual-prefix-tree");
ck("actual-core-parent-tree",cm.sha===I.identity.core&&cm.tree.sha===I.identity.tree&&eq(cm.parents.map(x=>x.sha),[I.identity.source_parent]));
ck("actual-binding-parent-tree",bm.sha===I.identity.binding&&bm.tree.sha===I.identity.binding_tree&&eq(bm.parents.map(x=>x.sha),[I.identity.core]));
ck("source-parent-saved-result",eq(J("outer-metadata-commit").parents.map(x=>x.sha),[I.identity.result]));
ck("20-new-core-files",cd.files.length===20&&cd.files.every(f=>f.status==="added"&&f.filename.startsWith(I.identity.prefix+"/")));
ck("2-binding-doc-additions",bd.files.length===2&&bd.files.every(f=>f.status==="added"&&f.filename.startsWith(I.identity.prefix+"/binding/")));
ck("complete-prefix-tree",tree.sha===I.identity.source_subtree&&tree.truncated===false&&tree.tree.filter(x=>x.type==="blob").length===20);
for(const l of tree.tree.filter(x=>x.type==="blob")){const h=H(core(l.path));ck("actual-leaf:"+l.path,l.mode==="100644"&&l.sha===h.git_blob&&l.size===h.bytes&&cd.files.find(f=>f.filename===I.identity.prefix+"/"+l.path)?.sha===h.git_blob);}
ck("manifest19-self-excluded",Object.keys(M.files).length===19&&M.self_excluded&&M.parent===I.identity.source_parent);
for(const[n,p]of Object.entries(M.files))ck("manifest:"+n,eq(H(core(n)),p));
ck("binding-identity",B.source_commit===I.identity.core&&B.source_tree===I.identity.tree&&B.source_parent===I.identity.source_parent&&B.source_prefix===I.identity.prefix&&B.source_subtree===I.identity.source_subtree);
ck("binding-programs-plan",eq(B.receiver_pin,H(S))&&eq(B.validator_pin,H(V))&&eq(B.workflow_pin,H(W))&&eq(B.prepared_plan_pin,H(core("RECEIVE_PLAN.json"))));
ck("reviewer-distinct",B.source_author===I.identity.author&&I.identity.reviewer!==I.identity.author&&B.independent_self_approval===false);
ck("exact-bound-contract",eq(BC,{...CC,reviewed_source_commit:I.identity.core,reviewed_source_tree:I.identity.tree,actual_binding_file:I.identity.prefix+"/binding/ACTUAL_SOURCE_BINDING.json",actual_binding_pin:R["actual-binding"].pin}));
ck("contract-schema",BC.report_schema===I.expected.report_schema&&BC.report_directory===I.identity.prefix+"/control-reviews/"&&BC.two_distinct_non_author_reviewers_required===true);
ck("binding-current-scope",eq(B.current_scope,{groups:1,modules:3,endpoints:7,members:24,original_receipts:9,historical_providers:126,historical_source_object_files:252,prospective_selected_providers:129}));
function apply(s,frames,reverse,label){for(const[i,f]of(reverse?[...frames].reverse():frames).entries()){const a=reverse?f.after:f.before,b=reverse?f.before:f.after,n=s.split(a).length-1;ck(label+":"+i,n===f.count);if(n!==f.count)throw Error(label+" occurrence");s=s.split(a).join(b);}return s;}
ck("12+2-frame-counts",D.receiver_frames.length===12&&D.workflow_frames.length===2);
ck("receiver-forward",apply(BS,D.receiver_frames,false,"rf")===S);ck("receiver-inverse",apply(S,D.receiver_frames,true,"ri")===BS);
ck("workflow-forward",apply(BW,D.workflow_frames,false,"wf")===W);ck("workflow-inverse",apply(W,D.workflow_frames,true,"wi")===BW);
ck("actual-baseline-pins",eq(H(BS),D.baseline.receiver_pin)&&eq(H(BW),D.baseline.workflow_pin));
ck("actual-current-pins",eq(H(S),D.current.receiver_pin)&&eq(H(V),D.current.validator_pin)&&eq(H(W),D.current.workflow_pin)&&eq(H(ST),D.current.stage_pin));
function blocks(s){const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)],o={};for(let i=0;i<ms.length;i++){const e=i+1<ms.length?ms[i+1].index:s.indexOf('\nif __name__',ms[i].index);o[ms[i][1]]=s.slice(ms[i].index,e<0?s.length:e).trimEnd();}return o;}
const cb=blocks(S),bb=blocks(BS);ck("26-complete-callables",Object.keys(cb).length===26&&eq(Object.keys(cb),Object.keys(bb)));
for(const n of D.literal_callable_names)ck("literal:"+n,cb[n]===bb[n]);
ck("exact-four-changed",eq(Object.keys(cb).filter(n=>cb[n]!==bb[n]),D.changed_callable_names));
ck("literal-validator14690",V===R["baseline:validate_originals.py"].text&&H(V).bytes===14690);
ck("literal-stage5290",ST===R["baseline:NativeGate.stage.py.txt"].text&&H(ST).bytes===5290&&RT.includes(ST));
ck("literal-producer-serializer",RT.includes(SB.original_record_function.text)&&eq(H(SB.original_record_function.text),SB.original_record_function.pin));
ck("two-module-receipt-multipliers",(S.split('"original_stage_receipts": 3 * len(verified)').length-1)===2&&!S.includes('"original_stage_receipts": 9 * len(verified)'));
ck("batch-nine-receipts",(S.split('"original_stage_receipts": 9,').length-1)===1&&D.batch_stage_count===9);
for(const role of["root","v1"]){const r=J("baseline:control:"+role);ck("prior-control:"+role,r.status==="PASS"&&r.source_commit===I.identity.baseline&&r.checks_failed===0&&r.checks_passed>0&&r.reviewer!==I.identity.author&&r.receiver_sha256===H(BS).sha256&&r.validator_sha256===H(V).sha256);ck("prior-control-pin:"+role,eq(R["baseline:control:"+role].pin,pin(D.baseline.non_author_controls.find(x=>x.path.includes(role==="root"?"/root95/":"/serotine425/")))));}
ck("prior-reviewers-distinct",J("baseline:control:root").reviewer!==J("baseline:control:v1").reviewer);


ck("unarmed-plan",P.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&I.expected.allowed_activation_fields.filter(x=>x!=="status").every(x=>P[x]===null));
ck("prepared-parent-repository",P.repository==="taco-jpg/p196-algorithm"&&P.prepared_input_parent===I.identity.source_parent&&P.last_known_inactive_parent===I.identity.source_parent&&P.branch===SC.activation_branch);
ck("plan-current-counts",P.group_count===1&&P.selected_module_count===3&&P.full_endpoint_count===7&&P.selected_member_count===24&&P.cases.length===1&&eq(P.module_order,C.providers.map(x=>x.module)));
ck("plan-latches",P.original_download_limit===1&&P.per_original_download_limit===1&&P.automatic_retry===false&&P.native_processes===0&&P.accepted_proof_replays===0&&P.forbidden_ref_mutation===true);
ck("input-set12",Object.keys(P.input_pins).length===12&&eq(P.input_pins,B.input_pins));
for(const[n,p]of Object.entries(P.input_pins))ck("plan-input:"+n,eq(H(core(n)),p));
ck("plan-case-and-workflow",P.cases[0].path===I.expected.case_path&&eq(P.cases[0].pin,H(core(I.expected.case_path)))&&eq(P.workflow_pin,H(W)));
ck("frozen-scope-literal",core(I.expected.scope_path)===R.scope.text&&eq(C.original_scope,SC)&&eq(C.original_scope_pin,H(R.scope.text)));
ck("fixed-scope-counts",SC.status==="FROZEN"&&SC.new_module_count===3&&SC.new_endpoint_count===7&&SC.new_native_stages===9&&SC.old_module_count===126&&SC.provider_union_count===126&&SC.portable_provider_ready_count===126&&SC.prospective_selected_provider_count===129);
ck("fixed-original-source",SC.source_commit==="2dc1e3ec7c55a3762ea6aab81410166caedf3325"&&SC.source_commit===C.original_source_packet_commit&&RES.source_core===SC.source_commit);
ck("fixed-no-old-replay",SC.old_builds===0&&SC.old_replays===0&&SC.canonical_verifier_invoked===false&&SC.target_sources_unchanged===true);
ck("selected126-not-global-pool",SC.task33_selected_or_imported===false&&SC.task42_selected_or_imported===false&&SC.selected_retained_provider_subset===126&&RES.retained_provider_count===126&&RES.provider_retention_performed===false);
const id={run_id:I.expected.run,job_id:I.expected.job,run_attempt:I.expected.attempt,head:I.expected.head};
ck("original-exact-tuple",eq(RES.identity,id)&&Object.entries(id).every(([k,v])=>C.original[k]===v)&&META.run_id===id.run_id&&META.job_id===id.job_id&&META.run_attempt===1&&META.activation_commit===id.head);
ck("artifact-authority-literal",core("ARTIFACT_METADATA.json")===R.artifactMetadata.text&&META.accepted_result.commit===I.identity.result&&eq(pin(META.accepted_result),R.result.pin));
const selected=META.selected_artifact;
ck("exact-one-saved-artifact",META.complete_api_result.artifacts.filter(x=>x.id===I.expected.artifact).length===1&&eq(selected,META.complete_api_result.artifacts.find(x=>x.id===I.expected.artifact)));
ck("artifact-run-head",selected.id===C.original.artifact_id&&selected.name===C.original.artifact_name&&selected.expired===false&&selected.workflow_run.id===id.run_id&&selected.workflow_run.head_sha===id.head);
ck("zip-pin",selected.size_in_bytes===C.original.zip_bytes&&selected.digest==="sha256:"+C.original.zip_sha256&&C.original.zip_bytes===10638001);
ck("inner-pin",META.inner_bundle.member===C.original.tar_member&&META.inner_bundle.bytes===C.original.tar_bytes&&META.inner_bundle.sha256===C.original.tar_sha256&&C.original.tar_bytes===10673251&&eq(META.inner_bundle,RES.original_inner_bundle));
ck("external-counters-closed",META.original_requests===1&&META.wrapper_invocations===1&&META.generic_invocations===1&&META.original_parser_closed===true&&META.archive_requests===0);
ck("case-accounting",C.original_parser_entry_accounting.original_acquisitions===1&&C.original_parser_entry_accounting.wrapper_entries===1&&C.original_parser_entry_accounting.generic_validator_entries===1&&C.original_parser_entry_accounting.rejected_before_generic===0&&eq(pin(C.original_parser_entry_accounting.authority),R.artifactMetadata.pin));
const acq=J("ACQUISITION.json"),reservation=J("ACQUISITION_RESERVATION.json");
ck("acquisition-historical-reservation",Object.entries(id).every(([k,v])=>acq[k]===v&&reservation[k]===v)&&acq.original_requests===1&&acq.original_requests_closed===true&&reservation.original_endpoint_requests_reserved===1&&reservation.owner==="Root95");
ck("historical-capture-before-parser",acq.status==="WHOLE_TERMINAL_ORIGINAL_SAVED_PARSER_PENDING"&&acq.parser_invocations===0&&META.generic_invocations===1);
ck("result-pure-counters-separate",["original_endpoint_requests","artifact_requests","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations"].every(k=>RES[k]===0)&&RES.actual_original_invocation_claimed_by_this_source===false);
ck("archive-current-unspent",C.archive_latch.state==="UNREQUESTED0"&&C.archive_latch.owner==="Root95"&&C.archive_latch.requests===0&&C.archive_latch.maximum_requests===1&&C.original_terminal_latch==="CLOSED_SPENT1"&&C.saved_parser_latch==="CLOSED_SPENT1");
ck("saved-full-acceptance354",RES.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&RES.transcript_valid===true&&RES.checks_passed===354&&RES.checks_failed===0&&RES.full_cohort_native_acceptance===true&&RES.all_selected_modules_admitted===true&&RES.accepted_module_count===3&&RES.accepted_endpoint_count===7&&RES.native_stage_count===9);
ck("exact-partition",eq(C.original_partition,RES.partition)&&eq(RES.partition,{accepted:P.module_order,failed:[],incomplete_unaccepted:[],unattempted:[]})&&eq(RES.accepted,C.original_accepted_records));
const old=Object.fromEntries(U.providers.map(p=>[p.module,pair(p.object)]));
ck("full126-object-map",U.providers.length===126&&Object.keys(old).length===126&&eq(old,C.expected_old_objects)&&eq(old,RES.complete_expected_old_objects));
ck("new-three-outside-old",P.module_order.every(x=>!Object.prototype.hasOwnProperty.call(old,x))&&C.original_old_module_count===126&&P.module_order.length+Object.keys(old).length===129);
ck("historical252-files",Object.keys(old).length*2===252&&B.current_scope.historical_source_object_files===252);
ck("stage-bindings-saved",eq(SB.bindings,RES.stage_record_bindings)&&SB.serialized_record_pins.length===9&&SB.serialized_accepted_record_pins.length===3);
const available=Object.fromEntries(U.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}])),sourceMap=Object.fromEntries(C.providers.map(p=>[p.module,p.source.sha256])),objectState=Object.fromEntries(C.providers.map(p=>[p.module,null])),allTypes={},originBindings=[],stagePins=[],recordPins=[],members=Object.values(C.shared_member_paths);
let knownBytes=0,endpointCount=0,objectBytes=0;


for(const[pindex,p]of C.providers.entries()){
 const m=p.module,short=m.split(".").pop(),ft=p.full_type,t=SC.targets[pindex],ar=RES.accepted_authority[pindex],r=p.accepted_record,src=R["source:"+m],aud=R["audit:"+m],rawSource=src.text,rawAudit=aud.text;
 ck("provider-order:"+m,p.original_target_index===pindex+1&&m===P.module_order[pindex]&&m===t.module&&m===RES.accepted[pindex].module);
 for(const[k,ref]of[["source",src],["audit",aud]]){
  const origin=p[k+"_authority"];
  ck("actual-"+k+":"+m,eq(H(ref.text),p[k])&&eq(pin(origin),ref.pin)&&ref.url==="https://raw.githubusercontent.com/taco-jpg/p196-algorithm/"+origin.commit+"/"+origin.path);
  ck("copied-"+k+":"+m,core("cases/run-"+I.expected.run+"/"+(k==="source"?"sources":"audits")+"/"+short+".lean.txt")===ref.text);
  ck("frozen-"+k+":"+m,t[k+"_origin_commit"]===origin.commit&&t[k+"_origin_path"]===origin.path&&t[k+"_bytes"]===ref.pin.bytes&&t[k+"_sha256"]===ref.pin.sha256&&t[k+"_git_blob"]===ref.pin.git_blob);
 }
 originBindings.push({module:m,source:p.source_authority,audit:p.audit_authority});
 ck("authority-record:"+m,eq(ar.accepted_record,r)&&eq(r,RES.accepted[pindex])&&eq(ar.full_type_inventory,ft)&&eq(ar.object,p.object)&&ar.source_packet_commit===SC.source_commit);
 ck("explicit-native-acceptance:"+m,r.status==="STANDALONE_ACCEPTED_MODULE"&&r.module===m&&r.source_commit===id.head&&r.original_source_packet_commit===SC.source_commit&&r.source_bytes===p.source.bytes&&r.source_sha256===p.source.sha256&&eq(r.object,p.object)&&r.explicit_imported_types===p.endpoints.length);
 ck("canonical-not-invented:"+m,p.accepted_key===null&&r.canonical_replay_key===null&&r.trace===null&&r.canonical_verifier_invoked===false&&r.ledger_written===false&&r.old_module_builds===0&&r.old_module_replays===0&&r.old_mathematical_credit===0);
 ck("original-context:"+m,r.dependency_context_sha256===C.dependency_context_sha256&&r.checker.sha256===C.runtime.checker_sha256);
 ck("all-full-type-maps:"+m,eq(ft,TI.modules[pindex])&&eq(ft.endpoints,p.endpoints)&&eq(r.endpoints,p.endpoints)&&eq(t.endpoints,p.endpoints)&&eq(ft.full_public_types,ft.full_expanded_types)&&eq(ft.raw_public_types,ft.raw_expanded_types));
 const imports=[...rawSource.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 ck("literal-imports:"+m,eq(imports,p.imports)&&eq(imports,t.imports));
 for(const dep of imports)ck("same-context-dependency:"+m+"->"+dep,available[dep]!==undefined&&eq(available[dep],p.direct_dependency_pins[dep]));
 const ex=[...rawAudit.matchAll(/^example([\s\S]*?):= by\n\s+exact ([^\n]+)\n/gm)];
 ck("imported-audit-endpoint-count:"+m,ex.length===p.endpoints.length&&r.explicit_imported_types===ex.length);
 for(const[i,ep]of p.endpoints.entries()){
  const name=ep.slice(m.length+1),token="theorem "+name,start=rawSource.indexOf(token)+token.length,end=rawSource.indexOf(":= by",start),raw=rawSource.slice(start,end);
  const args=ft.argument_order[ep];
  ck("complete-raw-public-type:"+ep,start>=token.length&&end>start&&raw===ft.raw_public_types[ep]&&raw.trim()===ft.full_public_types[ep]);
  ck("full-explicit-imported-caller:"+ep,ex[i]&&ex[i][1]===raw&&ex[i][2].trim()===ep+" "+args.join(" ")&&args.length===ft.explicit_argument_counts[ep]&&eq(args,t.argument_order[ep]));
  ck("standard-axioms:"+ep,eq(r.observed_axioms[ep],["Classical.choice","Quot.sound","propext"])&&rawSource.includes("#print axioms "+ep)&&rawAudit.includes("#print axioms "+ep));
 }
 allTypes[m]=ft;endpointCount+=p.endpoints.length;objectBytes+=p.object.bytes;knownBytes+=p.source.bytes+p.audit.bytes+p.object.bytes;
 const mp=p.member_paths,base=m.replaceAll(".","/"),idx=String(pindex+1).padStart(2,"0");
 ck("seven-member-roles:"+m,eq(mp,{accepted_record:"accepted-modules/"+m+".json",audit:"original-target-inputs/"+m+"/audit.lean.txt",audit_receipt:"stages/"+idx+"-audit.json",compile_receipt:"stages/"+idx+"-compile.json",object:"actual-target-files/"+base+".olean",replay_receipt:"stages/"+idx+"-replay.json",source:"actual-target-files/"+base+".lean"}));
 members.push(...Object.values(mp));
 const acceptedPin=H(py(r));
 ck("accepted-record-serialization:"+m,eq(acceptedPin,pin(SB.serialized_accepted_record_pins[pindex]))&&SB.serialized_accepted_record_pins[pindex].module===m);
 recordPins.push({module:m,...acceptedPin});knownBytes+=acceptedPin.bytes;
 const directObjects=Object.fromEntries(imports.map(x=>[x,p.direct_dependency_pins[x].object]));
 for(const[si,kind]of["compile","replay","audit"].entries()){
  const s=p.saved_stage_records[si],full=RES.stages[pindex*3+si],name=idx+"-"+kind;const body={...full};delete body.name;
  ck("saved-stage-body:"+name,eq(s,body)&&full.name===name&&s.kind===kind&&s.module===m&&eq(Object.keys(s).sort(),[...SB.saved_stage_record_keys].sort()));
  const h=H(py(s)),saved=SB.serialized_record_pins.find(x=>x.name===name),receipt=r.stage_receipts[si],bind=SB.bindings.find(x=>x.name===name);
  ck("original-receipt-hash:"+name,eq(h,pin(saved))&&receipt.name===name&&receipt.sha256===h.sha256&&receipt.status==="PASS"&&bind.receipt_sha256===h.sha256&&bind.checks_passed===true);
  ck("stage-success:"+name,s.status==="PASS"&&s.returncode===0&&s.timed_out===false&&s.interrupted===false&&s.failure===null&&s.warning_seen===false);
  ck("full-three-source-map:"+name,eq(s.source_hashes_before,sourceMap)&&eq(s.source_hashes_after,sourceMap));
  ck("object-before:"+name,eq(s.object_hashes_before,objectState));if(kind==="compile")objectState[m]=p.object;
  ck("object-after:"+name,eq(s.object_hashes_after,objectState));
  ck("same-stage-dependencies:"+name,eq(s.direct_dependency_bindings,directObjects)&&s.dependency_context_sha256===C.dependency_context_sha256);
  const lean=r.checker.path.replace(/checker\/\.lake\/build\/bin\/lean4checker$/,"toolchain/bin/lean");
  const cmd=kind==="compile"?[lean,...C.runtime.flags,"-o",base+".olean",base+".lean"]:kind==="replay"?[r.checker.path,"-v",m]:[lean,...C.runtime.flags,"ImportedAudit"+(pindex+1)+".lean"];
  ck("strict-command:"+name,eq(s.command,cmd)&&s.cwd===C.runtime.context_path);
  ck("resource-limits:"+name,s.address_space_limit_bytes===C.runtime.address_space_limit_bytes&&eq(s.cpu_affinity,[0])&&s.aggregate_wall_seconds<=C.runtime.max_native_wall_seconds&&s.elapsed_seconds>=0&&s.environment.LEAN_PATH===C.runtime.context_path&&s.environment.LEAN_NUM_THREADS==="1"&&s.environment.KERNEL_REPLAY_JOBS==="1"&&s.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&s.environment.LC_ALL==="C");
  stagePins.push({name,...h});knownBytes+=h.bytes;
 }
 available[m]={source:pair(p.source),object:pair(p.object)};
}
ck("three-provider-count-seven-endpoints",C.providers.length===3&&endpointCount===7&&TI.new_module_count===3&&TI.new_endpoint_count===7);
ck("24-unique-safe-member-paths",members.length===24&&new Set(members).size===24&&members.every(x=>!x.startsWith("/")&&!x.includes("\\")&&!x.split("/").some(p=>p===".."||p==="."||p==="")));
ck("three-shared-member-roles",eq(C.shared_member_paths,{artifact_bindings:"artifact-bindings.json",dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json"}));
ck("object-exact-total-and-max",objectBytes===I.expected.object_bytes&&Math.max(...C.providers.map(p=>p.object.bytes))===I.expected.max_object_bytes);
ck("derived-selected-cap",knownBytes===5899934&&C.limits.max_metadata_bytes===1048576&&knownBytes+3*C.limits.max_metadata_bytes===C.limits.max_selected_total_bytes&&C.limits.max_selected_total_bytes===I.expected.selected_bytes);
ck("exact-archive-resource-caps",eq(C.limits,{max_metadata_bytes:1048576,max_object_bytes:2942704,max_selected_total_bytes:9045662,max_tar_gzip_bytes:10673251,max_tar_members:4096,max_total_uncompressed_bytes:134217728,max_zip_bytes:10638001,max_zip_members:32,max_zip_uncompressed_bytes:10673251}));


const requiredGuards={
 "review-frozen-status":S.includes('config["status"] == "FROZEN_ONE_ORIGINAL_RECEIVE"'),
 "review-current-source":S.includes('git_show(source, PREFIX + "/" + name) == raw'),
 "review-six-fields":S.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'),
 "review-only-six":S.includes('{k: v for k, v in config.items() if k not in changed}')&&S.includes('{k: v for k, v in original_plan.items() if k not in changed}'),
 "review-report-pin":S.includes('pins(raw) == expected["pin"]')&&S.includes('report["source_commit"] == source and report["checks_failed"] == 0 and report["checks_passed"] > 0'),
 "review-distinct-nonauthor":S.includes('report["reviewer"] != "Native117 /root/native117_retry"')&&S.includes('len(reviewers) == 2'),
 "review-activation-ancestry":S.includes('[row["sha"] for row in commit["parents"]] == [config["activation_base"]]'),
 "persist-before-zip":cb.receive.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})')<cb.receive.indexOf('with api("actions/artifacts/"')&&cb.receive.indexOf("record_state()")<cb.receive.indexOf('with api("actions/artifacts/"'),
 "one-zip-call":(S.split('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip", original_redirect=True)').length-1)===1,
 "no-retry":S.includes('not OUT.exists() and not OUT.is_symlink()')&&S.includes('STATE["original_download_requests"] <= 1'),
 "anonymous-signed-redirect":cb.api.includes('headers={"User-Agent": SAFE_HEADERS["User-Agent"]}')&&!cb.api.split('headers={"User-Agent": SAFE_HEADERS["User-Agent"]}')[1]?.split("except")[0]?.includes('"Authorization"'),
 "https-only-redirect":cb.api.includes('parsed.scheme == "https" and allowed and not parsed.username and not parsed.password and parsed.port in (None, 443)'),
 "restricted-signed-hosts":cb.api.includes('host.endswith(".blob.core.windows.net") or host.endswith(".githubusercontent.com")'),
 "partial-retention":cb.copy_bounded.includes("partial bytes retained")&&cb.receive.includes("UNKNOWN_NO_RETRY"),
 "zip-exact-before-open":cb.receive.indexOf('"Actual original ZIP pin"')<cb.receive.indexOf("zipfile.ZipFile"),
 "inner-exact-before-gzip":cb.receive.indexOf('"Actual raw tar.gz pin"')<cb.receive.indexOf("gzip.open"),
 "zip-single-member":cb.receive.includes('len(regular) == 1')&&cb.receive.includes('"Special/encrypted ZIP member"')&&cb.receive.includes('"Duplicate ZIP name"'),
 "tar-regular-bounds":cb.receive.includes('item.isfile() and not item.issparse() and not item.linkname')&&cb.receive.includes('item.offset_data + item.size <= uncompressed_size'),
 "complete-selected-set":cb.receive.includes('set(members) == set(wanted)')&&cb.receive.includes('selected_total <= limits["max_selected_total_bytes"]'),
 "validation-before-publication":cb.receive.includes("validator.validate_original_members(case, members)")&&cb.main.indexOf("receive(case, validator)")<cb.main.indexOf("publish_group("),
 "additive-only-git-publication":cb.publish_files.includes('tree_lookup(base_tree, path, cache) is None')&&cb.publish_files.includes('path.startswith(prefix + "/")'),
 "published-whole-blob-pin":cb.publish_blob.includes('result["sha"] == pins(raw)["git_blob"]')&&cb.publish_files.includes('"Actual publication ancestry"'),
 "descriptor-v2":cb.publish_group.includes('"p196-verified-original-modules-receiving-v2"'),
 "closed-batch-once":cb.publish_batch.includes('STATE["original_download_requests"] == 1 and len(STATE["published_groups"]) == 1'),
 "data-only-no-subprocess-native":!S.includes("lean4checker")&&!S.includes("lake build")&&!S.includes("lean --")&&P.native_processes===0,
 "no-ref-api":eq(P.allowed_api_mutations,["git/blobs","git/trees","git/commits"])&&!S.includes('api("git/refs')&&!S.includes('api("git/matching-refs'),
 "immutable-validator-boundary":V.includes('stage == saved[0]')&&V.includes('case["expected_old_objects"]')&&V.includes('"Whole original source map"')&&V.includes('"Original direct object bindings"')&&V.includes('"Exact selected order"')
};
for(const[n,v]of Object.entries(requiredGuards))ck("protocol:"+n,v);
ck("workflow-current-prefix",!W.includes("serotine95-receive-four-clock-repair-original")&&(W.split(I.identity.prefix).length-1)===4&&W.includes("fetch-depth: 0")&&W.includes("persist-credentials: false"));
ck("workflow-bounds-and-retention",W.includes("timeout-minutes: 12")&&W.includes("ulimit -v 1048576")&&W.includes("ulimit -t 180")&&W.includes("timeout --signal=TERM --kill-after=10s 600")&&W.includes("if: always()")&&W.includes("cancel-in-progress: false"));
const workflowNames=J("workflows-tree").tree.map(x=>".github/workflows/"+x.path);
ck("no-current-active-workflow",!workflowNames.includes(P.workflow_path)&&P.forbidden_active_workflows.every(n=>!workflowNames.includes(n)));
ck("source-no-activation",cd.files.every(f=>!f.filename.startsWith(".github/"))&&bd.files.every(f=>!f.filename.startsWith(".github/")));
ck("publication32-additive-files",C.selected_member_count+6+1+1===32&&S.includes('len(files) == case["selected_member_count"] + 6'));
const am=J("author-metadata"),fm=J("author-final-metadata"),arpt=J("author-report"),art=J("author-returned");
ck("author-lineage",am.sha===I.identity.author_commit&&eq(am.parents.map(x=>x.sha),[I.identity.binding])&&fm.sha===I.identity.author_final&&fm.tree.sha===I.identity.author_final_tree&&eq(fm.parents.map(x=>x.sha),[I.identity.author_commit]));
ck("author19-add-only",J("author-diff").files.length===19&&J("author-diff").files.every(f=>f.status==="added"&&f.filename.startsWith(I.identity.prefix+"/author_checks/")));
ck("author-final-two-add-only",J("author-final-diff").files.length===2&&J("author-final-diff").files.every(f=>f.status==="added"&&f.filename.startsWith(I.identity.prefix+"/author_checks/")));
for(const alias of["author-report","author-returned","author-receipt"]){const all=[...J("author-diff").files,...J("author-final-diff").files],p=R[alias].url.split(I.identity.author_final+"/")[1];ck("actual-author-leaf:"+alias,all.find(x=>x.filename===p)?.sha===R[alias].pin.git_blob);}
ck("author-current-separate-attribution",arpt.source_commit===I.identity.core&&arpt.binding_commit===I.identity.binding&&arpt.independent_review===false&&arpt.author===I.identity.author&&arpt.source_checks_passed===458&&arpt.binding_checks_passed===33&&arpt.checks_failed===0&&eq(art.returned_cjs,art.returned_mjs.result));
ck("author-program-binding",eq(arpt.programs.receiver,H(S))&&eq(arpt.programs.validator,H(V))&&eq(arpt.programs.stage,H(ST))&&eq(arpt.programs.workflow,H(W))&&eq(arpt.programs.prepared_plan,H(core("RECEIVE_PLAN.json"))));
ck("review-operations-all-zero",Object.values(I.operations).every(x=>x===0));
return {schema:"p196-serotine134-three-fourth-four-current-checks-v1",source_commit:I.identity.core,binding_commit:I.identity.binding,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,derived:{full_type_maps:allTypes,source_audit_origins:originBindings,serialized_stage_pins:stagePins,serialized_accepted_pins:recordPins,selected_members:members,known_selected_bytes:knownBytes,object_bytes:objectBytes,maximum_object_bytes:Math.max(...C.providers.map(p=>p.object.bytes)),selected_cap:C.limits.max_selected_total_bytes,prospective_selected_providers:Object.keys(available).length},operations:I.operations};
}

module.exports={checkCurrent};
