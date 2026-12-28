"use strict";
function stable(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return "["+v.map(stable).join(",")+"]";return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stable(v[k])).join(",")+"}";}
function equal(a,b){return stable(a)===stable(b);}
function pair(x){return {bytes:x.bytes,sha256:x.sha256};}
function pickPin(x){return {bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob};}
function blocks(text){const found=[...text.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};for(let i=0;i<found.length;i++){let end=i+1<found.length?found[i+1].index:text.length;const part=text.slice(found[i].index,end);const boundary=part.search(/\n(?:class |if __name__)/);out[found[i][1]]=boundary<0?part:part.slice(0,boundary+1);}return out;}
function checkSource(inputs,helpers){
 const {H,extract,lossless,pyDump}=helpers,refs=inputs.references,by=Object.fromEntries(refs.map(r=>[r.id,r]));
 const rows=[],detail={};const ck=(id,ok,note)=>rows.push({id,pass:!!ok,...(note?{note}: {})});
 const txt=id=>{if(!by[id]||typeof by[id].content!=="string")throw Error("Missing complete input "+id);return by[id].content;};
 const js=id=>JSON.parse(txt(id)),cur=n=>txt("current:"+n),cj=n=>JSON.parse(cur(n));
 for(const r of refs)ck("input-pin:"+r.id,r.complete===true&&equal(H(r.content),pickPin(r))&&/^[0-9a-f]{40}$/.test(r.ref)&&typeof r.path==="string");
 ck("unique-input-identifiers",new Set(refs.map(r=>r.id)).size===refs.length);
 const plan=cj("RECEIVE_PLAN.json"),contract=cj("REVIEW_CONTRACT.json"),casePath="cases/run-52400079200/CASE.json",c=cj(casePath),delta=cj("CONTROL_DELTA.json"),manifest=cj("CORE_MANIFEST.json");
 const receiver=cur("receive_originals.py"),validator=cur("validate_originals.py"),workflow=cur("workflow_candidate.yml.txt"),stage=cur("NativeGate.stage.py.txt");
 const initial=js("initial:CASE.json"),correction=cj("DATA_CORRECTION.json");
 const artifact=cj("ARTIFACT_METADATA.json"),authority=cj("INPUT_AUTHORITY.json"),runtime=cj("RUNTIME_AUTHORITY.json"),types=cj("FULL_TYPE_INVENTORY.json"),stagePins=cj("STAGE_RECORD_BINDINGS.json");
 const result=js("authority:result_origin"),union=js("authority:provider_union_origin"),originalTypes=js("authority:full_type_inventory_origin"),closure=js("authority:current_runtime_closure_origin"),intake=js("authority:intake_origin");
 ck("current-source-identity",inputs.source_commit==="6079e3fa7e9c7534e58da0156bd164b194b19bda"&&inputs.source_tree==="e64bf3654afd99637053817874f82477b245a7db");
 const git=inputs.current_git;
 ck("actual-commit-tree",git.commit===inputs.source_commit&&git.root_tree===inputs.source_tree&&git.records[0].data.sha===inputs.source_commit&&git.records[0].data.tree.sha===inputs.source_tree);
 ck("actual-complete-tree-records",git.records.filter(r=>r.kind==="tree").every(r=>r.data.truncated===false));
 const leaves=git.entries.filter(x=>x.type==="blob");
 ck("exact-current-core-files",leaves.length===27&&manifest.files.length===26);
 for(const e of leaves)ck("actual-current-leaf:"+e.path,by["current:"+e.path]?.git_blob===e.sha&&by["current:"+e.path]?.bytes===e.size&&e.mode==="100644");
 for(const p of manifest.files)ck("core-manifest:"+p.path,equal(H(cur(p.path)),pickPin(p)));
 for(const p of ["validate_originals.py","NativeGate.stage.py.txt"])ck("literal-baseline:"+p,cur(p)===txt("baseline:"+p));
 ck("validator-length",H(validator).bytes===14690);ck("stage-length",H(stage).bytes===5290);
 function apply(text,frames,reverse,label){let s=text;const fs=reverse?[...frames].reverse():frames;for(let i=0;i<fs.length;i++){const f=fs[i],a=reverse?f.after:f.before,b=reverse?f.before:f.after;ck(label+":frame:"+i,s.split(a).length-1===f.count);s=s.split(a).join(b);}return s;}
 ck("receiver-forward",apply(txt("baseline:receive_originals.py"),delta.frames,false,"receiver-forward")===receiver);
 ck("receiver-inverse",apply(receiver,delta.frames,true,"receiver-inverse")===txt("baseline:receive_originals.py"));
 ck("workflow-forward",apply(txt("baseline:workflow_candidate.yml.txt"),delta.workflow_frames,false,"workflow-forward")===workflow);
 ck("workflow-inverse",apply(workflow,delta.workflow_frames,true,"workflow-inverse")===txt("baseline:workflow_candidate.yml.txt"));
 ck("exact-frame-counts",delta.frames.length===12&&delta.workflow_frames.length===2);
 const nowBlocks=blocks(receiver),oldBlocks=blocks(txt("baseline:receive_originals.py"));
 ck("callable-inventory",Object.keys(nowBlocks).length===25&&equal(Object.keys(nowBlocks),Object.keys(oldBlocks)));
 for(const n of delta.literal_callable_blocks)ck("literal-callable:"+n,nowBlocks[n]===oldBlocks[n]);
 ck("exact-modified-blocks",equal(Object.keys(nowBlocks).filter(k=>nowBlocks[k]!==oldBlocks[k]).sort(),["main","publish_batch","publish_group","review_gate"]));
 ck("both-dynamic-receipt-formulas",(receiver.match(/"original_stage_receipts": 3 \* len\(verified\)/g)||[]).length===2);
 ck("batch-fifteen",receiver.includes('"original_stage_receipts": 15,'));
 ck("case-schema",c.schema==="p196-original-group-receiving-case-v1");
 ck("current-plan-schema",plan.schema==="p196-one-bundle-return-frontier-five-receiver-plan-v1"&&plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING");
 const freeze=["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"];
 ck("exact-six-freeze-fields",receiver.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 ck("unarmed-future-identities",freeze.slice(1).every(k=>plan[k]===null));
 ck("current-reviewer-exclusion",receiver.includes('report["reviewer"] != "Root95 /root"')&&receiver.includes('require(len(reviewers) == 2, "Distinct non-author controls")')&&contract.author==="Root95 /root"&&contract.two_distinct_non_author_reviewers_required===true);
 ck("review-schema",contract.report_schema==="p196-one-bundle-return-frontier-five-receiver-control-review-v1"&&receiver.includes('report["schema"] == "'+contract.report_schema+'"'));
 ck("review-plan-code-workflow-binding",['report["source_commit"] == source','report["checks_failed"] == 0','report["receiver_sha256"] == sha(receiver_raw)','report["validator_sha256"] == sha(validator_raw)','report["workflow_sha256"] == sha(workflow_raw)','report["prepared_plan_sha256"] == sha(prepared)'].every(x=>receiver.includes(x)));
 for(const [p,pin] of Object.entries(plan.input_pins))ck("plan-input:"+p,equal(H(cur(p)),pin));
 ck("case-plan-pin",equal(plan.cases,[{case_id:c.case_id,path:casePath,pin:H(cur(casePath))}]));
 ck("workflow-plan-pin",equal(plan.workflow_pin,H(workflow)));
 ck("plan-control-pins",equal(contract.receiver_pin,H(receiver))&&equal(contract.validator_pin,H(validator))&&equal(contract.workflow_pin,H(workflow))&&equal(contract.prepared_plan_pin,H(cur("RECEIVE_PLAN.json"))));
 ck("exact-plan-counts",plan.group_count===1&&plan.selected_module_count===5&&plan.selected_member_count===38&&plan.full_endpoint_count===13&&c.providers.length===5);
 ck("exact-original-identity",c.original.run_id===52400079200&&c.original.job_id===162085988298&&c.original.run_attempt===1&&c.original.artifact_id===18091964947&&c.original.head==="f9246e60846872df3198093ab526af687c0419f3");
 ck("artifact-metadata-identity",artifact.id===c.original.artifact_id&&artifact.name===c.original.artifact_name&&artifact.size_in_bytes===c.original.zip_bytes&&artifact.digest==="sha256:"+c.original.zip_sha256&&artifact.workflow_run.id===c.original.run_id&&artifact.workflow_run.head_sha===c.original.head&&!artifact.expired);
 ck("archive-unrequested",c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.owner==="Root95"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1);
 ck("one-original-plan-limit",plan.original_download_limit===1&&plan.per_original_download_limit===1&&plan.automatic_retry===false);
 ck("original-parser-closed",c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1"&&intake.original_log_requests===1&&intake.parser_invocations===1&&intake.archive_requests===0);
 ck("accounting-kept-distinct",c.original_parser_entry_accounting.original_acquisitions===1&&c.original_parser_entry_accounting.wrapper_entries===1&&c.original_parser_entry_accounting.generic_validator_entries===1&&authority.author_accounting_current_receiver_preparation.original_requests===0&&authority.author_accounting_current_receiver_preparation.parser_invocations===0);
 ck("saved-result-current",result.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&result.transcript_valid===true&&result.checks_passed===601&&result.checks_failed===0&&result.accepted_module_count===5&&result.accepted_endpoint_count===13&&result.native_stage_count===16);
 ck("saved-result-identity",equal(result.identity,{head:c.original.head,run_id:c.original.run_id,job_id:c.original.job_id,run_attempt:1}));
 ck("complete-partial-partition",equal(c.original_partition,result.partition)&&equal(c.original_partition.accepted,plan.module_order)&&c.original_partition.failed.length===1&&c.original_partition.unattempted.length===1&&c.original_partition.incomplete_unaccepted.length===0&&!c.full_cohort_acceptance_present);
 ck("no-failed-promotion",equal(c.providers.map(p=>p.module),result.verified_accepted_modules)&&c.providers.every(p=>!result.partition.failed.includes(p.module)&&!result.partition.unattempted.includes(p.module)));
 ck("exact-frozen-scope",cur("cases/run-52400079200/ORIGINAL_SCOPE.json")===txt("authority:original_scope_origin")&&equal(c.original_scope,JSON.parse(cur("cases/run-52400079200/ORIGINAL_SCOPE.json")))&&equal(c.original_scope_pin,H(cur("cases/run-52400079200/ORIGINAL_SCOPE.json"))));
 ck("original-seven-target-scope",c.original_scope.targets.length===7&&c.original_scope.old_module_count===133&&c.original_scope.new_endpoint_count===16&&c.original_scope.new_native_stages===21);
 ck("full-current-partial-maps",equal(authority.accepted_authority,result.accepted_authority)&&equal(authority.expected_old_objects,result.complete_expected_old_objects));
 ck("literal-native-stage",txt("authority:current_controller_origin").includes(stage)&&txt("authority:current_controller_origin").includes(stagePins.original_record_function.text));
 ck("runtime-closure-whole",equal(runtime.contents,closure)&&equal(runtime.current_closure,pickOrigin(by["authority:current_runtime_closure_origin"])));
 ck("runtime-executable-hashes",closure.toolchain.lean.sha256===c.runtime.lean_sha256&&closure.toolchain.checker.sha256===c.runtime.checker_sha256&&result.declared_checker_sha256===c.runtime.checker_sha256);
 ck("controller-restores-runtime",txt("authority:current_controller_origin").includes('for role,item in closure["toolchain"].items():')&&txt("authority:current_controller_origin").includes('check(path,item["sha256"])'));
 ck("historical133-ready",union.provider_count===133&&union.ready_provider_count===133&&union.source_object_files===266&&c.original_old_module_count===133&&union.providers.length===133);
 const oldObjects=Object.fromEntries(union.providers.map(p=>[p.module,pair(p.object)]));
 ck("whole-old-object-map",equal(oldObjects,c.expected_old_objects)&&equal(oldObjects,result.complete_expected_old_objects));
 for(const p of union.providers)ck("historical-source-object:"+p.module,/^[0-9a-f]{64}$/.test(p.source.sha256)&&p.source.bytes>0&&/^[0-9a-f]{64}$/.test(p.object.sha256)&&p.object.bytes>0&&equal(oldObjects[p.module],c.expected_old_objects[p.module]));
 const available=Object.fromEntries(union.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}]));
 const targetBy=Object.fromEntries(c.original_scope.targets.map(t=>[t.module,t])),allSources=Object.fromEntries(c.original_scope.targets.map(t=>[t.module,t.source_sha256]));
 const accepted=Object.fromEntries(result.accepted_authority.map(x=>[x.module,x]));
 const paths=new Set(Object.values(c.shared_member_paths)),numeric=lossless(txt("authority:result_origin")).value;
 let endpoints=0,edges=0,known=0,numericCount=0;
 const countNums=x=>x&&typeof x==="object"&&Object.keys(x).length===1&&typeof x.__number_token==="string"?1:x&&typeof x==="object"?Object.values(x).reduce((n,v)=>n+countNums(v),0):0;
 const receiptResults=[];

 for(let pi=0;pi<c.providers.length;pi++){
  const p=c.providers[pi],name=p.module.split(".").pop(),sr=by["current:cases/run-52400079200/sources/"+name+".lean.txt"],ar=by["current:cases/run-52400079200/audits/"+name+".lean.txt"],rec=p.accepted_record,auth=accepted[p.module];
  ck("provider-position:"+name,p.original_target_index===pi+1&&c.original_scope.targets[pi].module===p.module);
  ck("source-copy:"+name,equal(H(sr.content),p.source)&&sr.content===txt("origin:"+p.module+":source")&&equal(p.source_authority,pickOrigin(by["origin:"+p.module+":source"])));
  ck("audit-copy:"+name,equal(H(ar.content),p.audit)&&ar.content===txt("origin:"+p.module+":audit")&&equal(p.audit_authority,pickOrigin(by["origin:"+p.module+":audit"])));
  ck("accepted-origin:"+name,equal(p.source_authority,auth.source_origin)&&equal(p.audit_authority,auth.audit_origin)&&equal(p.object,auth.object)&&rec.source_commit===c.original.head&&rec.original_source_packet_commit===c.original_source_packet_commit);
  ck("accepted-record:"+name,equal(rec,auth.accepted_record)&&equal(rec,c.original_accepted_records[pi])&&rec.status==="STANDALONE_ACCEPTED_MODULE"&&rec.source_bytes===p.source.bytes&&rec.source_sha256===p.source.sha256&&equal(rec.object,p.object));
  ck("authority-kind:"+name,p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&rec.trace===null&&rec.canonical_replay_key===null&&rec.canonical_verifier_invoked===false&&rec.ledger_written===false&&rec.old_module_builds===0&&rec.old_module_replays===0&&rec.old_mathematical_credit===0);
  const extracted=extract(sr.content,ar.content,p.module),tm=types.modules.find(t=>t.module===p.module),ot=originalTypes.modules.find(t=>t.module===p.module);
  for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("complete-api:"+name+":"+map,equal(extracted[map],p.full_type[map])&&equal(extracted[map],tm[map])&&equal(extracted[map],ot[map])&&equal(extracted[map],auth.full_type_inventory[map]));
  ck("complete-endpoints:"+name,equal(extracted.endpoints,p.endpoints)&&equal(p.endpoints,rec.endpoints)&&equal(p.endpoints,tm.endpoints)&&rec.explicit_imported_types===p.endpoints.length);
  ck("axiom-record:"+name,equal(Object.keys(rec.observed_axioms).sort(),[...p.endpoints].sort())&&Object.values(rec.observed_axioms).every(xs=>xs.length===new Set(xs).size&&xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
  ck("source-audit-print-lists:"+name,equal([...sr.content.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),p.endpoints)&&equal([...ar.content.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),p.endpoints));
  const imports=sr.content.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
  ck("complete-imports:"+name,equal(imports,p.imports)&&equal(imports,auth.imports)&&equal(Object.keys(p.direct_dependency_pins).sort(),[...imports].sort()));
  for(const dep of imports){edges++;ck("full-current-dependency:"+name+"->"+dep,!!available[dep]&&equal(p.direct_dependency_pins[dep],available[dep]));}
  const expPaths={source:"actual-target-files/"+p.module.replaceAll(".","/")+".lean",object:"actual-target-files/"+p.module.replaceAll(".","/")+".olean",audit:"original-target-inputs/"+p.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+p.module+".json"};
  for(const kind of ["compile","replay","audit"])expPaths[kind+"_receipt"]="stages/"+String(pi+1).padStart(2,"0")+"-"+kind+".json";
  ck("exact-seven-member-roles:"+name,equal(expPaths,p.member_paths)&&Object.keys(p.member_paths).length===7);
  for(const path of Object.values(p.member_paths)){ck("unique-safe-member:"+path,!paths.has(path)&&!path.startsWith("/")&&!path.split("/").some(x=>x==="."||x===".."||!x)&&!path.includes("\\")&&!path.includes("\0"));paths.add(path);}
  const before=Object.fromEntries(c.original_scope.targets.map((t,i)=>[t.module,i<pi?c.providers[i].object:null])),after={...before,[p.module]:p.object};
  ck("three-original-receipts:"+name,p.saved_stage_records.length===3&&rec.stage_receipts.length===3);
  for(let ki=0;ki<3;ki++){
   const kind=["compile","replay","audit"][ki],index=pi*3+ki,s=p.saved_stage_records[ki],rs=result.stages[index],sp=stagePins.serialized_record_pins[index],marker=String(pi+1).padStart(2,"0")+"-"+kind;
   const withoutName={...rs};delete withoutName.name;
   ck("saved-full-stage:"+marker,equal(s,withoutName)&&equal(rs,auth.original_stage_records[ki])&&rs.name===marker&&s.kind===kind&&s.module===p.module);
   ck("stage-pass-flags:"+marker,s.status==="PASS"&&s.returncode===0&&s.failure===null&&s.warning_seen===false&&s.timed_out===false&&s.interrupted===false);
   ck("whole-seven-source-map:"+marker,equal(s.source_hashes_before,allSources)&&equal(s.source_hashes_after,allSources));
   ck("whole-seven-object-map:"+marker,equal(s.object_hashes_before,kind==="compile"?before:after)&&equal(s.object_hashes_after,after));
   const objectDeps=Object.fromEntries(imports.map(d=>[d,available[d]?.object]));
   ck("stage-object-only-dependencies:"+marker,equal(s.direct_dependency_bindings,objectDeps)&&Object.values(s.direct_dependency_bindings).every(x=>equal(Object.keys(x).sort(),["bytes","sha256"])));
   ck("stage-context:"+marker,s.dependency_context_sha256===c.dependency_context_sha256&&rec.dependency_context_sha256===c.dependency_context_sha256);
   const env=s.environment,lean=env.LEAN_SYSROOT+"/bin/lean",checker=rec.checker.path,path=p.module.replaceAll(".","/");
   const command=kind==="compile"?[lean,...c.runtime.flags,"-o",path+".olean",path+".lean"]:kind==="replay"?[checker,"-v",p.module]:[lean,...c.runtime.flags,"ImportedAudit"+(pi+1)+".lean"];
   ck("stage-command:"+marker,equal(s.command,command)&&s.cwd===c.runtime.context_path&&rec.checker.sha256===c.runtime.checker_sha256);
   const envKeys=["LEAN_PATH","LEAN_SYSROOT","PATH","LC_ALL","LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE","TMPDIR"];
   ck("stage-environment:"+marker,(equal(Object.keys(env).sort(),envKeys.sort())||equal(Object.keys(env).sort(),[...envKeys,"RUNNER_TRACKING_ID"].sort()))&&env.LEAN_PATH===c.runtime.context_path&&env.LC_ALL==="C"&&env.LEAN_NUM_THREADS==="1"&&env.KERNEL_REPLAY_JOBS==="1"&&env.KERNEL_REPLAY_BATCH_SIZE==="1");
   ck("stage-resource-clock:"+marker,s.address_space_limit_bytes===c.runtime.address_space_limit_bytes&&s.cpu_affinity.length===1&&Number.isInteger(s.cpu_affinity[0])&&s.cpu_affinity[0]>=0&&["elapsed_seconds","aggregate_wall_seconds"].every(k=>Number.isFinite(s[k])&&s[k]>=0&&s[k]<=c.runtime.max_native_wall_seconds)&&/^[0-9a-f]{64}$/.test(s.log_sha256));
   const ast={...numeric.stages[index]};delete ast.name;numericCount+=countNums(ast);
   const serialized=pyDump(ast)+"\n",hp=H(serialized);
   ck("exact-producer-receipt:"+marker,equal(hp,pickPin(sp))&&sp.name===marker&&rec.stage_receipts[ki].name===marker&&rec.stage_receipts[ki].status==="PASS"&&rec.stage_receipts[ki].sha256===hp.sha256);
   receiptResults.push({name:marker,...hp});known+=hp.bytes;
  }
  const acceptedAst=numeric.accepted_authority[pi].accepted_record,acceptedBytes=pyDump(acceptedAst)+"\n",ap=H(acceptedBytes),expectedAp=stagePins.serialized_accepted_record_pins[pi];
  ck("accepted-record-serialization:"+name,equal(ap,pickPin(expectedAp))&&expectedAp.module===p.module);
  known+=p.source.bytes+p.audit.bytes+p.object.bytes+ap.bytes;
  endpoints+=p.endpoints.length;available[p.module]={source:pair(p.source),object:pair(p.object)};
 }
 ck("total-five-thirteen-fifteen-thirtyeight",endpoints===13&&receiptResults.length===15&&paths.size===38&&types.new_module_count===5&&types.new_endpoint_count===13);
 ck("fourteen-direct-edges",edges===14);
 ck("receipt-number-tokens",numericCount===202);
 ck("exact-selected-known-bytes",known===10020628&&known===authority.caps.known_selected_bytes);
 ck("exact-shared-metadata-bound",c.limits.max_selected_total_bytes===known+3*1048576&&c.limits.max_selected_total_bytes===13166356);
 ck("preserved-other-caps",c.limits.max_object_bytes===Math.max(...c.providers.map(p=>p.object.bytes))&&c.limits.max_object_bytes===2474408&&c.limits.max_tar_gzip_bytes===12441428&&c.limits.max_zip_bytes===12390494&&c.limits.max_total_uncompressed_bytes===134217728&&c.limits.max_tar_members===4096&&c.limits.max_zip_members===32);
 ck("bundle-pins",equal(authority.inner_bundle,{member:c.original.tar_member,bytes:c.original.tar_bytes,sha256:c.original.tar_sha256,mode:"standalone"})&&equal(result.original_inner_bundle,authority.inner_bundle));
 const initAst=lossless(txt("initial:CASE.json")).value,curAst=lossless(cur(casePath)).value;
 ck("literal-case-serializer",pyDump(initAst)+"\n"===txt("initial:CASE.json")&&pyDump(curAst)+"\n"===cur(casePath));
 for(let i=0;i<5;i++)curAst.providers[i].direct_dependency_pins=initAst.providers[i].direct_dependency_pins;
 ck("exact-data-correction-inverse",pyDump(curAst)+"\n"===txt("initial:CASE.json"));
 ck("data-correction-attribution",correction.rejected_core==="3f04c9c6966540fb297e9d3cd1e5953f3ac6bcaa"&&correction.discovered_by==="V1 /root/v1_minimal_review"&&correction.peer_objection.commit==="0b5939698461e0239f91be08457f8d6bf24a411b"&&correction.validator_unchanged===true&&correction.receiver_program_unchanged===true&&correction.workflow_unchanged===true);
 for(let i=0;i<5;i++)ck("correction-provider-frame:"+i,equal(correction.changed_provider_fields[i],{module:c.providers[i].module,before:initial.providers[i].direct_dependency_pins,after:c.providers[i].direct_dependency_pins}));
 const guards=[
 ["one-shot-before-transfer",receiver.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})')<receiver.indexOf('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip"')],
 ["persist-before-transfer",receiver.slice(receiver.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY"'),receiver.indexOf('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip"')).includes("record_state()")],
 ["single-zip-call",(receiver.match(/with api\("actions\/artifacts\/" \+ str\(original\["artifact_id"\]\) \+ "\/zip"/g)||[]).length===1],
 ["no-redirect-retry",receiver.includes("class NoRedirect")&&receiver.includes("Anonymous original transfer failed; no retry")&&receiver.includes('headers={"User-Agent": SAFE_HEADERS["User-Agent"]}')],
 ["zip-and-inner-exact",receiver.includes('len(raw) == original["zip_bytes"] and sha(raw) == original["zip_sha256"]')&&receiver.includes('len(tar_raw) == original["tar_bytes"] and sha(tar_raw) == original["tar_sha256"]')],
 ["safe-bounded-extraction",["Duplicate tar member","Only regular nonsparse tar members","Tar member bounds","Selected aggregate cap","Every exact selected original member required","Special/encrypted ZIP member","Single exact raw bundle member"].every(x=>receiver.includes(x))],
 ["failure-bytes-retained",receiver.includes("FAILED_NO_AUTOMATIC_RETRY")&&receiver.includes('("ORIGINAL_ARTIFACT.zip", "retained_zip")')&&receiver.includes('("ORIGINAL_BUNDLE.tar.gz", "retained_tar_gzip")')],
 ["validation-before-publication",receiver.indexOf("verified = validator.validate_original_members(case, members)")<receiver.indexOf("def publish_group")],
 ["additive-only-publication",receiver.includes('suffix in ("git/blobs", "git/trees", "git/commits")')&&receiver.includes('"Receiving publication would overwrite"')&&!receiver.includes('"git/refs"')],
 ["actual-git-leaf-readback",receiver.includes("Actual receiving leaf metadata")&&receiver.includes("Actual publication ancestry")],
 ["no-proof-or-transcript-process",!/(?:Popen\(|subprocess\.run\(|actions\/jobs\/.*logs|\/logs")/.test(receiver)&&receiver.includes('["git", "show"')&&receiver.includes('["git", "rev-parse"')],
 ["current-packet-paths",receiver.includes('PREFIX = "'+inputs.prefix+'"')&&workflow.includes(inputs.prefix+"/receive_originals.py")&&workflow.includes(inputs.prefix+"/validate_originals.py")&&!workflow.includes("receive-zero-arm-incoming")],
 ["six-freeze-review-first",receiver.includes('cases, validator = review_gate(config, head)')&&receiver.indexOf('cases, validator = review_gate(config, head)')<receiver.lastIndexOf('members, verified, work = receive(case, validator)')],
 ["workflow-push-only",workflow.includes("  push:")&&!workflow.includes("workflow_dispatch")&&workflow.includes("cancel-in-progress: false")&&workflow.includes("persist-credentials: false")&&workflow.includes("if: always()")],
 ["native-zero-plan",plan.native_processes===0&&plan.accepted_proof_replays===0&&plan.forbidden_ref_mutation===true],
 ["validator-rejects-bad-authority",["No invented canonical key","Original axiom contract","Original same-object stages","Whole original source map","Exact complete historical context hash","Original stage receipt hash/name","Original direct object bindings","Direct accepted dependency identity"].every(x=>validator.includes(x))]
 ];
 for(const [id,ok] of guards)ck("protocol:"+id,ok);
 detail.receipt_reconstruction=receiptResults;detail.numeric_tokens=numericCount;detail.known_selected_bytes=known;detail.member_paths=[...paths].sort();detail.current_modules=c.providers.map(p=>({module:p.module,source:p.source,audit:p.audit,object:p.object,endpoints:p.endpoints,full_type:p.full_type}));
 return {schema:"p196-five-object-v1-current-control-checks-v1",source_commit:inputs.source_commit,status:rows.some(x=>!x.pass)?"FAIL":"PASS",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows,detail,operations:{original_requests:0,archive_requests:0,transcript_parser_invocations:0,native_processes:0,ref_mutations:0}};
}
function pickOrigin(r){return {commit:r.ref,path:r.path,bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob};}
module.exports={checkSource,stable,equal};
