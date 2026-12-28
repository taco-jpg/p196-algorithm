"use strict";
const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),pair=x=>({bytes:x.bytes,sha256:x.sha256}),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),omit=(x,keys)=>Object.fromEntries(Object.entries(x).filter(([k])=>!keys.includes(k)));
const ascii=s=>s.replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0")),pyjson=x=>ascii(JSON.stringify(sort(x),null,2))+"\n";
const nums=x=>typeof x==="number"?1:Array.isArray(x)?x.reduce((n,v)=>n+nums(v),0):x&&typeof x==="object"?Object.values(x).reduce((n,v)=>n+nums(v),0):0;
function funcs(text){const lines=text.split("\n"),out={};for(let i=0;i<lines.length;i++){const m=lines[i].match(/^def ([A-Za-z0-9_]+)\(/);if(!m)continue;let end=i+1;while(end<lines.length&&(!lines[end].trim()||/^\s/.test(lines[end])))end++;out[m[1]]=lines.slice(i,end).join("\n").trimEnd()+"\n";}return out;}
function decls(s){const ms=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)\b/gm)],o={};for(let i=0;i<ms.length;i++){const m=ms[i];let t=s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length);const cut=t.search(/\n(?:\/--|end P196\.|#print axioms)/);if(cut>=0)t=t.slice(0,cut);const j=t.indexOf(":=");o[m[1]]={private:m[0].startsWith("private "),text:t.trimEnd()+"\n",header:t.slice(0,j),raw:t.slice(m[0].length,j),proof:t.slice(j+2).trim()};}return o;}
function head(raw){let depth=0,start=-1,names=[];for(let i=0;i<raw.length;i++){const c=raw[i];if(c==="("||c==="{"){if(depth++===0)start=i+1;}else if(c===")"||c==="}"){if(--depth===0){const m=raw.slice(start,i).match(/^\s*([A-Za-z0-9_\s]+)\s*:/);if(!m)throw Error("binder");names.push(...m[1].trim().split(/\s+/));}}else if(c===":"&&depth===0)return{names,result:raw.slice(i+1).trim()};}throw Error("conclusion");}
module.exports=function checkCurrent(I,H){
const rows=[],c=(id,ok)=>rows.push({id,pass:!!ok}),t=id=>I.files[id].text,j=id=>JSON.parse(t(id)),P=I.config;
for(const[id,f]of Object.entries(I.files))c("whole-ref:"+id,eq(H(f.text),f.pin));
const source=t("receive_originals.py"),validator=t("validate_originals.py"),workflow=t("workflow_candidate.yml.txt"),stage=t("NativeGate.stage.py.txt"),D=j("CONTROL_DELTA.json"),plan=j("RECEIVE_PLAN.json"),M=j("CORE_MANIFEST.json"),contract=j("binding/REVIEW_CONTRACT.json"),binding=j("binding/ACTUAL_SOURCE_BINDING.json"),authority=j("INPUT_AUTHORITY.json"),B=j("STAGE_RECORD_BINDINGS.json"),F=j("FULL_TYPE_INVENTORY.json"),C=j("cases/run-52400079200/CASE.json"),J=j("actual_result"),U=j("actual_union133"),Scope=j("actual_scope"),Runtime=j("RUNTIME_AUTHORITY.json"),DC=j("DATA_CORRECTION.json");
c("actual-current-core",P.core==="6079e3fa7e9c7534e58da0156bd164b194b19bda");c("manifest-current27",M.files.length===26&&Object.keys(I.files).filter(n=>M.files.some(m=>m.path===n)).length===26);
for(const f of M.files)c("manifest-full-pin:"+f.path,eq(H(t(f.path)),pin(f)));
for(const[name,p]of Object.entries(plan.input_pins))c("plan-input:"+name,eq(H(t(name)),p));
c("case-plan-pin",plan.cases.length===1&&plan.cases[0].path==="cases/run-52400079200/CASE.json"&&eq(H(t(plan.cases[0].path)),plan.cases[0].pin));
c("four-program-pins",eq(H(source),contract.receiver_pin)&&eq(H(validator),contract.validator_pin)&&eq(H(workflow),contract.workflow_pin)&&eq(H(t("RECEIVE_PLAN.json")),contract.prepared_plan_pin));
c("baseline-receiver-pin",eq(H(t("baseline/receive_originals.py")),pin(D.baseline_source)));
c("literal-validator",validator===t("baseline/validate_originals.py")&&H(validator).bytes===14690);c("literal-stage",stage===t("baseline/NativeGate.stage.py.txt")&&H(stage).bytes===5290);
function frames(label,before,after,fs){let value=before;for(const[i,f]of fs.entries()){c(label+"-count:"+i,value.split(f.before).length-1===f.count);value=value.split(f.before).join(f.after);}c(label+"-whole-forward",value===after);value=after;for(const[i,f]of [...fs].reverse().entries()){c(label+"-inverse-count:"+i,value.split(f.after).length-1===f.count);value=value.split(f.after).join(f.before);}c(label+"-whole-inverse",value===before);}
c("12-receiver2-workflow-frames",D.frames.length===12&&D.workflow_frames.length===2);
frames("receiver",t("baseline/receive_originals.py"),source,D.frames);frames("workflow",t("baseline/workflow_candidate.yml.txt"),workflow,D.workflow_frames);
const oldFuncs=funcs(t("baseline/receive_originals.py")),curFuncs=funcs(source),literal=Object.keys(curFuncs).filter(n=>oldFuncs[n]===curFuncs[n]),modified=Object.keys(curFuncs).filter(n=>oldFuncs[n]!==curFuncs[n]);
c("all25-callables",Object.keys(curFuncs).length===25&&eq(Object.keys(curFuncs),Object.keys(oldFuncs)));c("21-literal4-modified",literal.length===21&&modified.length===4&&eq(literal,D.literal_callable_blocks)&&eq(modified,D.modified_callable_blocks));
for(const n of literal)c("literal-callable:"+n,curFuncs[n]===oldFuncs[n]);
c("native-stage-exact-producer-member",t("actual_producer_controller").includes(stage)&&eq(H(stage),B.original_stage.extracted_pin));
c("record-function-literal",t("actual_producer_controller").includes(B.original_record_function.text)&&eq(H(B.original_record_function.text),B.original_record_function.pin));
const base=j("baseline_control");c("bound-baseline-control",base.schema==="p196-one-bundle-zero-arm-incoming-receiver-control-review-v1"&&base.status==="PASS"&&base.source_commit===P.baseline_core&&base.checks_failed===0&&base.receiver_sha256===H(t("baseline/receive_originals.py")).sha256);
const scopeCounts={groups:1,providers:5,endpoints:13,selected_members:38,pass_receipts:15,historical_providers:133};
c("contract-and-bound-scope",contract.report_schema==="p196-one-bundle-return-frontier-five-receiver-control-review-v1"&&contract.reviewed_source_commit===P.core&&eq(binding.scope,scopeCounts));
c("prepared-inactive",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
c("only-current-group",plan.group_count===1&&plan.selected_module_count===5&&plan.full_endpoint_count===13&&plan.selected_member_count===38&&C.providers.length===5);
c("exact-order",eq(plan.module_order,C.providers.map(x=>x.module))&&eq(plan.module_order,binding.module_order)&&eq(plan.module_order,C.original_partition.accepted));
c("member-count",C.selected_member_count===38&&3+7*C.providers.length===38);c("output-prefix",C.output_prefix===plan.output_prefix+"/"+C.case_id&&plan.output_prefix==="research/checkpoints/serotine95-received-return-frontier-five-original");
const artifact=j("ARTIFACT_METADATA.json"),run=j("original_run_metadata"),job=j("original_job_metadata"),intake=j("actual_intake"),original=C.original;
c("original-identity",eq(J.identity,{head:"f9246e60846872df3198093ab526af687c0419f3",run_id:52400079200,job_id:162085988298,run_attempt:1})&&eq(J.identity,authority.native_identity));
c("run-metadata",run.id===original.run_id&&run.head_sha===original.head&&run.run_attempt===1&&run.event==="push"&&run.status==="completed"&&run.conclusion==="failure");c("job-metadata",job.id===original.job_id&&job.run_id===original.run_id&&job.head_sha===original.head&&job.run_attempt===1&&job.status==="completed"&&job.conclusion==="failure");
c("saved-metadata-equality",eq(J.original_metadata.run,run)&&eq(J.original_metadata.job,job));
c("result-current-acceptance",J.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&J.transcript_valid===true&&J.checks_passed===601&&J.checks_failed===0&&J.accepted_module_count===5&&J.accepted_endpoint_count===13&&J.native_stage_count===16&&J.partial_acceptance_verified===true);
c("full-seven-scope-preserved",Scope.targets.length===7&&Scope.new_module_count===7&&Scope.new_endpoint_count===16&&Scope.new_native_stages===21&&Scope.old_module_count===133&&eq(C.original_scope,Scope)&&t("actual_scope")===t("cases/run-52400079200/ORIGINAL_SCOPE.json")&&eq(H(t("actual_scope")),C.original_scope_pin));
c("partition-exact",eq(C.original_partition,J.partition)&&C.original_partition.failed.length===1&&C.original_partition.unattempted.length===1&&C.original_partition.incomplete_unaccepted.length===0);
c("no-full-acceptance-promotion",C.full_cohort_acceptance_present===false&&J.full_cohort_native_acceptance===false&&C.providers.every(p=>!C.original_partition.failed.includes(p.module)&&!C.original_partition.unattempted.includes(p.module)));
c("archive-unrequested",C.archive_latch.state==="UNREQUESTED0"&&C.archive_latch.requests===0&&C.archive_latch.maximum_requests===1&&C.archive_latch.owner==="Root95"&&binding.archive_state==="UNREQUESTED0");
c("original-parser-closed",C.original_terminal_latch==="CLOSED_SPENT1"&&C.saved_parser_latch==="CLOSED_SPENT1"&&intake.original_log_requests===1&&intake.parser_invocations===1&&intake.archive_requests===0&&intake.status==="ORIGINAL_AND_PARSER_CLOSED_SPENT1");
c("artifact-frozen",artifact.id===18091964947&&artifact.id===original.artifact_id&&artifact.name===original.artifact_name&&artifact.expired===false&&artifact.size_in_bytes===original.zip_bytes&&artifact.digest==="sha256:"+original.zip_sha256);
c("artifact-run-head",artifact.workflow_run.id===original.run_id&&artifact.workflow_run.head_sha===original.head&&original.run_attempt===1);
c("inner-bundle",original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz"&&original.tar_bytes===12441428&&original.tar_sha256==="4f81f93c4d7e04a0f2619ef6f813c105c6a495a4992031f7b4962ee6e0db9bc6");
c("outer-bundle",original.zip_bytes===12390494&&original.zip_sha256==="7fa2eeab335681b139424f349861c878d7f9cc7bfe9333c880e0577867309057");
c("133-historical-ready",U.provider_count===133&&U.ready_provider_count===133&&U.providers.length===133&&C.original_old_module_count===133&&J.retained_provider_count===133);
const expectedOld=Object.fromEntries(U.providers.map(p=>[p.module,pair(p.object)]));c("complete-historical-objects",eq(C.expected_old_objects,expectedOld)&&eq(J.complete_expected_old_objects,expectedOld)&&eq(authority.expected_old_objects,expectedOld));
c("current-runtime-closure",eq(Runtime.contents,j("actual_runtime_closure"))&&eq(H(t("actual_runtime_closure")),pin(Runtime.current_closure)));
c("runtime-binary-pins",C.runtime.lean_sha256===Runtime.contents.toolchain.lean.sha256&&C.runtime.checker_sha256===Runtime.contents.toolchain.checker.sha256&&C.runtime.checker_sha256===J.declared_checker_sha256);
c("strict-runtime-flags",eq(C.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&C.runtime.address_space_limit_bytes===8589934592&&C.runtime.max_native_wall_seconds===1200);
const allTargets=Scope.targets,allSourceHashes=Object.fromEntries(allTargets.map(p=>[p.module,p.source_sha256])),available=Object.fromEntries(U.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}])),apiSummary=[],receiptSummary=[],acceptedSummary=[],wanted=[...Object.values(C.shared_member_paths)],allowed=new Set(["propext","Classical.choice","Quot.sound"]);let dependencyPairs=0,numericValues=0,knownSelected=0;
c("full-five-inventory",F.modules.length===5&&F.new_module_count===5&&F.new_endpoint_count===13&&eq(F.modules.map(x=>x.module),plan.module_order));
c("case-accepted-records",eq(C.original_accepted_records,J.accepted_authority.map(x=>x.accepted_record)));
for(const[pindex,p]of C.providers.entries()){
const mod=p.module,short=mod.split(".").pop(),native=J.accepted_authority[pindex],rec=p.accepted_record,full=F.modules[pindex],src=t("cases/"+C.case_id+"/sources/"+short+".lean.txt"),aud=t("cases/"+C.case_id+"/audits/"+short+".lean.txt"),index=p.original_target_index,imports=[...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
c("module-and-original-index:"+short,index===pindex+1&&allTargets[index-1].module===mod&&native.module===mod);
c("accepted-record:"+short,eq(rec,native.accepted_record)&&rec.status==="STANDALONE_ACCEPTED_MODULE"&&rec.source_commit===original.head&&rec.original_source_packet_commit===C.original_source_packet_commit);
c("source-and-audit-pins:"+short,eq(H(src),p.source)&&eq(H(aud),p.audit)&&eq(H(src),pin(native.source_origin))&&eq(H(aud),pin(native.audit_origin)));
c("original-source-authority:"+short,eq(p.source_authority,native.source_origin)&&eq(p.audit_authority,native.audit_origin));
c("accepted-object:"+short,eq(p.object,rec.object)&&eq(p.object,native.object)&&rec.source_bytes===p.source.bytes&&rec.source_sha256===p.source.sha256);
c("no-canonical-promotion:"+short,p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&rec.trace===null&&rec.canonical_replay_key===null&&rec.canonical_verifier_invoked===false&&rec.ledger_written===false&&rec.old_module_builds===0&&rec.old_module_replays===0&&rec.old_mathematical_credit===0);
c("original-context:"+short,rec.dependency_context_sha256===C.dependency_context_sha256&&rec.checker.sha256===C.runtime.checker_sha256);
c("imports:"+short,eq(imports,p.imports)&&eq(imports,native.imports)&&eq(Object.keys(p.direct_dependency_pins).sort(),[...imports].sort()));
for(const dep of imports){dependencyPairs++;c("full-dependency-pair:"+short+":"+dep,eq(p.direct_dependency_pins[dep],available[dep]));}
c("complete-type-inventory:"+short,eq(p.full_type,full)&&eq(full,native.full_type_inventory)&&eq(full,j("actual_inventory").modules.find(x=>x.module===mod)));
const defs=decls(src),names=Object.keys(defs).filter(n=>!defs[n].private),eps=names.map(n=>mod+"."+n),ex=[...aud.matchAll(/^example\b/gm)],counts={};
c("full-endpoint-order:"+short,eq(eps,p.endpoints)&&eq(eps,rec.endpoints)&&eq(eps,full.endpoints)&&ex.length===eps.length&&rec.explicit_imported_types===eps.length);
for(const[eidx,n]of names.entries()){
const ep=eps[eidx],raw=defs[n].raw,ar=aud.slice(ex[eidx].index+7,aud.indexOf(":=",ex[eidx].index)),stop=eidx+1<ex.length?ex[eidx+1].index:aud.indexOf("#print axioms",ex[eidx].index),proof=aud.slice(aud.indexOf(":=",ex[eidx].index)+2,stop).trim().replace(new RegExp("\\nend "+mod.replace(/\\./g,"\\\\.")+"ImportedAudit\\s*$"),"").trim(),call=proof.match(/^(?:by\s+exact\s+)?(P196\.[A-Za-z0-9_.]+)\s+([A-Za-z0-9_\s]+)$/),args=head(raw).names;
c("full-source-type:"+ep,full.raw_public_types[ep]===raw&&full.full_public_types[ep]===raw.trim());c("full-audit-type:"+ep,full.raw_expanded_types[ep]===ar&&full.full_expanded_types[ep]===ar.trim()&&ar===raw);
c("explicit-callers:"+ep,eq(args,full.argument_order[ep])&&args.length===full.explicit_argument_counts[ep]&&call&&call[1]===ep&&eq(call[2].trim().split(/\s+/),args));
c("accepted-axioms:"+ep,Array.isArray(rec.observed_axioms[ep])&&new Set(rec.observed_axioms[ep]).size===rec.observed_axioms[ep].length&&rec.observed_axioms[ep].every(x=>allowed.has(x)));
counts[ep]={raw_bytes:H(raw).bytes,callers:args.length};
}
c("complete-axiom-endpoint-set:"+short,eq(Object.keys(rec.observed_axioms).sort(),[...eps].sort()));
const prints=x=>[...x.matchAll(/^#print axioms (\S+)$/gm)].map(z=>z[1]);c("source-and-audit-prints:"+short,eq(prints(src),eps)&&eq(prints(aud),eps));apiSummary.push({module:mod,endpoints:eps,interfaces:counts,source:p.source,audit:p.audit,object:p.object});
const modulePath=mod.replace(/\./g,"/"),paths={source:"actual-target-files/"+modulePath+".lean",object:"actual-target-files/"+modulePath+".olean",audit:"original-target-inputs/"+mod+"/audit.lean.txt",accepted_record:"accepted-modules/"+mod+".json"};
for(const kind of ["compile","replay","audit"])paths[kind+"_receipt"]="stages/"+String(index).padStart(2,"0")+"-"+kind+".json";
c("exact-selected-member-paths:"+short,eq(paths,p.member_paths));wanted.push(...Object.values(paths));
c("three-original-receipts:"+short,p.saved_stage_records.length===3&&rec.stage_receipts.length===3);
const before=Object.fromEntries(allTargets.map((x,i)=>[x.module,i<index-1?J.accepted_authority.find(a=>a.module===x.module)?.object||null:null])),after={...before,[mod]:p.object};
const lean=p.saved_stage_records.find(x=>x.kind==="compile").command[0],checker=rec.checker.path;
for(const[kidx,kind]of ["compile","replay","audit"].entries()){
const st=p.saved_stage_records[kidx],name=String(index).padStart(2,"0")+"-"+kind,originalStage=native.original_stage_records.find(x=>x.name===name),receipt=rec.stage_receipts[kidx],b=B.bindings.find(x=>x.name===name),raw=pyjson(st),h=H(raw),saved=B.serialized_record_pins.find(x=>x.name===name);
c("complete-original-stage:"+name,st.kind===kind&&eq(st,omit(originalStage,["name"]))&&eq(b,native.original_stage_record_bindings.find(x=>x.name===name)));
c("exact-receipt-hash:"+name,receipt.name===name&&receipt.status==="PASS"&&receipt.sha256===h.sha256&&b.receipt_sha256===h.sha256&&eq(pin(saved),h));
c("stage-no-failure:"+name,st.status==="PASS"&&st.module===mod&&st.returncode===0&&st.failure===null&&st.warning_seen===false&&st.timed_out===false&&st.interrupted===false);
c("whole-seven-source-map:"+name,eq(st.source_hashes_before,allSourceHashes)&&eq(st.source_hashes_after,allSourceHashes));
c("whole-seven-object-transition:"+name,eq(st.object_hashes_before,kind==="compile"?before:after)&&eq(st.object_hashes_after,after));
c("object-only-stage-dependency-map:"+name,eq(st.direct_dependency_bindings,Object.fromEntries(imports.map(dep=>[dep,available[dep].object]))));
c("context-receipt-binding:"+name,st.dependency_context_sha256===C.dependency_context_sha256);
const command=kind==="compile"?[lean,...C.runtime.flags,"-o",modulePath+".olean",modulePath+".lean"]:kind==="replay"?[checker,"-v",mod]:[lean,...C.runtime.flags,"ImportedAudit"+index+".lean"];
c("exact-official-command:"+name,eq(st.command,command)&&st.cwd===C.runtime.context_path);
const env=st.environment,envKeys=["LEAN_PATH","LEAN_SYSROOT","PATH","LC_ALL","LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE","TMPDIR"];
c("bounded-official-environment:"+name,(eq(Object.keys(env).sort(),[...envKeys].sort())||eq(Object.keys(env).sort(),[...envKeys,"RUNNER_TRACKING_ID"].sort()))&&env.LEAN_PATH===C.runtime.context_path&&env.LEAN_SYSROOT===lean.replace(/\/bin\/lean$/,"")&&env.LC_ALL==="C"&&env.LEAN_NUM_THREADS==="1"&&env.KERNEL_REPLAY_JOBS==="1"&&env.KERNEL_REPLAY_BATCH_SIZE==="1");
c("original-resource-limits:"+name,st.address_space_limit_bytes===C.runtime.address_space_limit_bytes&&st.cpu_affinity.length===1&&Number.isInteger(st.cpu_affinity[0])&&st.cpu_affinity[0]>=0);
c("finite-bounded-clocks:"+name,["elapsed_seconds","aggregate_wall_seconds"].every(k=>typeof st[k]==="number"&&Number.isFinite(st[k])&&st[k]>=0&&st[k]<=C.runtime.max_native_wall_seconds));
c("declared-log-pin-only:"+name,/^[0-9a-f]{64}$/.test(st.log_sha256));
receiptSummary.push({name,...h,numeric_values:nums(st)});numericValues+=nums(st);knownSelected+=h.bytes;
}
const ar=H(pyjson(rec)),savedAccepted=B.serialized_accepted_record_pins.find(x=>x.module===mod);c("accepted-record-serialization:"+short,eq(ar,pin(savedAccepted)));acceptedSummary.push({module:mod,...ar});
knownSelected+=p.source.bytes+p.audit.bytes+p.object.bytes+ar.bytes;available[mod]={source:pair(p.source),object:pair(p.object)};
}
c("all14-full-dependency-edges",dependencyPairs===14);c("all15-original-receipts",receiptSummary.length===15&&B.accepted_receipts.length===15&&eq(B.accepted_receipts,C.providers.flatMap(x=>x.accepted_record.stage_receipts)));
c("all202-numeric-values",numericValues===202);c("38-distinct-safe-members",wanted.length===38&&new Set(wanted).size===38&&wanted.every(s=>s&&!s.startsWith("/")&&!s.includes("\\")&&!s.split("/").some(x=>x==="."||x==="..")));
c("exact-shared-member-set",eq(C.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
const limits=C.limits;c("measured-object-cap",limits.max_object_bytes===2474408&&limits.max_object_bytes===Math.max(...C.providers.map(p=>p.object.bytes)));
c("exact-selected-total-cap",knownSelected===10020628&&limits.max_selected_total_bytes===knownSelected+3*1048576&&limits.max_selected_total_bytes===13166356);
c("exact-archive-and-total-caps",limits.max_zip_bytes===original.zip_bytes&&limits.max_tar_gzip_bytes===original.tar_bytes&&limits.max_zip_uncompressed_bytes===original.tar_bytes&&limits.max_total_uncompressed_bytes===134217728&&limits.max_metadata_bytes===1048576&&limits.max_zip_members===32&&limits.max_tar_members===4096);
const oldCase=j("rejected_CASE"),rebuilt=JSON.parse(t("rejected_CASE")),inverse=JSON.parse(t("cases/run-52400079200/CASE.json"));
c("real-authored-defect-preserved",DC.rejected_core===P.initial_core&&DC.rejected_binding==="ce7c7ebccb874ff102f034a71cceae55eb83d91a"&&DC.discovered_by==="V1 /root/v1_minimal_review"&&DC.archive_requests===0&&DC.native_processes===0);
c("rejected-and-corrected-pins",eq(H(t("rejected_CASE")),DC.rejected_case_pin)&&eq(H(t("cases/run-52400079200/CASE.json")),DC.corrected_case_pin));
c("five-complete-correction-frames",DC.changed_provider_fields.length===5);
for(const f of DC.changed_provider_fields){const before=oldCase.providers.find(x=>x.module===f.module),after=C.providers.find(x=>x.module===f.module);c("correction-before:"+f.module,eq(before.direct_dependency_pins,f.before));c("correction-after:"+f.module,eq(after.direct_dependency_pins,f.after));rebuilt.providers.find(x=>x.module===f.module).direct_dependency_pins=f.after;inverse.providers.find(x=>x.module===f.module).direct_dependency_pins=f.before;c("stage-map-unmodified:"+f.module,eq(before.saved_stage_records,after.saved_stage_records)&&eq(before.accepted_record,after.accepted_record)&&eq(before.full_type,after.full_type));}
c("only-provider-pairs-semantic-forward",eq(rebuilt,C));c("only-provider-pairs-semantic-inverse",eq(inverse,oldCase));
c("exact-case-forward-bytes",pyjson(rebuilt)===t("cases/run-52400079200/CASE.json"));c("exact-case-inverse-bytes",pyjson(inverse)===t("rejected_CASE"));
c("peer-objection-actual-pin",eq(H(t("v1_initial_objection")),pin(DC.peer_objection))&&DC.peer_objection.commit==="0b5939698461e0239f91be08457f8d6bf24a411b");
const correction=j("metadata_repair_compare");c("exact8-data-paths-plus2-stale-binding-removals",correction.files.length===10&&correction.files.filter(f=>f.status==="modified").length===7&&correction.files.filter(f=>f.status==="added").length===1&&eq(correction.files.filter(f=>f.status==="removed").map(f=>f.filename).sort(),[P.prefix+"/binding/ACTUAL_SOURCE_BINDING.json",P.prefix+"/binding/REVIEW_CONTRACT.json"].sort()));
c("no-program-or-source-change-in-data-fix",correction.files.every(f=>!/\.(?:py|lean\.txt|yml\.txt)$/.test(f.filename)));
const cm=j("metadata_current_commit"),bm=j("metadata_binding_commit"),am=j("metadata_author_commit"),fm=j("metadata_final_commit");
c("current-actual-commit",cm.sha===P.core&&cm.tree.sha===P.core_tree&&cm.parents.length===1&&cm.parents[0].sha===DC.rejected_binding);
c("actual-binding-parent",bm.sha===P.binding&&bm.parents.length===1&&bm.parents[0].sha===P.core);
c("actual-author-parent",am.sha===P.author&&am.parents.length===1&&am.parents[0].sha===P.binding);
c("actual-final-parent",fm.sha===P.final&&fm.tree.sha===P.final_tree&&fm.parents.length===1&&fm.parents[0].sha===P.author);
c("complete-bound-source",binding.source_core===P.core&&binding.source_tree===P.core_tree&&binding.source_parent===DC.rejected_binding&&eq(binding.source_commit_metadata,cm)&&binding.whole_core_file_count===27&&binding.files.length===27);
const dir=j("metadata_current_directory"),ct=j("metadata_case_tree"),st=j("metadata_sources_tree"),at=j("metadata_audits_tree");
for(const f of binding.files){const rel=f.path.slice(P.prefix.length+1),h=H(t(rel));c("bound-current-file:"+rel,f.commit===P.core&&f.path===P.prefix+"/"+rel&&eq(pin(f),h));let leaf;
if(!rel.includes("/"))leaf=dir.find(x=>x.name===rel);
else if(rel.startsWith("cases/"+C.case_id+"/sources/"))leaf=st.tree.find(x=>x.path===rel.split("/").pop());
else if(rel.startsWith("cases/"+C.case_id+"/audits/"))leaf=at.tree.find(x=>x.path===rel.split("/").pop());
else leaf=ct.tree.find(x=>x.path===rel.split("/").pop());
c("actual-current-leaf:"+rel,leaf&&(leaf.type==="file"||leaf.type==="blob")&&leaf.sha===h.git_blob&&leaf.size===h.bytes);
}
const AR=j("author_checks/AUTHOR_REPORT.json"),PR=j("author_checks/PUBLICATION_READBACK.json");
c("author-separate",AR.author==="Root95 /root"&&AR.current_checks_passed===179&&AR.current_checks_failed===0&&AR.source_core===P.core&&AR.source_binding===P.binding);
c("author-receipt-current",PR.source_core===P.core&&PR.binding_commit===P.binding&&PR.author_commit===P.author&&PR.archive_requests===0&&PR.original_requests===0&&PR.parser_invocations===0&&PR.native_processes===0);
const guards=[
["one-fixed-original",source.includes("ORIGINAL_IDS = ((52400079200, 18091964947),)")],
["api-operation-allowlist",source.includes("suffix in ORIGINAL_READS")&&source.includes('suffix in ("git/blobs", "git/trees", "git/commits")')],
["anonymous-signed-redirect",source.includes('headers={"User-Agent": SAFE_HEADERS["User-Agent"]}')&&source.includes('parsed.scheme == "https"')&&source.includes('"Invalid signed artifact destination"')],
["original-latch-before-transfer",curFuncs.receive.indexOf('"UNKNOWN_NO_RETRY"')<curFuncs.receive.indexOf('with api("actions/artifacts/"')&&curFuncs.receive.indexOf("record_state()")<curFuncs.receive.indexOf('with api("actions/artifacts/"')],
["no-transfer-retry",source.includes("This single /zip call is the only original-archive request. No fallback/retry.")&&source.includes('original_download_requests"] <= 1')],
["no-existing-output",source.includes('"Existing receiving directory; no retry"')&&source.includes('"Receiving output already exists in current owner ancestry"')],
["activation-parent",source.includes('[row["sha"] for row in commit["parents"]] == [config["activation_base"]]')],
["six-freeze-fields",source.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")')],
["frozen-input-pins",source.includes('require(pins(path.read_bytes()) == pin, "Complete input file pin")')],
["two-current-nonauthors",source.includes('report["reviewer"] != "Root95 /root"')&&source.includes('len(reviewers) == 2')&&contract.author==="Root95 /root"&&contract.two_distinct_non_author_reviewers_required===true],
["current-report-identity",source.includes('report["source_commit"] == source')&&source.includes('report["schema"] == "p196-one-bundle-return-frontier-five-receiver-control-review-v1" and report["status"] == "PASS"')],
["current-report-pins",source.includes('pins(raw) == expected["pin"]')&&source.includes('report["prepared_plan_sha256"] == sha(prepared)')],
["review-before-transfer",curFuncs.main.indexOf("review_gate(config, head)")<curFuncs.main.indexOf("receive(case, validator)")],
["exact-original-metadata",curFuncs.verify_original_metadata.includes('artifact["size_in_bytes"] == original["zip_bytes"]')&&curFuncs.verify_original_metadata.includes('len(selected) == 1')],
["partial-conclusion-retained",curFuncs.verify_original_metadata.includes('run["conclusion"] == case["original_conclusion"]')&&C.original_conclusion==="failure"],
["zip-pin",curFuncs.receive.includes('len(raw) == original["zip_bytes"] and sha(raw) == original["zip_sha256"]')],
["inner-pin",curFuncs.receive.includes('len(tar_raw) == original["tar_bytes"] and sha(tar_raw) == original["tar_sha256"]')],
["regular-bounded-extraction",curFuncs.receive.includes('item.isfile() and not item.issparse() and not item.linkname')&&curFuncs.receive.includes('item.offset_data + item.size <= uncompressed_size')],
["selected-full-set",curFuncs.receive.includes('set(members) == set(wanted)')&&validator.includes('len(wanted) == case["selected_member_count"] == 3 + 7 * len(case["providers"])')],
["full-dependency-pairs",validator.includes('available[dep] == provider["direct_dependency_pins"][dep]')],
["stage-object-only-pairs",validator.includes('stage["direct_dependency_bindings"] == {dep: available[dep]["object"] for dep in imports}')],
["three-stage-source-object-integrity",validator.includes('len(receipts) == 3')&&validator.includes('stage["source_hashes_before"] == stage["source_hashes_after"] == source_hashes')&&validator.includes('stage["object_hashes_after"] == after')],
["warning-and-sorry-rejection",validator.includes('stage["warning_seen"] is False')&&validator.includes('set(values) <= ALLOWED')&&validator.includes('ALLOWED = {"propext", "Classical.choice", "Quot.sound"}')],
["canonical-keys-null",source.includes('"canonical_keys": {module: None for module in verified}')&&validator.includes('record["canonical_replay_key"] is None')],
["complete133-context",validator.includes('context["old_module_count"] == case["original_old_module_count"]')&&validator.includes('set(context["dependencies"]) == set(case["expected_old_objects"])')],
["dynamic-stage-counts",source.split('"original_stage_receipts": 3 * len(verified)').length-1===2],
["batch15-stages",curFuncs.publish_batch.includes('"original_stage_receipts": 15')],
["group44-files",curFuncs.publish_group.includes('len(files) == case["selected_member_count"] + 6')],
["additive-git",curFuncs.publish_files.includes('tree_lookup(base_tree, path, cache) is None')&&curFuncs.publish_files.includes('"parents": [parent]')],
["actual-publication-leaves",curFuncs.publish_files.includes('leaf["sha"] == pins(raw)["git_blob"] and leaf["size"] == len(raw)')],
["failure-retention",curFuncs.main.includes('"FAILED_NO_AUTOMATIC_RETRY"')&&curFuncs.main.includes('"retained_zip"')&&curFuncs.main.includes('"retained_tar_gzip"')],
["no-proof-process",!/\bsubprocess\.(?:Popen|run|call|check_call)\(/.test(source)&&source.includes('subprocess.check_output(["git", "show"')&&source.includes('subprocess.check_output(["git", "rev-parse"')],
["no-log-or-ref-endpoint",!/(?:actions\/jobs\/.*\/logs|\/rerun\b|git\/refs)/.test(source)],
["workflow-paths",workflow.split(P.prefix).length-1===4&&workflow.includes("contents: write")&&workflow.includes("actions: read")&&workflow.includes("cancel-in-progress: false")],
["workflow-syntax-before-transfer",workflow.indexOf("python3 -m py_compile")<workflow.indexOf("python3 -u")],
["workflow-retains-failure",workflow.includes("if: always()")&&workflow.includes("include-hidden-files: true")&&workflow.includes("persist-credentials: false")],
["workflow-bounds",workflow.includes("timeout-minutes: 12")&&workflow.includes("ulimit -v 1048576")&&workflow.includes("ulimit -t 180")&&workflow.includes("600 python3 -u")],
["current-prefix-schema",plan.schema==="p196-one-bundle-return-frontier-five-receiver-plan-v1"&&plan.batch_schema==="p196-verified-one-original-return-frontier-five-bundle-batch-v1"&&source.includes('PREFIX = "'+P.prefix+'"')&&contract.report_directory===P.prefix+"/control-reviews/"]
];for(const[id,ok]of guards)c("guard:"+id,ok);
const failed=rows.filter(x=>!x.pass);return{schema:"p196-native117-return-frontier-five-current-checks-v1",checks_passed:rows.length-failed.length,checks_failed:failed.length,failed,checks:rows,derived:{scope:scopeCounts,modules:plan.module_order,interfaces:apiSummary,receipts:receiptSummary,accepted_record_serializations:acceptedSummary,complete_numeric_values:numericValues,known_selected_bytes:knownSelected,caps:limits,dependency_pair_count:dependencyPairs,program_frames:12,workflow_frames:2,literal_callable_blocks:literal,modified_callable_blocks:modified,selected_member_paths:wanted,source_commit:P.core,binding_commit:P.binding,author_final:P.final,prior_defect:"Real object-only provider projection rejected; full-pair correction verified before transfer.",native_execution:false,archive_requests:0,original_requests:0,parser_invocations:0}};
};
