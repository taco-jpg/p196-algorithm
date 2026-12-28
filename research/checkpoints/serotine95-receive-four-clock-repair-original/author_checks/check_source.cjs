"use strict";
module.exports=function checkCurrent(I,H,U){
const T=I.texts,C=I.constants,R=[],ck=(v,n)=>R.push({name:n,passed:!!v}),eq=(a,b)=>U.J(a)===U.J(b),j=k=>JSON.parse(T[k]),pair=p=>({bytes:p.bytes,sha256:p.sha256});
const run="run-"+C.run,ca=j("current:cases/"+run+"/CASE.json"),plan=j("current:RECEIVE_PLAN.json"),a=j("current:INPUT_AUTHORITY.json"),d=j("current:CONTROL_DELTA.json"),co=j("current:REVIEW_CONTRACT.json"),mf=j("current:CORE_MANIFEST.json"),b=j("bound:binding/ACTUAL_SOURCE_BINDING.json"),bc=j("bound:binding/CONTROL_REVIEW_CONTRACT_BOUND.json"),r=j("result:PARSED_RESULT.json"),ac=j("result:ACCEPTANCE_ACCOUNTING.json"),ai=j("result:ACTUAL_INPUT_METADATA.json"),un=j("native:PROVIDER_UNION126.json"),old=j("baseline:CASE.json"),st=j("current:STAGE_RECORD_BINDINGS.json"),s=T["current:receive_originals.py"],w=T["current:workflow_candidate.yml.txt"];
ck(r.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&r.transcript_valid,"saved full acceptance");
ck(r.checks_passed===456&&r.checks_failed===0,"456 formal checks attributed");
ck(eq(r.identity,{run_id:C.run,job_id:C.job,run_attempt:1,head:C.head}),"current original identity");
ck(eq(r.fixed_counts,{modules:4,endpoints:9,native_stages:12,retained_providers:126,prospective_modules:130}),"4/9/12/126/130");
ck(r.source_core==="769b6a2083131473efb4b6eb6ac80fa8253b0ecd","accepted source core");
ck(ac.original_acquisitions===1&&ac.wrapper_entries_total===1&&ac.actual_generic_validator_entries===1&&ac.archive_transfers===0&&ac.all_original_parser_latches_closed&&ac.workflow_retired,"closed1/1/1 archive0 inactive");
ck(eq(ai.scope,ca.original_scope)&&eq(ai.identity,r.identity),"complete actual input");
ck(eq(JSON.parse(T["frozen:scope.json"]),ca.original_scope)&&eq(H(T["frozen:scope.json"]),ca.original_scope_pin),"complete frozen scope");
ck(T["current:cases/"+run+"/ORIGINAL_SCOPE.json"]===T["frozen:scope.json"],"literal scope copy");
ck(ca.original.run_id===C.run&&ca.original.job_id===C.job&&ca.original.artifact_id===C.artifact&&ca.original.head===C.head&&ca.original.run_attempt===1,"CASE original IDs");
ck(ca.original_conclusion==="success"&&ca.full_cohort_acceptance_present&&ca.original_source_packet_commit===r.source_core,"CASE original acceptance");
ck(ca.original_terminal_latch==="CLOSED_SPENT1"&&ca.saved_parser_latch==="CLOSED_SPENT1","closed original/parser CASE");
ck(eq([ca.archive_latch.owner,ca.archive_latch.state,ca.archive_latch.requests,ca.archive_latch.maximum_requests],["Root95","UNREQUESTED0",0,1]),"current archive latch");
ck(ca.archive_latch.evidence.includes(C.result_commit)&&ca.archive_latch.evidence.includes(String(C.artifact)),"current archive evidence");
ck(ca.output_prefix===C.output_prefix+"/"+run&&ca.case_id===run,"case/output paths");

ck(ca.providers.length===4&&ca.selected_member_count===31&&ca.providers.reduce((n,p)=>n+p.endpoints.length,0)===9,"4/9/31 selection");
ck(eq(ca.original_partition,r.partition)&&eq(r.partition,{accepted:ca.providers.map(p=>p.module),failed:[],incomplete_unaccepted:[],unattempted:[]}),"complete accepted partition");
ck(eq(ca.original_accepted_records,r.accepted_authority.map(p=>p.accepted_record)),"all four literal accepted records");
ck(un.provider_count===126&&un.providers.length===126&&un.source_object_files===252,"historical126/252");
ck(eq(Object.fromEntries(un.providers.map(p=>[p.module,pair(p.object)])),ca.expected_old_objects)&&eq(ca.expected_old_objects,r.complete_expected_old_objects)&&eq(ca.expected_old_objects,old.expected_old_objects),"complete unchanged126 object map");
ck(ca.dependency_context_sha256==="898dfa4d9710b499fef7cff9d60e2f804fae5c268815b3206d353f073eab5199","exact original context hash");
ck(eq(ca.runtime,old.runtime)&&ca.runtime.checker_sha256===r.declared_checker_sha256,"literal official runtime/resources");
const available=Object.fromEntries(un.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}]));
for(const p of un.providers)ck(eq(available[p.module].object,ca.expected_old_objects[p.module]),"old object "+p.module);
const sm=Object.fromEntries(ca.original_scope.targets.map(p=>[p.module,p.source_sha256])),before=Object.fromEntries(ca.providers.map(p=>[p.module,null])),members=new Set(Object.values(ca.shared_member_paths)),known=[];
const lengths=[3921,226,1157,1230,4935,209,223,282,1253],callers=[9,9,9,10,9,8,9,14,10];let ei=0;
ck(eq(ca.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}),"three shared names");
for(const[i,p]of ca.providers.entries()){
const q=r.accepted_authority[i],t=ca.original_scope.targets[i],short=p.module.split(".").at(-1),record=j("accepted:"+short+".json"),stem=p.module.replaceAll(".","/");
ck(p.module===q.module&&p.original_target_index===i+1&&t.module===p.module,"ordered module "+short);
ck(eq(record,q.accepted_record)&&eq(record,p.accepted_record),"literal accepted record "+short);
ck(record.status==="STANDALONE_ACCEPTED_MODULE"&&record.source_commit===C.head&&record.original_source_packet_commit===r.source_core,"original record identity "+short);
ck(eq(record.object,p.object)&&eq(q.object,p.object)&&p.source.bytes===record.source_bytes&&p.source.sha256===record.source_sha256,"same accepted source/object "+short);
ck(eq(p.source_authority,q.source_origin)&&eq(p.audit_authority,q.audit_origin),"source/audit origins "+short);
for(const[role,folder]of[["source","sources"],["audit","audits"]]){
const text=T["current:cases/"+run+"/"+folder+"/"+short+".lean.txt"];ck(eq(H(text),p[role]),"full "+role+" pin "+short);ck(text===T["compiled:"+role+":"+short],"compiled literal "+role+" "+short);ck(H(text).git_blob===p[role+"_authority"].git_blob,"authority Git "+role+" "+short);}

const imports=T["current:cases/"+run+"/sources/"+short+".lean.txt"].split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
ck(eq(imports,p.imports)&&eq(imports,q.imports)&&eq(imports,t.imports)&&new Set(imports).size===imports.length,"actual direct imports "+short);
ck(eq(Object.keys(p.direct_dependency_pins).sort(),[...imports].sort()),"all direct dependency keys "+short);
for(const dep of imports)ck(available[dep]&&eq(available[dep],p.direct_dependency_pins[dep]),"same dependency "+short+" <- "+dep);
ck(eq(p.full_type,q.full_type_inventory)&&eq(p.full_type,r.full_type_inventory.modules[i]),"complete four type maps "+short);
ck(eq(record.endpoints,p.endpoints)&&eq(p.endpoints,t.endpoints)&&record.explicit_imported_types===p.endpoints.length,"exact endpoint set "+short);
for(const ep of p.endpoints){
 for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck(typeof p.full_type[k][ep]==="string"&&p.full_type[k][ep].length>0,"full map "+k+" "+ep);
 ck(H(p.full_type.raw_public_types[ep]).bytes===lengths[ei],"raw type bytes "+ep);
 ck(p.full_type.explicit_argument_counts[ep]===callers[ei],"caller count "+ep);
 ck(Array.isArray(record.observed_axioms[ep])&&new Set(record.observed_axioms[ep]).size===record.observed_axioms[ep].length&&record.observed_axioms[ep].every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"standard axioms "+ep);ei++;
}
ck(record.trace===null&&record.canonical_replay_key===null&&!record.canonical_verifier_invoked&&!record.ledger_written,"no invented canonical authority "+short);
ck(record.old_module_builds===0&&record.old_module_replays===0&&record.old_mathematical_credit===0,"no old proof credit "+short);
ck(record.dependency_context_sha256===ca.dependency_context_sha256,"same original context "+short);
const paths={source:"actual-target-files/"+stem+".lean",object:"actual-target-files/"+stem+".olean",audit:"original-target-inputs/"+p.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+p.module+".json"};
for(const k of["compile","replay","audit"])paths[k+"_receipt"]="stages/"+String(i+1).padStart(2,"0")+"-"+k+".json";
ck(eq(paths,p.member_paths),"seven exact member paths "+short);
for(const path of Object.values(paths)){ck(!members.has(path),"unique selected path "+path);members.add(path);}
const after={...before,[p.module]:p.object};
ck(p.saved_stage_records.length===3&&record.stage_receipts.length===3,"three native stages "+short);
for(const[ki,kind]of["compile","replay","audit"].entries()){
const z=p.saved_stage_records[ki],rec=record.stage_receipts[ki],name=String(i+1).padStart(2,"0")+"-"+kind,raw=U.pyJSON(z),pin=H(raw),{name:marker,...original}=r.stages.find(x=>x.name===name),expected=st.serialized_record_pins.find(x=>x.name===name);
ck(eq(z,original)&&z.kind===kind&&z.module===p.module,"whole saved stage "+name);
ck(rec.name===name&&rec.status==="PASS"&&rec.sha256===pin.sha256,"exact original receipt hash "+name);
ck(expected&&eq(pin,{bytes:expected.bytes,sha256:expected.sha256,git_blob:expected.git_blob}),"complete receipt pin "+name);

ck(z.status==="PASS"&&z.returncode===0&&!z.warning_seen&&!z.timed_out&&!z.interrupted&&z.failure===null,"strict receipt flags "+name);
ck(eq(z.source_hashes_before,sm)&&eq(z.source_hashes_after,sm),"whole source map "+name);
ck(eq(z.object_hashes_before,kind==="compile"?before:after)&&eq(z.object_hashes_after,after),"same original prefix object map "+name);
ck(eq(z.direct_dependency_bindings,Object.fromEntries(imports.map(dep=>[dep,available[dep].object]))),"direct dependency object map "+name);
ck(z.dependency_context_sha256===ca.dependency_context_sha256&&z.cwd===ca.runtime.context_path,"same context/cwd "+name);
ck(z.address_space_limit_bytes===ca.runtime.address_space_limit_bytes&&z.cpu_affinity.length===1&&z.environment.LEAN_NUM_THREADS==="1"&&z.environment.KERNEL_REPLAY_JOBS==="1"&&z.environment.KERNEL_REPLAY_BATCH_SIZE==="1","same resource/thread caps "+name);
const lean=ca.runtime.context_path.replace(/\/context$/,"/runtime-extraction/runtime/toolchain/bin/lean"),cmd=kind==="compile"?[lean,...ca.runtime.flags,"-o",stem+".olean",stem+".lean"]:kind==="replay"?[record.checker.path,"-v",p.module]:[lean,...ca.runtime.flags,"ImportedAudit"+(i+1)+".lean"];
ck(eq(z.command,cmd),"official strict command "+name);known.push(pin);
}
known.push(H(U.pyJSON(record)),p.source,p.audit,p.object);available[p.module]={source:pair(p.source),object:p.object};before[p.module]=p.object;
}
ck(ei===9&&members.size===31&&Object.keys(available).length===130,"9endpoints31members130 prospective");
const sum=known.reduce((n,p)=>n+p.bytes,0);
ck(sum===7066864&&sum+3*1048576===10212592,"exact selected cap derivation");
ck(eq(ca.limits,{max_metadata_bytes:1048576,max_object_bytes:3145008,max_selected_total_bytes:10212592,max_tar_gzip_bytes:11094300,max_tar_members:4096,max_total_uncompressed_bytes:134217728,max_zip_bytes:11056801,max_zip_members:32,max_zip_uncompressed_bytes:11094300}),"all exact archive/object/metadata caps");
const art=j("current:ARTIFACT_METADATA.json").artifacts.find(x=>x.id===C.artifact);
ck(art&&art.size_in_bytes===11056801&&art.digest==="sha256:75ed25f43bfae856e82785742143f1b290a35ed8288397188f7c01ed496a9b93"&&!art.expired&&art.workflow_run.id===C.run&&art.workflow_run.head_sha===C.head,"exact saved outer archive");
ck(ca.original.tar_bytes===11094300&&ca.original.tar_sha256==="01b6077e6c98fd993fb5116c593b78ff7b2891b0229c6185b4062f302371eb97"&&ca.original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz","exact inner tar");
ck(eq(a.bundle_transport_receipt,r.original_inner_bundle)&&eq(a.bundle_transport_receipt,ac.inner_bundle),"saved transport authority");
for(const[name,oldText,newText,frames]of[["receiver",T["baseline:receive_originals.py"],s,d.receiver_frames],["workflow",T["baseline:workflow_candidate.yml.txt"],w,d.workflow_frames]]){
 let forward=oldText,inverse=newText;for(const f of frames)forward=U.frame(forward,f.before,f.after,f.count);for(const f of [...frames].reverse())inverse=U.frame(inverse,f.after,f.before,f.count);ck(forward===newText&&inverse===oldText,"whole exact inverse "+name);
 for(const [i,f]of frames.entries())ck(f.count>0&&f.before!==f.after,"bounded frame "+name+" "+i);
}

const ob=U.blocks(T["baseline:receive_originals.py"]),nb=U.blocks(s);
ck(eq(Object.keys(ob),Object.keys(nb))&&Object.keys(nb).length===26,"all26 callable names");
ck(eq(Object.keys(ob).filter(k=>ob[k]===nb[k]),d.literal_callable_names)&&d.literal_callable_names.length===22,"22 literal bodies");
ck(eq(Object.keys(ob).filter(k=>ob[k]!==nb[k]),["review_gate","publish_group","publish_batch","main"]),"only4 scoped changed bodies");
for(const n of d.literal_callable_names)ck(ob[n]===nb[n],"literal body "+n);
ck(d.receiver_frames.length===12&&d.workflow_frames.length===2,"12+2 program frames");
ck(T["current:validate_originals.py"]===T["baseline:validate_originals.py"]&&H(T["current:validate_originals.py"]).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349","literal14690 validator");
ck(T["current:NativeGate.stage.py.txt"]===T["native:NativeGate.stage.py.txt"]&&H(T["current:NativeGate.stage.py.txt"]).bytes===5290,"literal5290 stage");
ck(s.split('"original_stage_receipts": 3 * len(verified)').length-1===2&&s.includes('"original_stage_receipts": 12,\n        "received_original_requests": 1,'),"both per-module3 and batch12");
ck(s.includes("ORIGINAL_IDS = ((52323865770, 18063705293),)")&&!s.includes("52305013482")&&!s.includes("18053982265"),"only exact current original IDs");
ck(s.includes('report["reviewer"] != "Native117 /root/native117_retry"')&&s.includes('len(reviewers) == 2'),"two distinct non-author controls");
ck(s.includes('case["archive_latch"]["state"] == "UNREQUESTED0"')&&s.includes('case["original_terminal_latch"] == case["saved_parser_latch"] == "CLOSED_SPENT1"'),"latch guards");
ck(s.includes('raise RuntimeError("Anonymous original transfer failed; no retry")')&&s.includes('require(not OUT.exists()'),"no retry/retention mechanism");
ck(s.includes('method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits")'),"immutable-only API mutation");
ck(plan.schema==="p196-one-bundle-four-clock-repair-receiver-plan-v1"&&s.includes('"'+plan.schema+'"'),"actual plan/schema equality");
ck(co.report_schema==="p196-one-bundle-four-clock-repair-receiver-control-review-v1"&&s.includes('"'+co.report_schema+'"'),"actual report/schema equality");
ck(plan.batch_schema==="p196-verified-one-original-four-clock-repair-bundle-batch-v1"&&s.includes('"'+plan.batch_schema+'"'),"actual batch/schema equality");
ck(plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null),"unarmed activation fields");
ck(eq(plan.module_order,ca.providers.map(p=>p.module))&&plan.group_count===1&&plan.selected_module_count===4&&plan.full_endpoint_count===9&&plan.selected_member_count===31,"plan exact scope");
ck(eq(plan.cases,[{case_id:run,path:"cases/"+run+"/CASE.json",pin:H(T["current:cases/"+run+"/CASE.json"])}]),"complete CASE plan pin");
ck(plan.output_prefix===C.output_prefix&&plan.source_author==="Native117 /root/native117_retry","plan output/author");
ck(plan.workflow_path===".github/workflows/research-serotine95-receive-four-clock-repair.yml"&&eq(plan.workflow_pin,H(w)),"actual workflow path/pin");
ck(!w.includes("task42")&&w.includes(C.prefix+"/receive_originals.py")&&w.includes(C.prefix+"/validate_originals.py")&&w.includes("r95-receive-four-clock-repair-original"),"all workflow paths current");
ck(w.includes("contents: write")&&w.includes("actions: read")&&w.includes("persist-credentials: false")&&w.includes("fetch-depth: 0"),"literal workflow permissions");

ck(plan.original_download_limit===1&&plan.per_original_download_limit===1&&!plan.automatic_retry&&plan.forbidden_ref_mutation&&plan.native_processes===0&&plan.accepted_proof_replays===0,"single request data-only plan");
ck(!j("parent:workflows").some(x=>plan.forbidden_active_workflows.includes(x.path)),"current parent known workflows inactive");
for(const[path,pin]of Object.entries(plan.input_pins))ck(eq(H(T["current:"+path]),pin),"whole plan input "+path);
for(const[path,pin]of Object.entries(mf.files))ck(eq(H(T["current:"+path]),pin),"whole manifest role "+path);
ck(b.source_commit===C.core&&b.source_tree===C.core_tree&&b.source_parent===C.result_commit&&b.source_subtree===C.core_subtree,"actual source/parent/subtree");
ck(b.source_prefix===C.prefix&&b.status==="ACTUAL_SOURCE_BOUND_CURRENT_CONTROLS_PENDING"&&!b.ready_to_activate,"binding inactive");
ck(b.actual_additions===22&&b.actual_modifications===0&&b.actual_deletions===0,"22 additive source files");
ck(b.metadata_evidence.parent_prefix_absence.at(-1).entry===null,"actual parent prefix absent");
ck(b.metadata_evidence.actual_source_commit.parents.length===1&&b.metadata_evidence.actual_source_commit.parents[0].sha===C.result_commit,"actual sole source parent");
for(const f of b.files){ck(eq(H(T["current:"+f.path]),{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob}),"complete binding file "+f.path);const z=b.metadata_evidence.source_tree_listing.tree.find(x=>x.path===f.path);ck(z&&z.type==="blob"&&z.mode==="100644"&&z.size===f.bytes&&z.sha===f.git_blob,"actual Git leaf "+f.path);}
ck(bc.reviewed_source_commit===C.core&&bc.source_commit===C.core&&bc.source_tree===C.core_tree,"current bound control source");
ck(bc.report_schema===co.report_schema&&bc.two_distinct_non_author_reviewers_required&&!bc.ready_to_activate,"current non-author contract");
for(const[k,p]of[["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]])ck(eq(co[k],H(T["current:"+p]))&&eq(bc[k],co[k])&&eq(b[k],co[k]),"all current contract pins "+k);
for(const k of["original_log_requests","original_parser_invocations","archive_requests","opaque_body_reads","native_processes","accepted_proof_replays","ref_mutations","workflow_mutations"])ck(b[k]===0,"author zero "+k);
ck(a.prospective_import_provider_count===130&&a.old_module_count===126&&!a.selected_provider_append_performed&&!Object.hasOwn(a,"known_portable_pool_after_if_admitted"),"selected126→130 without global pool claim");
const oldReview=j("baseline:current_control");ck(oldReview.source_commit===C.baseline_core&&oldReview.status==="PASS"&&oldReview.reviewer!=="Native117 /root/native117_retry","prior non-author control attributed");
ck(oldReview.receiver_sha256===H(T["baseline:receive_originals.py"]).sha256&&oldReview.validator_sha256===H(T["baseline:validate_originals.py"]).sha256,"literal baseline control/program bindings");
ck(T["native:controller"].includes(T["current:NativeGate.stage.py.txt"]),"literal actual native stage in accepted controller");
ck(U.blocks(T["native:controller"]).record===st.original_record_function.text&&eq(H(st.original_record_function.text),st.original_record_function.pin),"literal original JSON producer");
const failures=R.filter(x=>!x.passed);return{schema:"p196-four-clock-repair-receiver-author-checks-v1",status:failures.length?"FAIL":"AUTHOR_SOURCE_PASS_CONTROLS_PENDING",checks_passed:R.length-failures.length,checks_failed:failures.length,checks:R,failures:failures.map(x=>x.name),qualification:"Pure current ordinary-source/metadata checks. No receiver, member validator, transcript parser, native checker, archive or accepted proof was executed.",original_requests:0,archive_requests:0,original_parser_invocations:0,native_processes:0,ref_mutations:0};
};
