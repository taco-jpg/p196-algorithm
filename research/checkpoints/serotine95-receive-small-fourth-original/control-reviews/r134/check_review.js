function checkSmallFourthReceiver(I,B,H){
const checks=[],ck=(id,p)=>checks.push({id,pass:!!p});
const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),J=n=>JSON.parse(B[n]);
const js=x=>(JSON.stringify(sort(x),null,2)+"\n").replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
const pair=x=>({bytes:x.bytes,sha256:x.sha256}),pin=(n,p)=>eq(H(B[n]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
for(const[n,r]of Object.entries(I.references))ck("whole_reference:"+n,pin(n,r));
const D=J("CONTROL_DELTA.json"),F=J("FUNCTION_BINDINGS.json"),M=J("CURRENT_FILE_MANIFEST.json"),P=J("RECEIVE_PLAN.json"),K=J("REVIEW_CONTRACT.json"),A=J("INPUT_AUTHORITY.json"),C=J("cases/run-52201256345/CASE.json"),Q=C.providers[0],R=J("@formal_result"),V=J("@formal_acceptance"),S=J("@formal_scope"),U=J("@union118"),T=J("@types");
const code=B["receive_originals.py"],validator=B["validate_originals.py"],wf=B["workflow_candidate.yml.txt"];
ck("manifest_complete_nonself_files",Object.keys(M.files).every(n=>Object.hasOwn(B,n)&&pin(n,M.files[n]))&&M.self_excluded===true);
ck("literal_validator_whole",validator===B["@baseline_validator"]&&H(validator).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
for(const[n,logical]of [["receiver","receive_originals.py"],["workflow","workflow_candidate.yml.txt"]]){
 let t=B[n==="receiver"?"@baseline_receiver":"@baseline_workflow"];const old=t;
 ck(n+":baseline_pin",eq(H(t),D[n].baseline));
 for(const[x,r]of D[n].replacements.entries()){ck(n+":frame_count:"+x,t.split(r.before).length-1===r.count);t=t.split(r.before).join(r.after);}
 ck(n+":whole_forward",t===B[logical]&&eq(H(t),D[n].current));
 for(const r of [...D[n].replacements].reverse())t=t.split(r.after).join(r.before);
 ck(n+":whole_inverse",t===old);
}
const blocks=s=>{const m=[...s.matchAll(/^(?:def|class)\s+(\w+)\b/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,m[i+1]?.index??s.length)]));};
const x=blocks(code),y=blocks(B["@baseline_receiver"]);
ck("receiver26_blocks",Object.keys(x).length===26&&Object.keys(y).length===26);
for(const r of F.receiver_blocks)ck("whole_callable:"+r.name,eq(H(x[r.name]),r.current)&&eq(H(y[r.name]),r.baseline)&&(x[r.name]===y[r.name])===r.literal);
ck("exact22_literal_four_scoped_blocks",F.unchanged_receiver_blocks===22&&eq(Object.keys(x).filter(n=>x[n]!==y[n]),["review_gate","publish_group","publish_batch","main"]));
ck("all9_validator_blocks_literal",Object.keys(blocks(validator)).length===9&&eq(blocks(validator),blocks(B["@baseline_validator"])));
ck("source_core_identity",I.metadata.core.sha===I.source_commit&&I.metadata.core.tree.sha===I.source_tree);

ck("prepared_unarmed_six_fields",P.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
ck("one_group_one_provider_two_types_ten_members",P.group_count===1&&P.selected_module_count===1&&P.selected_member_count===10&&P.full_endpoint_count===2&&C.providers.length===1&&Q.endpoints.length===2);
ck("plan_input_pins",Object.entries(P.input_pins).every(([n,p])=>pin(n,p))&&eq(P.cases,[{case_id:C.case_id,path:"cases/run-52201256345/CASE.json",pin:H(B["cases/run-52201256345/CASE.json"])}]));
ck("plan_workflow_pin",eq(P.workflow_pin,H(wf)));
ck("current_author_exclusion",K.author==="Root95 /root"&&code.includes('report["reviewer"] != "Root95 /root"')&&code.includes('require(len(reviewers) == 2'));
ck("control_contract_programs_plan",eq(K.receiver_pin,H(code))&&eq(K.validator_pin,H(validator))&&eq(K.workflow_pin,H(wf))&&eq(K.prepared_plan_pin,H(B["RECEIVE_PLAN.json"])));
ck("report_schema_scope",K.report_schema==="p196-one-bundle-small-fourth-receiver-control-review-v1"&&K.report_directory===I.prefix+"/control-reviews/");
ck("exact_original_identity",eq(C.original,A.bundle_transport_receipt)&&C.original.run_id===52201256345&&C.original.job_id===161423333465&&C.original.run_attempt===1&&C.original.head==="ba5166e8ff3205dc76e1616bd8f25b666fd7ec85"&&C.original.artifact_id===18012741391);
ck("distinct_exact_zip_tar_pins",C.original.zip_bytes===11705337&&C.original.zip_sha256==="8b36da40ce6e1a0fe9f9939ebfe6e4df1886a087a41ec8c937ad44d2b8525d5d"&&C.original.tar_bytes===11763846&&C.original.tar_sha256==="81888fd38b44f992a944f22141e5b9622d1448e123b43fb9d8bbd26d830558ab");
ck("artifact_saved_metadata_identity",A.artifact_metadata.id===C.original.artifact_id&&A.artifact_metadata.size_in_bytes===C.original.zip_bytes&&A.artifact_metadata.digest==="sha256:"+C.original.zip_sha256&&A.artifact_metadata.workflow_run.id===C.original.run_id&&A.artifact_metadata.workflow_run.head_sha===C.original.head);
ck("original_terminal_parser_closed",C.original_terminal_latch==="CLOSED_SPENT1"&&C.saved_parser_latch==="CLOSED_SPENT1");
ck("root_archive_unrequested_once",C.archive_latch.owner==="Root95"&&C.archive_latch.state==="UNREQUESTED0"&&C.archive_latch.requests===0&&C.archive_latch.maximum_requests===1);
ck("current_documentary_custody_evidence",C.archive_latch.evidence.includes("178dc411")&&C.archive_latch.evidence.includes("f8d946")&&C.archive_latch.evidence.includes("18012741391")&&!C.archive_latch.evidence.includes("18006254316")&&!C.archive_latch.evidence.includes("c5ca3f07"));
const oldC=J("@old_case"),cor=J("DOCUMENTARY_CORRECTION.json"),inv=JSON.parse(JSON.stringify(C));
inv.archive_latch.evidence=cor.before;
ck("documentary_only_case_inverse",eq(inv,oldC)&&cor.after===C.archive_latch.evidence&&cor.before===oldC.archive_latch.evidence&&cor.identified_by==="R134 /root/verification_access");
ck("partial_acceptance_199_zero",R.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&R.checks_passed===199&&R.checks_failed===0&&R.accepted_module_count===1&&R.accepted_endpoint_count===2&&eq(R.identity,V.identity));
ck("full_partition_exact",eq(C.original_partition,R.partition)&&C.original_partition.accepted.length===1&&C.original_partition.failed.length===1&&C.original_partition.unattempted.length===4&&C.original_partition.incomplete_unaccepted.length===0&&!C.full_cohort_acceptance_present);
ck("accepted_module_record_literal",Q.module===V.module&&eq(Q.accepted_record,V.accepted_record)&&eq(C.original_accepted_records,[V.accepted_record]));
ck("accepted_original_identity",V.source_core===C.original_source_packet_commit&&Q.accepted_record.source_commit===C.original.head&&Q.accepted_record.original_source_packet_commit===C.original_source_packet_commit&&C.original_source_packet_commit==="62b716de0cb2a34fd2953bf919f39865e78bc366");
ck("frozen_original6_scope_literal",eq(C.original_scope,S)&&B["cases/run-52201256345/ORIGINAL_SCOPE.json"]===B["@formal_scope"]&&eq(C.original_scope_pin,H(B["@formal_scope"]))&&S.status==="FROZEN"&&S.targets.length===6&&S.old_module_count===118);
ck("full118_historical_map",U.provider_count===118&&U.providers.length===118&&Object.keys(C.expected_old_objects).length===118&&eq(C.expected_old_objects,Object.fromEntries(U.providers.map(r=>[r.module,pair(r.object)]))));
for(const d of Q.imports){const r=U.providers.find(x=>x.module===d);ck("direct_dependency:"+d,!!r&&eq(Q.direct_dependency_pins[d],{source:pair(r.source),object:pair(r.object)}));}
ck("exact_four_imports",Q.imports.length===4&&eq(B["@source_authority"].split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),Q.imports)&&eq(Object.keys(Q.direct_dependency_pins).sort(),[...Q.imports].sort()));
const src="cases/run-52201256345/sources/TwoFourteenFourteenSmallFourthIncoming.lean.txt",aud="cases/run-52201256345/audits/TwoFourteenFourteenSmallFourthIncoming.lean.txt";
ck("accepted_source_audit_exact",B[src]===B["@source_authority"]&&B[aud]===B["@audit_authority"]&&pin(src,Q.source)&&pin(aud,Q.audit)&&eq(Q.source_authority,A.source_origin)&&eq(Q.audit_authority,A.audit_origin));
ck("object_exact_measured_size_hash",eq(Q.object,Q.accepted_record.object)&&Q.object.bytes===10447616&&Q.object.sha256==="2035db4520cef13af4ad5301f907de6d6260dff47b794e8b8ce2abb61091181e");
ck("selected_type_maps_literal",eq(Q.full_type,V.full_type)&&eq(Q.full_type,T.modules.find(x=>x.module===Q.module))&&Object.values(Q.full_type.explicit_argument_counts).every(n=>n===9));
ck("null_standalone_authority",Q.accepted_key===null&&Q.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&Q.accepted_record.trace===null&&Q.accepted_record.canonical_replay_key===null&&Q.accepted_record.canonical_verifier_invoked===false&&Q.accepted_record.ledger_written===false);

const sourceMap=Object.fromEntries(S.targets.map(t=>[t.module,t.source_sha256]));
const before=Object.fromEntries(S.targets.map(t=>[t.module,null])),after={...before,[Q.module]:Q.object};
const depObjects=Object.fromEntries(Object.entries(Q.direct_dependency_pins).map(([n,r])=>[n,r.object]));
ck("three_saved_stage_records",Q.saved_stage_records.length===3&&V.saved_stage_records.length===3);
for(const kind of ["compile","replay","audit"]){
 const st=Q.saved_stage_records.find(x=>x.kind===kind),old=V.saved_stage_records.find(x=>x.kind===kind),receipt=Q.accepted_record.stage_receipts.find(x=>x.name==="01-"+kind);
 const om={...old};delete om.name;
 ck(kind+":marker_projection_only",eq(om,st)&&!Object.hasOwn(st,"name")&&old.name===receipt.name);
 ck(kind+":stored_receipt_sha",H(js(st)).sha256===receipt.sha256&&receipt.status==="PASS");
 ck(kind+":marker_name_hash_rejected",H(js({...st,name:receipt.name})).sha256!==receipt.sha256);
 ck(kind+":same_object_entire6_maps",eq(st.source_hashes_before,sourceMap)&&eq(st.source_hashes_after,sourceMap)&&eq(st.object_hashes_before,kind==="compile"?before:after)&&eq(st.object_hashes_after,after));
 ck(kind+":direct_dependencies_context",eq(st.direct_dependency_bindings,depObjects)&&st.dependency_context_sha256===C.dependency_context_sha256);
 ck(kind+":clean_pass",st.status==="PASS"&&st.returncode===0&&st.module===Q.module&&st.failure===null&&st.warning_seen===false&&st.timed_out===false&&st.interrupted===false);
 const path=Q.module.replaceAll(".","/"),runtime=C.runtime,lean=st.environment.LEAN_SYSROOT+"/bin/lean",checker=Q.accepted_record.checker.path;
 const command=kind==="compile"?[lean,...runtime.flags,"-o",path+".olean",path+".lean"]:kind==="replay"?[checker,"-v",Q.module]:[lean,...runtime.flags,"ImportedAudit1.lean"];
 ck(kind+":exact_official_command_resources",eq(st.command,command)&&st.cwd===runtime.context_path&&st.address_space_limit_bytes===8589934592&&st.cpu_affinity.length===1&&st.environment.LEAN_NUM_THREADS==="1"&&st.environment.KERNEL_REPLAY_JOBS==="1"&&st.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&st.environment.LEAN_PATH===runtime.context_path&&st.environment.LC_ALL==="C");
 ck(kind+":bounded_elapsed",["elapsed_seconds","aggregate_wall_seconds"].every(k=>Number.isFinite(st[k])&&st[k]>=0&&st[k]<=1200));
}
ck("producer_stage_literal",B["@producer"].includes(B["NativeGate.stage.py.txt"])&&H(B["NativeGate.stage.py.txt"]).git_blob==="c42ff67d89c91817eccde743721f1a97c8fcdb7d");
ck("producer_record_before_printed_name",B["@producer"].includes('json.dumps(value,indent=2,sort_keys=True)+"\\n"')&&B["NativeGate.stage.py.txt"].indexOf("record(")<B["NativeGate.stage.py.txt"].indexOf('{"name":name,**receipt}'));
ck("all_full_axioms_allowed",eq(Object.keys(Q.accepted_record.observed_axioms).sort(),[...Q.endpoints].sort())&&Object.values(Q.accepted_record.observed_axioms).every(a=>new Set(a).size===a.length&&a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
ck("exact_ten_member_names",Object.keys(C.shared_member_paths).length===3&&Object.keys(Q.member_paths).length===7&&new Set([...Object.values(C.shared_member_paths),...Object.values(Q.member_paths)]).size===10&&Q.original_target_index===1&&S.targets[0].module===Q.module&&["compile","replay","audit"].every(k=>Q.member_paths[k+"_receipt"]==="stages/01-"+k+".json"));
ck("measured_transport_caps",C.limits.max_zip_bytes===C.original.zip_bytes&&C.limits.max_tar_gzip_bytes===C.original.tar_bytes&&C.limits.max_zip_uncompressed_bytes===C.original.tar_bytes&&C.limits.max_object_bytes===Q.object.bytes&&C.limits.max_metadata_bytes===1048576&&C.limits.max_selected_total_bytes===Q.source.bytes+Q.object.bytes+Q.audit.bytes+7*1048576&&C.limits.max_total_uncompressed_bytes===134217728&&C.limits.max_zip_members===32&&C.limits.max_tar_members===4096);

ck("persist_before_single_zip_request",x.receive.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY"')<x.receive.indexOf('record_state()')&&x.receive.indexOf('record_state()')<x.receive.indexOf('/zip", original_redirect=True)')&&x.receive.split('/zip", original_redirect=True)').length-1===1&&x.receive.includes('STATE["original_download_requests"] <= 1'));
ck("no_fallback_retry",P.automatic_retry===false&&P.original_download_limit===1&&P.per_original_download_limit===1&&x.main.includes('not OUT.exists()')&&x.main.includes('"UNKNOWN_NO_RETRY"'));
ck("scoped_original_allowlist",code.includes("ORIGINAL_IDS = ((52201256345, 18012741391),)")&&!code.includes("52189351223")&&!code.includes("18006254316"));
ck("only_git_object_mutations",x.api.includes('(method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits"))')&&!code.includes('"git/refs')&&!code.includes('"PATCH"')&&!code.includes('"DELETE"'));
ck("no_log_endpoint_in_allowlist",!code.includes('"/logs"')&&code.includes('suffix in ORIGINAL_READS')&&code.includes('suffix in ORIGINAL_ZIPS'));
ck("anonymous_redirect_single_transfer",x.api.includes('allowed = host.endswith(".blob.core.windows.net") or host.endswith(".githubusercontent.com")')&&x.api.includes('parsed.scheme == "https"')&&x.api.includes('not parsed.username and not parsed.password')&&x.api.includes('anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})'));
ck("archive_safe_paths_and_caps",x.receive.includes("Only regular nonsparse tar members")&&x.receive.includes("Duplicate tar member")&&x.receive.includes("Special/encrypted ZIP member")&&x.receive.includes("Selected aggregate cap")&&x.relative.includes('".." not in path.parts')&&x.write_new.includes("Symlink destination"));
ck("exact_zip_tar_hash_before_validation",x.receive.indexOf('sha(raw) == original["zip_sha256"]')<x.receive.indexOf('zipfile.ZipFile')&&x.receive.indexOf('sha(tar_raw) == original["tar_sha256"]')<x.receive.indexOf('gzip.open')&&x.receive.indexOf('validator.validate_original_members(case, members)')>x.receive.indexOf('set(members) == set(wanted)'));
ck("validator_keeps_all_current_stored_records",validator.includes('stage == saved[0]')&&validator.includes('set(context["dependencies"]) == set(case["expected_old_objects"])')&&validator.includes('record == provider["accepted_record"] == accepted[module]'));
ck("publication_after_validation",x.main.indexOf('receive(case, validator)')<x.main.indexOf('publish_group(config, case, members, verified, work, parent)'));
ck("actual_git_member_custody",x.publish_files.includes('tree_lookup(base_tree, path, cache) is None')&&x.publish_files.includes('leaf["sha"] == pins(raw)["git_blob"]')&&x.publish_files.includes('[p["sha"] for p in actual["parents"]] == [parent]'));
ck("descriptor_v2_protocol_literal",x.publish_group.includes('"schema": "p196-verified-original-modules-receiving-v2"')&&x.publish_group.includes('"canonical_keys": {module: None for module in verified}')&&x.publish_group.includes('"received_original_requests": 1')&&x.publish_group.includes('"format": "immutable-git-members"')&&x.publish_group.includes('"commit": core["sha"]'));
ck("complete_batch_only_after_closed_group",x.publish_batch.includes('STATE["original_download_requests"] == 1')&&x.publish_batch.includes('"CLOSED_VERIFIED_PUBLISHED"')&&x.publish_batch.includes('"selected_member_count": 10')&&x.publish_batch.includes('"original_stage_receipts": 3'));
ck("workflow_limits_and_no_credentials_persistence",wf.includes("fetch-depth: 0")&&wf.includes("persist-credentials: false")&&wf.includes("ulimit -v 1048576")&&wf.includes("ulimit -t 180")&&wf.includes("timeout --signal=TERM --kill-after=10s 600")&&wf.includes("timeout-minutes: 12")&&wf.includes("if: always()"));
ck("forbidden_workflows_including_prior_receiver",P.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml")&&P.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-width-eleven.yml")&&eq(K.forbidden_active_workflows,P.forbidden_active_workflows));
ck("no_data_authority_promotion",P.native_processes===0&&P.accepted_proof_replays===0&&P.forbidden_ref_mutation===true&&Q.accepted_record.old_module_builds===0&&Q.accepted_record.old_module_replays===0&&Q.accepted_record.old_mathematical_credit===0);

const Z=J("@actual_binding"),AR=J("@author_receipt"),AU=J("@source_authorship");
ck("current_bound_source_actual",Z.reviewed_source_commit===I.source_commit&&Z.actual_source_tree===I.source_tree&&Z.sole_parent===I.metadata.core.parents[0].sha&&K.reviewed_source_commit===null);
ck("current_bound_code_and_plan",eq(Z.current_code,{receiver:H(code),validator:H(validator),workflow:H(wf),prepared_plan:H(B["RECEIVE_PLAN.json"])}));
ck("current_bound_core_contract",Z.core_contract_path===I.prefix+"/REVIEW_CONTRACT.json"&&eq(Z.core_contract_pin,H(B["REVIEW_CONTRACT.json"])));
ck("author_final_actual_lineage",I.metadata.author.parents.length===1&&I.metadata.author.parents[0].sha===I.source_commit&&I.metadata.final.parents.length===1&&I.metadata.final.parents[0].sha===I.metadata.author.sha&&I.metadata.final.sha===I.author_final);
ck("author_receipt_current_source",AR.source_commit===I.source_commit&&AR.source_tree===I.source_tree&&AR.author_commit===I.metadata.author.sha&&AR.current_author_checks_passed===88&&AR.current_author_checks_failed===0&&AR.returned_checks_passed===88&&AR.returned_checks_failed===0);
ck("authorship_disclosed_current_non_author",AU.author==="Root95 /root"&&AU.source_commit===I.source_commit&&AU.baseline_receiver_author==="native117_retry /root/native117_retry"&&AU.native_source_author.includes("R134"));
const oldP=J("@old_RECEIVE_PLAN.json"),oldK=J("@old_REVIEW_CONTRACT.json"),oldM=J("@old_CURRENT_FILE_MANIFEST.json");
const pi=JSON.parse(JSON.stringify(P));pi.input_pins["cases/run-52201256345/CASE.json"]=oldP.input_pins["cases/run-52201256345/CASE.json"];pi.cases[0].pin=oldP.cases[0].pin;
ck("only_dependent_plan_pin_updates",eq(pi,oldP));
const ki={...K,prepared_plan_pin:oldK.prepared_plan_pin};ck("only_dependent_contract_pin_update",eq(ki,oldK));
const mi=JSON.parse(JSON.stringify(M));delete mi.files["DOCUMENTARY_CORRECTION.json"];for(const n of ["cases/run-52201256345/CASE.json","RECEIVE_PLAN.json","REVIEW_CONTRACT.json"])mi.files[n]=oldM.files[n];
ck("only_manifest_current_pin_additions",eq(mi,oldM));
ck("actual_exact_four_mod_one_add",eq(I.metadata.correction_files.map(x=>[x.path.slice(I.prefix.length+1),x.status]),[["CURRENT_FILE_MANIFEST.json","modified"],["DOCUMENTARY_CORRECTION.json","added"],["RECEIVE_PLAN.json","modified"],["REVIEW_CONTRACT.json","modified"],["cases/run-52201256345/CASE.json","modified"]]));

return {checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
