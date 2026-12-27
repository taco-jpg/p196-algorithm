function verifyPrefixCollector(I,H,G){
const checks=[];const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
const ck=(name,pass,details)=>checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});
const pin=(a)=>({git_blob:a.git_blob,sha256:a.sha256,bytes:a.bytes});
const P=I.packet.json,A=I.api.json,V=I.inverse.json,C=I.contract.json,S=I.scope.json,T=I.source_template.json,D=I.source_descriptor.json,R=I.required.json,M=I.crop_map.json;
const old=I.baseline_publisher.text,cur=I.publisher.text,ow=I.baseline_workflow.text,wf=I.workflow.text;
for(const [name,a]of Object.entries(I))if(a&&a.text&&a.pin)ck("full-text-pin:"+name,eq(G.textPin(a.text),a.pin),a.pin);
function transform(label,before,after,groups,count,occurrences){
 ck(label+":group-count",groups.length===count);
 ck(label+":occurrence-count",groups.reduce((s,x)=>s+x.count,0)===occurrences);
 let s=before;
 for(const [n,g]of groups.entries()){const found=s.split(g.before).length-1;ck(label+":forward:"+n,found===g.count,{id:g.id,count:found});s=s.split(g.before).join(g.after);}
 ck(label+":forward-whole",s===after);
 s=after;
 for(const [n,g]of [...groups].reverse().entries()){const found=s.split(g.after).length-1;ck(label+":reverse:"+n,found===g.count,{id:g.id,count:found});s=s.split(g.after).join(g.before);}
 ck(label+":reverse-whole",s===before);
}
transform("publisher",old,cur,V.source_groups,8,11);transform("workflow",ow,wf,V.workflow_groups,5,14);
ck("api:selected-publisher",eq(pin(A.source),I.publisher.pin));
ck("api:selected-workflow",eq(pin(A.workflow),I.workflow.pin));
const defs=s=>[...s.matchAll(/^(?:class|def) ([A-Za-z_][A-Za-z0-9_]*)/gm)].map(m=>({name:m[1],start:m.index}));
const od=defs(old),nd=defs(cur);
ck("declarations:complete-order",eq(od.map(x=>x.name),nd.map(x=>x.name))&&eq(nd.map(x=>x.name),A.complete_top_level_declarations.map(x=>x.name))&&nd.length===9);
for(const [j,r]of A.complete_top_level_declarations.entries()){
 for(const [which,s,decls]of [["before",old,od],["after",cur,nd]]){
  const z=r[which],end=j+1<decls.length?decls[j+1].start:s.indexOf('if __name__ == "__main__":');
  ck("declaration:"+r.name+":"+which+":complete-range",z.start_utf16===decls[j].start&&(z.end_utf16===end||(j===decls.length-1&&z.end_utf16<end&&s.slice(z.end_utf16,end).trim()==="")));
  ck("declaration:"+r.name+":"+which+":exact-text",s.slice(z.start_utf16,z.end_utf16)===z.text);
  ck("declaration:"+r.name+":"+which+":pin",eq(G.textPin(z.text),z.pin));
 }
 ck("declaration:"+r.name+":unchanged-qualification",r.unchanged===(r.before.text===r.after.text)&&(r.name==="main"?!r.unchanged:r.unchanged));
}
ck("eight-generic-declarations",A.unchanged_generic_declaration_count===8&&A.complete_top_level_declarations.filter(x=>x.unchanged).length===8);
for(const r of A.complete_unchanged_nested_and_archive_regions){
 for(const [which,s]of [["before",old],["after",cur]]){const z=r[which];ck("region:"+r.name+":"+which+":text",s.slice(z.start_utf16,z.end_utf16)===z.text);ck("region:"+r.name+":"+which+":pin",eq(G.textPin(z.text),z.pin));}
 ck("region:"+r.name+":unchanged",r.unchanged===true&&r.before.text===r.after.text);
}
ck("inverse:main-complete",eq(V.complete_main_before_after,A.complete_top_level_declarations.find(x=>x.name==="main")));
const main=A.complete_top_level_declarations.find(x=>x.name==="main");
const mg=V.source_groups.filter(g=>main.before.text.includes(g.before));
ck("main:exactly-three-binding-occurrences",mg.reduce((s,g)=>s+main.before.text.split(g.before).length-1,0)===3);
let mm=main.before.text;for(const g of mg)mm=mm.split(g.before).join(g.after);ck("main:identity-only",mm===main.after.text);
const guards=[
['debug','if not __debug__: raise RuntimeError("Python optimization is forbidden")'],
['repository','assert os.environ["GITHUB_REPOSITORY"] == REPO'],
['branch','assert os.environ["GITHUB_REF_NAME"] == BRANCH'],
['first-attempt','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"'],
['push','assert os.environ["GITHUB_EVENT_NAME"] == "push"'],
['job','assert os.environ["GITHUB_JOB"] == "preserve"'],
['clean-output','assert not out.exists()'],
['one-run','assert prior["total_count"] == len(prior["workflow_runs"]) == 1'],
['own-run-head','assert current["head_sha"] == STATE["publisher_commit"]'],
['own-workflow','assert current["head_branch"] == BRANCH and current["path"] == WORKFLOW'],
['producer-head-attempt','assert original["head_sha"] == ORIGINAL_HEAD and original["run_attempt"] == 1'],
['producer-success','assert original["status"] == "completed" and original["conclusion"] == "success"'],
['single-producer-job','assert len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB'],
['producer-job-success','assert jobs["jobs"][0]["conclusion"] == "success"'],
['no-original-log-path','/actions/artifacts/'],
['write-allowlist','assert path in ("/git/blobs", "/git/trees")'],
['api-response','assert len(data) <= 8 * 1024**2'],
['download-size-id','assert a["id"] == aid and a["size_in_bytes"] == size and not a["expired"]'],
['download-digest','assert a["digest"] == "sha256:" + digest'],
['download-run','assert a["workflow_run"]["id"] == ORIGINAL_RUN'],
['download-head','assert a["workflow_run"]["head_sha"] == ORIGINAL_HEAD'],
['download-final-bytes','assert len(data) == size and sha(data) == digest'],
['sorted-originals','for aid in sorted(EXPECTED):'],
['raw-no-recompression','"recompression": False'],
['member-count','assert 0 < len(infos) <= 10000'],
['expanded-cap','assert sum(i.file_size for i in infos) <= MAX_EXPANDED'],
['regular-member-cap','assert kind != stat.S_IFDIR and 0 <= info.file_size <= MAX_MEMBER'],
['member-size','assert len(raw) == info.file_size'],
['safe-path','assert not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts'],
['mode-encryption','assert kind in (0, stat.S_IFREG, stat.S_IFDIR) and not info.flag_bits & 1'],
['unique-output','assert path.startswith(PREFIX + "/") and path not in seen_paths'],
['immutable-blob','assert response["sha"] == expected'],
['AS-cap','resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))'],
['CPU-cap','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))'],
['wall-cap','signal.setitimer(signal.ITIMER_REAL, 1200)'],
['affinity','os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})']
];
for(const[n,x]of guards)ck("publisher-guard:"+n,cur.includes(x));
ck("publisher:no-original-log-or-ref-or-commit-write",!cur.includes('"/logs"')&&!cur.includes('"/git/refs"')&&!cur.includes('"/git/commits", "POST"'));
ck("publisher:no-proof-intake-helper-execution",!/(?:subprocess|os\.system|\bexec\(|\beval\(|leanchecker|lake\s+env)/.test(cur));
ck("raw-archive-flush-before-parse",cur.indexOf('flush()\n            STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<cur.indexOf('with zipfile.ZipFile')&&cur.includes('flush()\n            STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"'));
ck("directory-flush-before-size-guard",cur.includes('flush()\n                STATE.setdefault("archive_directories", []).append(directory); save()\n                assert 0 < len(infos) <= 10000'));
ck("member-flush-is-inherited-final-or-threshold",cur.includes('if pending_bytes >= 1000000 or len(pending) >= 150: flush()')&&cur.includes('        flush()\n        STATE.update(status="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"'));
ck("workflow:publisher-bytes",wf.includes("assert p.stat().st_size == "+I.publisher.pin.bytes));
ck("workflow:publisher-sha",wf.includes(I.publisher.pin.sha256));
ck("workflow:compile-syntax-only",wf.includes("ast.parse")&&!wf.includes("py_compile")&&!wf.includes("lean "));
ck("workflow:runtime-one-leaf",P.runtime_checkout.paths.length===1&&wf.includes(P.runtime_checkout.paths[0])&&P.runtime_checkout.count===1);
ck("workflow:push-paths",wf.includes(P.branch)&&wf.includes(P.workflow_path)&&wf.includes(P.control_root+"/**"));
for(const[n,x]of [['job30','timeout-minutes: 30'],['step22','timeout-minutes: 22'],['wall1260','timeout --signal=TERM --kill-after=30s 1260s'],['always','if: always()'],['receipt','PUBLICATION_RECEIPT.json'],['missing-error','if-no-files-found: error'],['failure-final',"assert"],['noncone','sparse-checkout-cone-mode: false'],['no-credentials','persist-credentials: false']])ck("workflow:"+n,wf.includes(x));
for(const name of ["proof_calls","intake_calls","source_helper_calls","commit_writes","ref_writes"])ck("workflow:zero-"+name,wf.includes(name)&&cur.includes('"'+name+'": 0'));
const resources={cpu_affinity:1,address_space:1073741824,CPU_seconds:600,internal_wall_seconds:1200,shell_wall_seconds:1260,shell_kill_grace:30,job_minutes:30,publisher_step_minutes:22,archive_part_bytes:4194304,maximum_expanded_bytes:536870912,maximum_regular_member_bytes:67108864,maximum_member_count:10000,inline_member_threshold:800000,pending_bytes_threshold:1000000,pending_entry_threshold:150,HTTP_timeout_seconds:45,API_response_cap:8388608};
ck("resource-contract-exact",eq(resources,A.resource_contract));
const PM=I.producer_metadata.json,pr=P.producer;
ck("producer:saved-run-tuple",PM.run.id===pr.run&&PM.run.head_sha===pr.head&&PM.run.run_attempt===1&&PM.run.status==="completed"&&PM.run.conclusion==="success"&&PM.run.head_branch===pr.branch&&PM.run.path===pr.workflow);
ck("producer:single-saved-success-job",PM.jobs.jobs.length===1&&PM.jobs.jobs[0].id===pr.job&&PM.jobs.jobs[0].run_id===pr.run&&PM.jobs.jobs[0].conclusion==="success");
const ex=[...cur.matchAll(/^\s*(\d+): \((\d+), "([a-f0-9]{64})", "([^"]+)"\),$/gm)].map(m=>({id:+m[1],bytes:+m[2],sha256:m[3],role:m[4]}));
ck("selected:exactly-two-ids",ex.length===2&&eq(ex.map(x=>x.id).sort((a,b)=>a-b),[18002914529,18004361506]));
ck("selected:receipt-first",eq(P.download_order,[18002914529,18004361506])&&eq(A.acquisition_order,P.download_order)&&eq(C.download_order,P.download_order));
for(const x of P.selected_originals){const y=ex.find(y=>y.id===x.id),z=PM.artifacts.artifacts.find(z=>z.id===x.id);ck("selected:"+x.id+":literal",!!y&&y.bytes===x.bytes&&y.sha256===x.sha256&&y.role===x.role);ck("selected:"+x.id+":saved-metadata",!!z&&z.name===x.name&&z.size_in_bytes===x.bytes&&z.digest==="sha256:"+x.sha256&&!z.expired&&z.workflow_run.id===pr.run&&z.workflow_run.head_sha===pr.head);ck("selected:"+x.id+":root-reserved",x.status==="UNREQUESTED_ROOT_RESERVED");}
ck("source:single-standalone-target",S.target_count===1&&S.endpoint_count===1&&eq(S.endpoint_counts,[1])&&eq(S.target_order,T.target_order)&&D.targets.length===1&&eq(S.target,D.targets[0]));
ck("source:selected-bytes",eq(pin(S.exact_source),I.source.pin)&&S.target.git_blob===I.source.pin.git_blob&&T.modules[S.target.module].sha256===I.source.pin.sha256&&T.modules[S.target.module].bytes===I.source.pin.bytes);
ck("source:current-genuine",I.source_genuine.json.sources.some(x=>x.current.git_blob===I.source.pin.git_blob)&&I.source_genuine.json.failed_current_checks===0&&I.source_genuine.json.compiled===false);
ck("source:preparer-genuine-status",I.preparer_genuine.json.status.startsWith("PASS_"));
ck("source:complete-header-order",eq(A.public_types,P.public_types)&&eq(A.public_types,S.target.intended_types));
for(const z of A.public_types){ck("source:header:"+z.name,I.source.text.slice(z.start_utf16,z.end_utf16)===z.source_header&&eq(G.textPin(z.statement),z.statement_pin)&&z.statement===z.source_header);}
const names=Object.keys(R.records).sort(),st=T.prefix_clock_crop623_staging;
ck("scope:101-records",names.length===101&&R.count===101&&Object.keys(M).length===623);
ck("scope:complete-same-names",eq(names,S.target.required_project_dependency_names)&&eq(names,[...st.accepted_dependency_names].sort()));
for(const n of names)ck("record-exact:"+n,eq(R.records[n],M[n]));
const crop="P196.NeutralNineCap.EightBulkLeftBoundaryCropClock";
ck("scope:100-original-plus-Crop",R.original_record_count===100&&R.accepted_crop_count===1&&names.includes(crop)&&S.original_accepted_records===100&&S.accepted_Crop_records===1);
ck("scope:input-tuple",eq(R.input,A.exact_bound_input)&&eq(R.input,S.accepted_input.tuple)&&R.input.modules_sha256===I.crop_map.pin.sha256&&R.input.pairs===623);
ck("scope:no-pending-or-other-companions",S.pending_external_source_providers.length===0&&S.same_cohort_edges.length===0&&S.other_joint_normalization_sources_selected===false&&S.optional_companions_selected===false);
ck("scope:no-map-union-or-accepted-replay",S.no_map_union===true&&R.canonical_map_created===false&&S.accepted_dependency_recompile===false&&S.accepted_dependency_replay===false&&T.scope.accepted_sources_recompiled===false&&T.scope.accepted_sources_replayed===false);
ck("output:all-unknown",Object.values(P.actual_source).every(x=>x===null)&&Object.values(A.unknown_output_identity).every(x=>x===null)&&Object.values(S.actual_freeze).every(x=>x===null));
ck("output:no-semantic-admission",P.source_semantic_validation_by_collector===false&&P.post_collection_root_admission_required===true&&S.collector_does_not_validate_prepared_source_semantics===true&&P.native_result===null&&P.new_accepted_endpoints===0);
const B=I.baseline_success.json;
ck("baseline:actual-success",B.status==="IMMUTABLE_ORIGINAL_ARTIFACT_TREE_CREATED_NO_PROOF"&&B.publisher_commit===P.baseline.execution&&B.publisher_run===P.baseline.actual_run&&B.publisher_source_sha256===I.baseline_publisher.pin.sha256&&B.current_tree===B.output_tree);
ck("baseline:complete-publication-count",B.files.length===455&&B.commit_writes===0&&B.ref_writes===0&&B.proof_calls===0&&B.source_helper_calls===0);
ck("own-log:consumed-qualification",P.producer_log.status==="CONSUMED_FOREVER_NEVER_RETRY"&&A.log_guard.status===P.producer_log.status&&I.log_guard.json.after_call==="CONSUMED_OR_UNKNOWN_NEVER_RETRY");
return {schema:"p196.prefixclock-first-collector-independent-static-checks.v1",checks,check_count:checks.length,pass_count:checks.filter(x=>x.pass).length,fail_count:checks.filter(x=>!x.pass).length,failed:checks.filter(x=>!x.pass)};
}
