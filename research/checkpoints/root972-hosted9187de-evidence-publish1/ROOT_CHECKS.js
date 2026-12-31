function(I,H){
 const checks=[],test=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const f=I.files,A=f.Controller.body,D=f.DonorController.body,P=JSON.parse(f.Plan.body),C=JSON.parse(f.Consumption.body),O=JSON.parse(f.Completion.body);
 for(const[k,v]of Object.entries(f))test("whole_input:"+k,H.pin(v.body).git_blob===v.pin.git_blob&&H.pin(v.body).bytes===v.pin.bytes&&H.pin(v.body).sha256===v.pin.sha256);
 const blocks=s=>{const ms=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.indexOf("\nif __name__",m.index))]));};
 const b=blocks(A),d=blocks(D);
 for(const name of ["need","serial","pin","request","api","file_at","read_blob","download","save_local","member_pin","exact_pin","validate_members","unique_suffix","bind_original","verified_original","publish_one","interrupted"])test("literal_original_function:"+name,b[name]===d[name]);
 test("helper_literal",A.includes(f.ObjectHelper.body));
 const helper=f.ObjectHelper.body;
 test("report_verified_before_read",helper.indexOf('bind_original(report_raw,original["expected_report"]')<helper.indexOf("report=json.loads(report_raw)"));
 test("object_fixed_git_anchor",helper.includes('"39543ed9fc613f379c04521c8d00ac2a9742b76a"')&&helper.includes('"bytes":190392'));
 test("object_unique_accepted",helper.includes('need(len(rows)==1')&&helper.includes('row["component_accepted"] is True'));
 test("object_SHA_not_invented",P.original.expected_object.sha256===null&&helper.includes('"sha256":row["sha256"]'));
 test("both_copies_strict",b.choose_and_bind.includes('if role in ("accepted_object","work_object")')&&b.choose_and_bind.includes('bind_original(raw,recovered_object_pin')&&b.choose_and_bind.includes('raw("accepted_object")==raw("work_object")'));
 test("compiled_object_join",b.choose_and_bind.includes('modules[0]["compiled_object"]'));
 test("prewrite_before_post",b.main.indexOf('PREWRITE_AUTHORIZED=True')<b.main.indexOf('publish_one(index)')&&b.main.indexOf('verified_original(original_raw,plan)')<b.main.indexOf('PREWRITE_AUTHORIZED=True'));
 test("fixed_original_run",P.original.run===52994080384&&P.original.job===164083689386&&P.original.head==="af23827d06b505390207e62b84325d116a34e4df");
 test("fixed_archive",P.original.artifact===18341807080&&P.original.archive_bytes===2927453&&P.original.archive_sha256==="b50e68bcc89111486eaa4a9ab9942266d03fa9383d74976944a8b5830de24831");
 test("report_exact",P.original.expected_report.git_blob==="11babc5ce327789de74c5f37d84bbd82e52f214b"&&P.original.expected_report.bytes===258410&&P.original.expected_report.sha256==="475b174d0d8981885dec9623dc01ef71d43e3d3c29cbbce21a37dd931117720d");
 test("actual_receipts",C.source==="9187de358d85e89f094769be886f58a236f07169"&&O.source===C.source&&O.status==="PASS_LOCAL_ALL_FOUR_GATES"&&O.accepted===true&&O.actual_stages===4&&O.started_stages===4&&O.provider_executions===0);
 test("whole_completion_pin",f.Completion.pin.git_blob==="ab349f24801f5350436cfd543c29301b58d1d7e1"&&f.Consumption.pin.git_blob==="8e7f0fd11085ff4b9af866bde0270fe236d393d8");
 test("14_roles_no_path_alias",P.selections.length===14&&new Set(P.selections.map(r=>r.role)).size===14&&new Set([...P.selections,...P.auxiliary_verification].map(r=>r.unique_component_suffix)).size===P.selections.length+P.auxiliary_verification.length);
 const stages=["compile","default_replay","imported_axiom_audit","full_literal_audit"];
 test("four_original_stages",eq(P.stages.map(s=>s.kind),stages));
 test("query_events",eq(P.stages.map(s=>s.expected_queries),[2,0,4,2]));
 for(const s of P.stages){const r=P.selections.find(x=>x.role==="stage_"+s.kind);test("stage_pin:"+s.kind,r.expected.git_blob===s.expected_log.git_blob&&r.expected.sha256===s.expected_log.sha256);}
 const w=P.write_policy;
 test("fixed_git_blob_endpoint",w.repository==="taco-jpg/p196-algorithm"&&w.method==="POST"&&w.endpoint==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"&&w.encoding==="base64");
 test("bounded_write_scope",w.maximum_original_roles===14&&w.maximum_post_attempts_including_manifest===15&&w.other_git_writes===0&&w.automatic_retry===false&&w.manifest_last===true&&w.whole_git_blob_readback_after_each_post===true);
 for(const k of ["other_git_writes","wrapper_artifact_download_requests","job_log_requests","compiler_calls","provider_calls","runtime_calls","test_calls","target_calls"])test("zero_extra_io:"+k,P.io_policy[k]===0);
 test("one_archive_only",P.io_policy.original_artifact_download_requests===1);
 test("source_context_bound",b.choose_and_bind.includes('len(ready["restored_accepted_objects"])==26')&&b.choose_and_bind.includes('len(ready["context_files"])==55')&&b.choose_and_bind.includes('[2,4,2]'));
 test("original_preflight_transcripts",b.choose_and_bind.includes('("original_preflight_process","original_preflight_stderr",14)')&&b.choose_and_bind.includes('("clock_preflight_process","clock_preflight_stderr",8)'));
 test("sole_activation_parent",b.guard.includes('len(diff["files"])==1')&&b.guard.includes('event["before"]==parent')&&b.guard.includes('diff["files"][0]["status"]=="added"'));
 return {schema:"p196.clock9187-publisher-root-distinct-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_METADATA_ONLY":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_calls:0,artifact_calls:0,qualification:"Metadata/source review only; full custody belongs to actual publisher."};
}