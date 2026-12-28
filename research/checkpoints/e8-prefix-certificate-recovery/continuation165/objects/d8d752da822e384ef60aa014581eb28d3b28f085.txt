(function verify(i,G){
 const checks=[];const ck=(label,ok,evidence=null)=>checks.push({label,pass:!!ok,evidence});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=s=>G.textPin(s);const p=i.texts.publisher,w=i.texts.workflow,bp=i.texts.baseline_publisher,bw=i.texts.baseline_workflow,C=i.contract,A=i.api;
 for(const[name,s]of Object.entries(i.texts)){for(const f of ["git_blob","sha256","bytes"])ck("full_text_identity."+name+"."+f,pin(s)[f]===i.pins[name][f]);}
 const regenerated=eval(i.generator_text)(i.derivation_input,G);
 ck("generator.publisher_complete",regenerated.publisher.text===p);ck("generator.workflow_complete",regenerated.workflow.text===w);ck("generator.inverse_complete",eq(regenerated.inverse,i.inverse));
 for(const[name,text,base,stages]of [["publisher",p,bp,i.inverse.publisher_groups],["workflow",w,bw,i.inverse.workflow_groups]]){
  let s=text;for(const st of [...stages].reverse()){ck(name+".inverse.after."+st.label,eq(pin(s),st.after_pin));ck(name+".inverse.count."+st.label,st.after_positions_utf16.length===st.count&&st.before_positions_utf16.length===st.count);
   for(let j=st.after_positions_utf16.length-1;j>=0;j--){const at=st.after_positions_utf16[j];ck(name+".inverse.region."+st.label+"."+j,s.slice(at,at+st.to.length)===st.to);s=s.slice(0,at)+st.from+s.slice(at+st.to.length);}
   ck(name+".inverse.before."+st.label,eq(pin(s),st.before_pin));}
  ck(name+".inverse.full_baseline",s===base);
 }
 ck("derivation.only_literal_substitution",i.inverse.method.includes("literal")&&i.inverse.method.includes("no semantic"));
 ck("groups.publisher21",i.inverse.publisher_groups.length===21);ck("groups.workflow6",i.inverse.workflow_groups.length===6);
 const declarations=[...A.complete_top_level_declarations,...A.complete_nested_declarations];
 ck("declarations.total15",declarations.length===15);
 for(const d of declarations){
  ck("decl.header_slice."+d.name,p.slice(d.start_utf16,d.header_end_utf16)===d.header);
  ck("decl.complete_slice."+d.name,p.slice(d.start_utf16,d.end_utf16)===d.text);
  ck("decl.header_containment."+d.name,d.start_utf16<d.header_end_utf16&&d.header_end_utf16<=d.end_utf16);
  ck("decl.single_line_header."+d.name,!d.header.includes("\n")&&p[d.header_end_utf16]==="\n");
  ck("decl.body_pin."+d.name,eq(pin(d.text),d.pin));ck("decl.header_pin."+d.name,eq(pin(d.header),d.header_pin));
  const q=d.baseline;ck("decl.old_slice."+d.name,bp.slice(q.start_utf16,q.end_utf16)===q.text);
  ck("decl.old_header."+d.name,bp.slice(q.start_utf16,q.header_end_utf16)===q.header);
  ck("decl.header_unchanged."+d.name,d.header===q.header&&d.header_unchanged);
  ck("decl.body_comparison."+d.name,d.body_unchanged===(d.text===q.text));
  if(!["inspect_packed_member","main"].includes(d.name))ck("decl.required_whole_unchanged."+d.name,d.body_unchanged);
 }
 ck("entrypoint.exact",A.entrypoint.current.text===A.entrypoint.baseline.text&&p.slice(A.entrypoint.current.start_utf16,A.entrypoint.current.end_utf16)===A.entrypoint.current.text);
 let loop=A.archive_loop.baseline.text;for(const [a,b]of [["18012261453","18041359473"],["18011861910","18042703440"],['"original_foundation_native_retried"','"original_seam_native_retried"']])loop=loop.split(a).join(b);
 ck("archive_loop.exact_after_only_fixed_bindings",loop===A.archive_loop.current.text);
 ck("archive_loop.current_full_slice",p.slice(A.archive_loop.current.start_utf16,A.archive_loop.current.end_utf16)===A.archive_loop.current.text);
 const md=JSON.parse(i.texts.producer_artifact_metadata),term=JSON.parse(i.texts.producer_terminal),out=JSON.parse(i.texts.producer_outer),rp=JSON.parse(i.texts.producer_result_plan),ad=JSON.parse(i.texts.baseline_admission);
 const expected=C.original_state;ck("exact_original_pair_only",md.artifacts.length===2&&new Set(md.artifacts.map(x=>x.id)).size===2);
 for(const role of ["receipt","data"]){const e=expected[role],a=md.artifacts.find(x=>x.id===e.id);ck("artifact.present."+role,!!a);if(a)for(const[k,value]of Object.entries({id:e.id,name:e.name,size_in_bytes:e.bytes,digest:"sha256:"+e.sha256,expired:false}))ck("artifact."+role+"."+k,a[k]===value);
  if(a){ck("artifact.run."+role,a.workflow_run.id===C.producer.run);ck("artifact.head."+role,a.workflow_run.head_sha===C.producer.head);ck("artifact.branch."+role,a.workflow_run.head_branch===C.producer.branch);}
  ck("artifact.root_only_unrequested."+role,e.state==="UNREQUESTED_ROOT_EXCLUSIVE");
 }
 for(const[k,value]of Object.entries({id:C.producer.run,head_sha:C.producer.head,head_branch:C.producer.branch,path:C.producer.workflow,run_attempt:1,status:"completed",conclusion:"success"}))ck("producer.run."+k,term.run[k]===value);
 for(const[k,value]of Object.entries({id:C.producer.job,run_id:C.producer.run,status:"completed",conclusion:"success"}))ck("producer.job."+k,term.job[k]===value);
 ck("producer.head_tree",term.run.head_commit.tree_id===C.producer.tree);
 ck("producer.ownlog_consumed",expected.ownlog_state==="CONSUMED_FOREVER");
 ck("producer.historical_intent_qualified",term.own_log_state==="UNREQUESTED"&&expected.terminal_intent_qualification.includes("superseded"));
 ck("baseline.actual_success",ad.collector.head===C.executed_baseline.head&&ad.collector.run===52203652701&&ad.collector.job===161431015670&&ad.collector.conclusion==="success");
 ck("baseline.code_identity",C.executed_baseline.publisher.git_blob==="f0bf4614ef13f2a0fbee758305e787f5b2027b11"&&C.executed_baseline.workflow.git_blob==="2bdae3f65e7202490f0a9e3bd1c9bc14e0c8949c");
 ck("baseline.root_genuine",ad.collector.root_genuine.git_blob===i.pins.baseline_root_genuine.git_blob);
 const constants={REPO:C.repository,BRANCH:C.branch,WORKFLOW:C.workflow,ORIGINAL_RUN:C.producer.run,ORIGINAL_JOB:C.producer.job,ORIGINAL_HEAD:C.producer.head,PREFIX:C.output_prefix,PACKED_ARTIFACT:expected.data.id,PACKER_SHA:i.pins.producer_output_transport.sha256,INTAKE_SHA:out.result_intake.controller_sha256,INTAKE_PLAN_SHA:i.pins.producer_result_plan.sha256};
 for(const[k,value]of Object.entries(constants)){const lit=typeof value==="number"?String(value):JSON.stringify(value);ck("constant."+k,p.includes("\n"+k+" = "+lit+"\n"));}
 ck("originals.expected_literal_receipt",p.includes(expected.receipt.id+": ("+expected.receipt.bytes+', "'+expected.receipt.sha256+'", "original_upload_receipt")'));
 ck("originals.expected_literal_data",p.includes(expected.data.id+": ("+expected.data.bytes+', "'+expected.data.sha256+'", "original_output")'));
 ck("receipt_first_exact_tuple",p.includes("for aid in (18041359473, 18042703440):")&&eq(expected.download_order,[18041359473,18042703440]));
 ck("receipt.data_binding",p.includes('upload["ACTUAL_ARTIFACT_ID"] == str(PACKED_ARTIFACT)')&&p.includes('EXPECTED[PACKED_ARTIFACT][1], "sha256:" + EXPECTED[PACKED_ARTIFACT][1]'));
 ck("receipt.status",p.includes('upload["status"] == "ORIGINAL_PREFIX_INTAKE_AND_TRANSPORT_PASS"'));
 ck("receipt.retry_field",p.includes('upload["original_seam_native_retried"] is False')&&i.texts.producer_workflow.includes("original_seam_native_retried=False"));
 ck("receipt.proof_zero",p.includes('upload["proof_actions"] == upload["runtime_downloads"] == 0'));
 ck("packed.pairs625",p.includes('accepted["pairs"] == 625')&&p.includes('intake["pairs"] == len(modules) == 625'));
 ck("packed.result_plan",rp.intake_sha256===out.result_intake.controller_sha256&&out.result_intake.plan.sha256===i.pins.producer_result_plan.sha256);
 ck("packed.output_transport",out.helpers.result_content.sha256===i.pins.producer_output_transport.sha256&&i.texts.producer_output_transport.includes('INTAKE_SHA = "'+rp.intake_sha256+'"'));
 ck("packed.original_master_failed",rp.transport_artifact.master_status==="failed"&&out.expected_result.parent_master_status==="failed"&&p.includes('successor["original_master_status"] == "failed"'));
 ck("packed.one_target625",rp.transport_artifact.accepted_pair_count===625&&rp.transport_artifact.baseline_pair_count===624&&rp.transport_artifact.accepted_target_order.length===1&&rp.transport_artifact.accepted_target_order[0]==="P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam");
 ck("packed.failed_heads_excluded",out.expected_result.excluded_target_order.includes("P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"));
 ck("packed.base_archive",eq(out.artifacts.base.archive,C.output.result_contract.base_archive)&&p.includes("BASE_ARCHIVE = "+JSON.stringify(out.artifacts.base.archive).replaceAll('":','": ').replaceAll(',"',', "')));
 ck("packed.base_manifest",p.includes('BASE_MANIFEST_SHA = "'+out.artifacts.base.manifest_sha256+'"'));
 const guards=[
 ['part4MiB','PART = 4 * 1024**2'],['expanded512MiB','MAX_EXPANDED = 512 * 1024**2'],['ordinary64MiB','MAX_MEMBER = 64 * 1024**2'],
 ['one_cpu','os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})'],['oneGiB','resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))'],['cpu600','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))'],['wall1200','signal.setitimer(signal.ITIMER_REAL, 1200)'],
 ['count10000','assert 0 < len(infos) <= 10000'],['expanded_guard','assert sum(i.file_size for i in infos) <= MAX_EXPANDED'],['ordinary_guard','assert info.file_size <= MAX_MEMBER'],
 ['fresh_directory','assert not out.exists()'],['attempt1','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"'],['python_no_opt','if not __debug__: raise RuntimeError("Python optimization is forbidden")'],
 ['single_run','assert prior["total_count"] == len(prior["workflow_runs"]) == 1'],['no_credential_redirect','if redirect and err.code == 302:'],
 ['https_redirect','assert p.scheme == "https" and p.hostname and not p.username and not p.password'],['post_only_blobs_trees','assert path in ("/git/blobs", "/git/trees")'],
 ['api_body8MiB','assert len(data) <= 8 * 1024**2'],['encrypted_rejected','not info.flag_bits & 1'],['path_escape_rejected','not rel.is_absolute() and ".." not in rel.parts and "." not in rel.parts'],
 ['duplicate_members','assert len(by_name) == len(infos)'],['duplicate_paths','assert path.startswith(PREFIX + "/") and path not in seen_paths'],
 ['regular_modes','kind in (0, stat.S_IFREG, stat.S_IFDIR)'],['fixed_packed_only','assert aid == PACKED_ARTIFACT and info.filename == PACKED_MEMBER'],
 ['packed_complete_sha','assert offset == info.file_size and digest.hexdigest() == binding["sha256"]'],['pack_not_recompressed','"inner_archive_expanded": False, "recompression": False'],
 ['no_semantic_admission','"original625_semantic_acceptance_claimed": False'],['fixed_journal_inert','assert aid == 17892508186 and aid == PACKED_ARTIFACT'],
 ['all_raw_bytes','all_original_archive_bytes_preserved=True, selected_member_publication_complete=True'],
 ['no_commits_refs','"commit_writes": 0, "ref_writes": 0'],['no_proof_or_helper','"proof_calls": 0, "intake_calls": 0, "source_helper_calls": 0'],
 ['ordinary_utf8_limit','text is not None and len(data) <= 800000'],['batch_limit','pending_bytes >= 1000000 or len(pending) >= 150']
 ];
 for(const[name,literal]of guards)ck("guard."+name,p.includes(literal)&&bp.includes(literal.replace("original625_semantic","original624_semantic")));
 ck("raw_archive_flush_before_member_inspection",p.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<p.indexOf("with zipfile.ZipFile(io.BytesIO(data)) as z:"));
 ck("no_added_program_execution",!/subprocess|os\.system|exec\(/.test(p));
 ck("historical_journal_unreachable",![expected.receipt.id,expected.data.id].includes(17892508186));
 for(const lit of ["timeout-minutes: 30","timeout-minutes: 22","timeout --signal=TERM --kill-after=30s 1260s","persist-credentials: false","fetch-depth: 1","cancel-in-progress: false","if: always()","PYTHONOPTIMIZE: '0'"])ck("workflow.guard."+lit,w.includes(lit)&&bw.includes(lit));
 ck("workflow.pin_bytes",w.includes("p.stat().st_size == "+i.pins.publisher.bytes));ck("workflow.pin_sha256",w.includes("== '"+i.pins.publisher.sha256+"'"));
 ck("workflow.only_runtime_leaf",w.includes("/"+C.control_directory+"/publish_original_artifacts.py")&&!w.includes("hosted_prefix_intake.py"));
 ck("workflow.receipt_false",w.includes("r['distinct_Seam_on_LEFT624_successor625_semantic_admission_performed'] is False"));
 ck("workflow.no_proof_calls",w.includes("r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0"));
 const B=i.authority_binding,nodes=new Map(B.complete_nodes.map(t=>[t.sha,t]));
 for(const t of B.complete_nodes){ck("authority.tree_complete."+t.sha,!t.truncated&&Array.isArray(t.tree));ck("authority.tree_canonical."+t.sha,G.treeHash(t.tree)===t.sha);}
 for(const b of B.bindings){let tree=b.tree;const seg=b.path.split("/");for(let j=0;j<seg.length;j++){const t=nodes.get(tree),e=t?.tree.find(x=>x.path===seg[j]);ck("authority.path."+b.name+"."+j,!!e);if(!e)break;if(j===seg.length-1)ck("authority.leaf."+b.name,e.sha===b.pin.git_blob&&e.size===b.pin.bytes&&e.mode==="100644"&&e.type==="blob");else tree=e.sha;}}
 ck("parent.root164",B.commits.parent.sha==="50bab2e4b78b37d913277e12d78b1562f6e4ec7f"&&B.commits.parent.tree.sha==="19cdd7f5aa922b6deb33ae5b1c98d9aefd1d68eb");
 ck("actual_successor_null",Object.values(C.actual_successor).every(x=>x===null));ck("author.no_actions",Object.values(C.actions).every(x=>x===0));
 const failed=checks.filter(x=>!x.pass);return{schema:"p196.e8-seam625-intake02-first-result-collector-static-checks.v1",status:failed.length?"FAIL":"PASS_STATIC_SOURCE_CONTROLS_ONLY",checks,summary:{pass:checks.length-failed.length,fail:failed.length,total:checks.length},actual_Seam625:null,originals_requested:0,runtime_invoked:0,ref_writes:0};
})
