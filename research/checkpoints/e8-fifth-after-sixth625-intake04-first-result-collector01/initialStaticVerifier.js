(function(X,G,parse,derive){
 const rows=[];const ck=(name,pass,detail=null)=>rows.push({name,pass:!!pass,detail});
 const J=r=>JSON.parse(X.bodies[r]),P=r=>X.pins[r],S=r=>X.bodies[r];
 for(const [role,pin] of Object.entries(X.pins)){const a=G.textPin(S(role));for(const k of ["git_blob","sha256","bytes"])ck("full ordinary "+role+" "+k,a[k]===pin[k]);}
 const C=J("currentConfig"),I=J("inverse"),A=J("API"),ct=J("contract"),B=J("largeBaselineHandoff"),bexec=J("largeExecutionAdmission"),T=J("terminal"),guard=J("producerGuard"),outer=J("producerOuter"),plan=J("appendPlan"),ns=J("namespace");
 const s=S("publisher"),w=S("workflow"),bs=S("largePublisher"),bw=S("largeWorkflow"),prod=S("producerWorkflow"),wr=S("producerWrapper"),pk=S("producerPacker");
 const R=derive({publisher:bs,workflow:bw},J("largeEditPlan"),G,parse);
 for(const r of ["publisher","workflow"])ck("complete derivation "+r,R[r]===S(r));
 ck("complete inverse representation",JSON.stringify(R.inverse)===JSON.stringify(I));
 ck("complete API representation",JSON.stringify(R.api)===JSON.stringify(A));
 ck("derivation check output",JSON.stringify(R.checks)===JSON.stringify(J("derivationChecks").checks));
 ck("all derivation checks pass",R.checks.every(x=>x.pass));ck("23 publisher groups",I.groups.filter(x=>x.target==="publisher").length===23);ck("6 workflow groups",I.groups.filter(x=>x.target==="workflow").length===6);
 for(const [which,source] of [["baseline",bs],["current",s]]){
  const unit=A[which];ck(which+" whole source API",JSON.stringify(unit)===JSON.stringify(parse(source,G)));
  for(const d of [...unit.top_level,...unit.nested]){
   ck(which+" "+d.name+" complete body span",source.slice(d.definition_start_utf16,d.definition_end_utf16)===d.definition);
   ck(which+" "+d.name+" full body pin",G.textPin(d.definition).git_blob===d.definition_pin.git_blob);
   ck(which+" "+d.name+" header span",source.slice(d.header_start_utf16,d.header_end_utf16)===d.header);
   ck(which+" "+d.name+" header colon",d.header.endsWith(":"));
  }
 }
 for(const c of A.comparisons){ck("header exact "+c.name,c.header_exact);if(!["inspect_packed_member","main"].includes(c.name))ck("unchanged callable "+c.name,c.definition_exact);}
 ck("nested streaming routines exact",A.unchanged_nested===5&&A.unchanged_complete_functions===12&&A.declaration_headers===15);
 ck("source family executed",bexec.collector.head===C.baseline.candidate&&bexec.collector.run===52287293880&&bexec.collector.job===161701869648&&bexec.collector.status==="SUCCESS");
 ck("baseline actual large-member handling",bexec.transport.bytes===316655631&&bexec.transport.part_count===76&&bexec.transport.inner_expansion===false);
 ck("baseline root adoption",bexec.collector.root_adoption.git_blob===C.baseline.root_adoption.git_blob);
 ck("baseline physical source",P("largePublisher").git_blob===B.publisher.git_blob&&P("largeWorkflow").git_blob===B.workflow_pin.git_blob);
 const globals={REPO:C.repository,BRANCH:C.branch,WORKFLOW:C.workflow_path,ORIGINAL_RUN:C.producer.run,ORIGINAL_JOB:C.producer.job,ORIGINAL_HEAD:C.producer.head,PREFIX:C.output_prefix,PACKED_ARTIFACT:C.selected_archives[1].id,PACKED_MEMBER:"packed/intake_delta_content.zip",PACK_RECEIPT_MEMBER:"packed/PACK_RECEIPT.json",INTAKE_PATH:plan.intake_path,INTAKE_SHA:plan.intake_sha256,INTAKE_STATUS:C.transport_contract.intake_status,INTAKE_PLAN_SHA:P("appendPlan").sha256,PACKER_SHA:P("producerPacker").sha256};
 for(const [k,v] of Object.entries(globals))ck("exact publisher global "+k,s.includes(k+" = "+JSON.stringify(v)));
 ck("two exact original artifacts",C.selected_archives.length===2&&guard.artifacts.artifacts.length===2);
 for(const a of C.selected_archives){const g=guard.artifacts.artifacts.find(z=>z.id===a.id);for(const [k,v]of Object.entries({size_in_bytes:a.bytes,digest:"sha256:"+a.sha256,name:a.name,expired:false}))ck("artifact "+a.id+" "+k,g?.[k]===v);ck("artifact run "+a.id,g?.workflow_run.id===C.producer.run);ck("artifact producer "+a.id,g?.workflow_run.head_sha===C.producer.head);ck("publisher original tuple "+a.id,s.includes(a.id+": ("+a.bytes+', "'+a.sha256+'", "'+a.label+'")'));}
 ck("explicit acquisition order",s.includes("for aid in (18088394529, 18091001353):"));
 ck("receipt first IDs",C.original_acquisition_order[0]===18088394529&&C.original_acquisition_order[1]===18091001353);
 ck("consumed ownlog state",guard.ownlog_status==="CONSUMED_FOREVER"&&P("savedProducerOwnlog").git_blob===guard.ownlog.git_blob);
 ck("unrequested original state",guard.originals_status==="UNREQUESTED_ROOT_EXCLUSIVE");
 for(const [k,v]of Object.entries({id:C.producer.run,head_sha:C.producer.head,head_branch:C.producer.branch,run_attempt:1,status:"completed",conclusion:"success"}))ck("terminal producer "+k,T.run[k]===v);
 ck("terminal exact sole job",T.jobs.length===1&&T.jobs[0].id===C.producer.job&&T.jobs[0].run_id===C.producer.run&&T.jobs[0].conclusion==="success"&&T.jobs[0].status==="completed");
 ck("producer original run status guarded",s.includes('original["conclusion"] == "success"')&&s.includes('jobs["jobs"][0]["conclusion"] == "success"'));
 ck("producer branch guarded",s.includes('original["head_branch"] == '+JSON.stringify(C.producer.branch)));
 ck("producer workflow guarded",s.includes('original["path"] == '+JSON.stringify(C.producer.workflow_path)));
 ck("producer receipt exact path",prod.includes(C.producer_receipt.runner_path));
 ck("producer retry exact",prod.includes("'original_fifth_native_retried':False")||prod.includes('"original_fifth_native_retried": False')||prod.includes("'original_fifth_native_retried': False"));
 ck("collector retry exact",s.includes('upload["original_fifth_native_retried"] is False')&&!s.includes("original_seam_native_retried"));
 ck("receipt status exact",prod.includes(C.producer_receipt.success_status)&&s.includes('upload["status"] == '+JSON.stringify(C.producer_receipt.success_status)));
 for(const f of ["RECONSTRUCT_OUTCOME","RESTORE_OUTCOME","INTAKE_OUTCOME","PACK_OUTCOME","ARCHIVE_OUTCOME","ACTUAL_ARTIFACT_ID","ACTUAL_ARTIFACT_DIGEST"])ck("receipt common field "+f,prod.includes(f)&&s.includes(f));
 ck("receipt zero proof/runtime guards",s.includes('upload["proof_actions"] == upload["runtime_downloads"] == 0'));
 for(const item of C.selected_primary_members)ck("selected primary source "+item,s.includes(JSON.stringify(item))||["packed/intake_delta_content.zip","packed/PACK_RECEIPT.json"].includes(item));
 ck("seven exact selected members",C.selected_primary_members.length===7&&JSON.stringify(C.selected_primary_members)===JSON.stringify(B.result_transport_contract.selected_members));
 ck("current exact output plan full SHA",P("appendPlan").sha256===outer.append_intake.plan.sha256&&P("appendPlan").bytes===outer.append_intake.plan.bytes);
 ck("current exact appender full SHA",P("producerAppender").sha256===plan.intake_sha256&&P("producerAppender").sha256===outer.append_intake.controller.sha256&&P("producerAppender").bytes===outer.append_intake.controller.bytes);
 ck("current exact packer full SHA",P("producerPacker").sha256===outer.helpers.result_content.sha256&&P("producerPacker").bytes===outer.helpers.result_content.bytes);
 for(const k of ["INTAKE_PATH","INTAKE_SHA","INTAKE_STATUS"])ck("packer contract "+k,pk.includes(k+" = "+JSON.stringify(globals[k])));
 ck("actual input and output remain distinct",C.input_context.accepted_parent.pairs===625&&C.input_context.original_native_input.pairs===624&&C.transport_contract.pairs===626);
 ck("exact parent descriptor",JSON.stringify(plan.common_parent)===JSON.stringify(outer.accepted_parent));
 ck("target fixed Fifth",plan.cohorts.length===1&&plan.cohorts[0].target_order.length===1&&plan.cohorts[0].target_order[0]===C.input_context.target);
 ck("626 receipt and dictionary counts",s.includes('accepted["pairs"] == 626')&&s.includes('len(modules) == 626')&&wr.includes('rec["pairs"] == len(modules) == 626'));
 ck("same appender status",wr.includes('INTAKE_STATUS = '+JSON.stringify(C.transport_contract.intake_status)));
 ck("master passed bound",s.includes('successor["original_master_status"] == "passed"')&&outer.expected_result.parent_master_status==="passed"&&wr.includes('c["plan"]["expected_result"]["parent_master_status"]'));
 ck("one packed member creation",pk.includes('delta = out / "intake_delta_content.zip"')&&pk.includes('with zipfile.ZipFile(delta, "x", compression=zipfile.ZIP_DEFLATED'));
 ck("one packed member upload",prod.includes("/packed/**")&&wr.includes('exact_archive(out / "intake_delta_content.zip"'));
 ck("ordinary saved log pack PASS",S("savedProducerOwnlog").includes('"status": "EXACT_SUCCESSOR_INTAKE_TRANSPORT_PASS"'));
 ck("actual new member size unknown",C.archive_size_qualification.largest_regular_member_bytes===null&&C.archive_size_qualification.expanded_bytes===null);
 const preserved=["PART = 4 * 1024**2","MAX_EXPANDED = 512 * 1024**2","MAX_MEMBER = 64 * 1024**2","resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))","resource.setrlimit(resource.RLIMIT_CPU, (600, 600))","signal.setitimer(signal.ITIMER_REAL, 1200)","assert 0 < len(infos) <= 10000","assert sum(i.file_size for i in infos) <= MAX_EXPANDED","assert info.file_size <= MAX_MEMBER",'assert receipt["original_receipts_rewritten"] is False','assert receipt["proof_or_intake_invocations"] == 0','assert intake["compilers_invoked"] == intake["checkers_invoked"] == intake["graph_queries_invoked"] == 0','assert successor["compiler_invocations"] == successor["checker_invocations"] == successor["query_invocations"] == 0','assert aid == 17892508186','if aid == 17892508186 and name == JOURNAL_MEMBER'];
 for(const t of preserved){if(t==='assert aid == 17892508186')continue;ck("unchanged guard "+t,bs.includes(t)&&s.includes(t));}
 for(const t of ["timeout-minutes: 30","timeout --signal=TERM --kill-after=30s 1260s","PYTHONOPTIMIZE: '0'","cancel-in-progress: false","actions/checkout@11d5960a326750d5838078e36cf38b85af677262","actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"])ck("workflow preserved "+t,bw.includes(t)&&w.includes(t));
 ck("workflow current literal bytes",w.includes("p.stat().st_size == "+P("publisher").bytes));
 ck("workflow current literal SHA",w.includes("hexdigest() == '"+P("publisher").sha256+"'"));
 ck("workflow publisher exact path",w.split(C.publisher_path).length-1===4);
 ck("raw archive flush precedes directory",s.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<s.indexOf("with zipfile.ZipFile(io.BytesIO(data))"));
 ck("directory preserved before size checks",s.indexOf('STATE.setdefault("archive_directories", []).append(directory); save()')<s.indexOf("assert sum(i.file_size for i in infos) <= MAX_EXPANDED"));
 ck("packed exception exact pair",s.includes("if aid == PACKED_ARTIFACT and name == PACKED_MEMBER:"));
 ck("legacy exception unreachable",!C.original_acquisition_order.includes(17892508186));
 ck("success not semantic admission",s.includes('"distinct_Fifth_on_Sixth625_successor626_semantic_admission_performed": False')&&C.actual626===null&&ct.semantic_admission.actual626===null);
 ck("no control writes beyond blobs/trees",s.includes('assert path in ("/git/blobs", "/git/trees")'));
 ck("explicit failure preservation",s.includes('FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY')&&s.includes('error_type=type(error).__name__'));
 ck("unselected historical small publisher",C.historical_small_baseline.selected===false&&C.historical_small_baseline.publisher_created===false);
 ck("fixed parent namespace",ns.fixed_parent.commit===C.fixed_parent.commit&&ns.fixed_parent.tree===C.fixed_parent.tree&&ns.branch_absent&&ns.checks.every(x=>x.absent));
 ck("zero forbidden author actions",C.original_or_log_requests===0&&C.opaque_body_reads===0&&C.LOCAL_reads===0&&C.compiler_checker_replay_calls===0&&C.ref_mutations===0);
 return{schema:"p196.e8.fifth-intake04-large-collector.static-checks.v1",checks:rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,Python_executed:false,accepted_proofs_replayed:0,derivation_reproduction_count:R.checks.length};
})