function prefixClockFinalBindings(B,core,c,closure,publication){
 const H=eval(load("peer4_HSource")),G=eval(load("peer4_GSource")),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),checks=[];
 const check=(id,ok)=>checks.push({id,pass:!!ok}),val=id=>B[id].value;
 const rt=val("759a342ef1a57ebc83a6bc4f2453b71aad9ee7e4"),base=val("231a61d6fe8ad07bba05bbd83032af0114ffaf2a"),delta=val("b973a1c9a81039bede1c61b9f8d8890fcc9f7d4b");
 check("base.archive",base.archive_bytes===c.BASE_ZIP.bytes&&base.archive_sha256===c.BASE_ZIP.sha256);
 check("base.parts13",base.parts.length===13&&base.parts.reduce((a,x)=>a+x.bytes,0)===base.archive_bytes);
 for(const [i,p]of base.parts.entries()){const x=rt.inherited_bindings.find(x=>x.role==="base"&&x.path.endsWith("/"+p.path));check("base.part."+i,!!x&&x.bytes===p.bytes&&x.sha256===p.sha256&&p.index===i);}
 check("delta.archive",delta.original_member_bytes===c.DELTA_ZIP.bytes&&delta.original_member_sha256===c.DELTA_ZIP.sha256);
 check("delta.parts57",delta.parts.length===57&&delta.parts.reduce((a,x)=>a+x.bytes,0)===delta.original_member_bytes);
 let offset=0;for(const [i,p]of delta.parts.entries()){const x=rt.inherited_bindings.find(x=>x.path===p.path);check("delta.part."+i,!!x&&x.git_blob===p.git_blob_sha&&x.bytes===p.bytes&&x.sha256===p.sha256&&p.offset===offset);offset+=p.bytes;}
 const r=val("465929d999faebe01931b4ca1d3a54c60d921a82");
 check("receipt.pin",B["465929d999faebe01931b4ca1d3a54c60d921a82"].pin.sha256===c.ACCEPTED.intake_receipt_sha256);
 check("receipt.input",r.pairs===623&&r.modules_sha256===c.ACCEPTED.modules_sha256&&r.source_plan_sha256===c.ACCEPTED.source_plan_sha256);
 check("receipt.accepted_only_crop",r.accepted_target_count===1&&r.reused_existing_pair_count===622&&r.parent_master_status==="passed");
 check("receipt.exclusions",eq(r.unaccepted_objects_preserved_but_excluded,{}));
 check("receipt.byte_preservation",r.all_original_bytes_unchanged===true&&r.ancestor_extraction_required===false);
 check("receipt.zero_proof",r.compilers_invoked===0&&r.checkers_invoked===0&&r.graph_queries_invoked===0);
 check("receipt.parts_binding",eq(delta.pack_receipt_binding.original_accepted_input_observed,c.ACCEPTED));
 const wf=core.workflow.text,fn=n=>core.api.value.functions.find(x=>x.name===n).complete_current_body;
 for(const [name,fragment]of Object.entries({first_attempt:"assert os.environ['GITHUB_RUN_ATTEMPT']=='1'",event:"assert os.environ['GITHUB_EVENT_NAME']=='push'",job:"assert os.environ['GITHUB_JOB']=='two-primitive-source-prepare'",head:"assert head==os.environ['GITHUB_SHA']",pyopt:"PYTHONOPTIMIZE: '0'",readonly:"contents: read",no_cancel:"cancel-in-progress: false",control_auth:"assert hashlib.sha256(source.read_bytes()).hexdigest()==runner['sha256']",syntax:"ast.parse(source.read_text(encoding='utf-8')",receipt_upload:"id: receipt_archive",no_proof:"proof_actions=0,runtime_downloads=0,original_accepted_proofs_retried=False",no_acceptance:"new_targets_uncompiled=True,new_acceptance_claimed=False",final_restore:'test "$RESTORE_OUTCOME" = success',final_prepare:'test "$PREPARE_OUTCOME" = success',final_freeze:'test "$FREEZE_OUTCOME" = success',final_archive:'test "$ARCHIVE_OUTCOME" = success',final_receipt:'test "$RECEIPT_OUTCOME" = success'}))check("workflow.guard."+name,wf.includes(fragment));
 check("workflow.base",wf.includes("ref: "+c.BASE)&&!wf.includes("ref: "+c.SOURCE));
 check("workflow.timeouts",(wf.match(/1260s python3/g)??[]).length===3&&(wf.match(/timeout-minutes: 22/g)??[]).length===3);
 check("workflow.freeze_before_receipt",wf.indexOf("id: freeze")<wf.indexOf("id: archive")&&wf.indexOf("id: archive")<wf.indexOf("id: terminal")&&wf.indexOf("id: terminal")<wf.indexOf("id: receipt_archive"));
 check("guard.first_attempt",fn("first_attempt").includes('runs["total_count"] == len(runs["workflow_runs"]) == 1')&&fn("first_attempt").includes('current["head_sha"] == ctx["workflow_source_commit"]'));
 check("guard.original_restore_only",!fn("original_recovered").includes(".main(")&&!fn("restore").includes("intake.main"));
 check("guard.no_accepted_target_rebuild",fn("prepare").includes('need(not os.path.lexists(object_path)')&&fn("validate_primitive_plan").includes('not set(TARGET_ORDER) & set(accepted)'));
 check("guard.fresh_destinations",fn("prepare").includes('need(not os.path.lexists(destination)')&&fn("checked_staging").includes('"Duplicate or preexisting-source replacement"'));
 check("guard.zero_proof_maintenance",fn("source_maintenance").includes("building 0 module(s); auditing 0 project(s)")&&fn("source_maintenance").includes("[axioms] 0 endpoints checked"));
 check("guard.strict_tokens",fn("validate_primitive_plan").includes('sorry|admit|axiom|native_decide|implemented_by'));
 check("guard.current_source_inverse",fn("validate_primitive_plan").includes('forward == current_text and reverse == historical_text')&&fn("validate_primitive_plan").includes('before["definition"] == after["definition"]'));
 check("guard.original622_full_records",fn("validate_primitive_plan").includes('all(accepted.get(name) == record for name, record in original622.items())'));
 check("guard.optional_companions_absent",c.TARGET_ORDER.length===1&&!Object.keys(c.TARGET_BINDINGS).some(n=>/PhaseEleven|MarginThreeHeadThree|EarlyHeadThree/.test(n)));
 const mf=val("f12219400f7a774e611a68871e7b9b6f01d3ac03"),cs=val("695c60ee66d4d47f3fe7797f6a9d876a620d1fac");
 check("custody.candidate",cs.candidate.commit==="fbfb3eba295b495c941e011e16ef4501c9ed8eb0"&&cs.candidate.tree==="f24a3f523b6a1901cece5fbaf6f14a7af8822a46");
 check("custody.manifest",eq(cs.manifest,B["f12219400f7a774e611a68871e7b9b6f01d3ac03"].pin));
 check("custody.source_packet",eq(cs.source_packet,B["263ebe1b08c55ae95f740d11fcb3e07dd38bb782"].pin));
 check("custody.all67",cs.primary_payload_count===67&&cs.primary_payload_bytes===10320415&&cs.primary_payload_full_readbacks===67);
 check("custody.no_future_claim",cs.source_compiled===false&&cs.actual_source_commit===null&&cs.actual_source_tree===null&&cs.actual_source_bundle===null&&cs.native_result===null);
 check("custody.publication_parent",publication.parents.length===1&&publication.parents[0].sha===cs.candidate.commit);
 check("custody.publication7adds",closure.changes.length===7&&closure.changes.every(x=>x.old===null&&x.current.type==="blob"));
 const wanted=[...mf.payloads.filter(x=>x.placement==="DETACHED_EVIDENCE_CHILD").map(x=>({path:x.path,sha:x.git_blob})),{path:c.INPUT_CHECKPOINT+"/GIT_PAYLOAD_MANIFEST.json",sha:B["f12219400f7a774e611a68871e7b9b6f01d3ac03"].pin.git_blob},{path:c.INPUT_CHECKPOINT+"/GIT_CUSTODY.json",sha:B["695c60ee66d4d47f3fe7797f6a9d876a620d1fac"].pin.git_blob}];
 for(const x of wanted)check("custody.detached."+x.path,closure.changes.some(y=>y.path===x.path&&y.current.sha===x.sha));
 return{schema:"e8-prefix-clock-independent-final-bindings-v1",checks,check_count:checks.length,failures:checks.filter(x=>!x.pass)};
}
