function checkCore1ControlPeer() {
 const H=eval("("+load("semantic_hashing_source")+")")();
 const clone=x=>JSON.parse(JSON.stringify(x));
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const val=k=>load(k).value||JSON.parse(load(k).text),checks=[];
 const ck=(id,ok,detail)=>{checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(id);};
 const C=load("semantic_core1_control_peer_gate_controller_py"),B=load("semantic_core1_control_peer_reference_BASE_CONTROLLER_py");
 const inv=val("semantic_core1_control_peer_inverses_CONTROLLER_json"),ct=val("semantic_core1_control_peer_inverses_CONTROLS_json");
 const cfgA=load("semantic_core1_control_peer_gate_INPUTS_template_json"),cfg=val("semantic_core1_control_peer_gate_INPUTS_template_json");
 const oldCfgA=load("semantic_core1_control_peer_reference_BASE_INPUTS_json"),oldCfg=val("semantic_core1_control_peer_reference_BASE_INPUTS_json");
 const wf=load("semantic_core1_control_peer_WORKFLOW_template_yml"),oldWf=load("semantic_core1_control_peer_reference_BASE_WORKFLOW_yml");
 const parser=load("semantic_core1_control_peer_intake_parse_js"),baseParser=load("semantic_core1_control_peer_base_parser"),pi=val("semantic_core1_control_peer_intake_INVERSE_json");
 const contract=val("semantic_core1_contract"),rest=val("semantic_core1_restoration_artifact"),api=val("semantic_core1_recent_api"),history=val("semantic_core1_history");
 const rootPeer=val("semantic_core1_control_peer_reference_BASE_ROOT_REVIEW_json");
 for(const [k,a] of Object.entries({controller:C,base_controller:B,inputs:cfgA,base_inputs:oldCfgA,workflow:wf,base_workflow:oldWf,parser,base_parser:baseParser})){
  ck("byte_pin."+k,same(H.pin(a.text),a.pin));
 }
 ck("baseline.closed_root_peer",same(rootPeer.controller,B.pin)&&rootPeer.status==="CLOSED_SOURCE_CONTROL_PEER_HOSTED_AST_AND38_REQUIRED");
 const apply=(text,ops,reverse,label)=>{
  let out=text;const ordered=reverse?[...ops].reverse():ops;
  for(let j=0;j<ordered.length;j++){
   const op=ordered[j],from=reverse?op.after:op.before,to=reverse?op.before:op.after;
   const count=out.split(from).length-1;ck(label+".occurrences."+op.label,count===op.occurrences,{count});
   out=op.all?out.split(from).join(to):out.replace(from,to);
  }return out;
 };
 ck("controller17.forward",apply(B.text,inv.operations,false,"controller.forward")===C.text);
 ck("controller17.reverse",apply(C.text,inv.operations,true,"controller.reverse")===B.text);
 ck("controller17.pins",same(inv.baseline,B.pin)&&same(inv.current,C.pin)&&inv.operations.length===17);
 const split=src=>{
  const starts=[...src.matchAll(/^(def|class) ([A-Za-z0-9_]+)[(:]/gm)].map(m=>({kind:m[1],name:m[2],start:m.index}));
  return starts.map((r,i)=>{let end=i+1<starts.length?starts[i+1].start:src.indexOf("\nif __name__",r.start);if(end<0)end=src.length;
   const full=src.slice(r.start,end),n=full.indexOf(":\n")+2;
   return {...r,end,full,signature:full.slice(0,n),body:full.slice(n),pin:H.pin(full),start_byte:H.utf8(src.slice(0,r.start)).length,end_byte:H.utf8(src.slice(0,end)).length};
  });
 };
 const before=split(B.text),after=split(C.text),blocks=[];
 ck("blocks39.counts",before.length===39&&after.length===39);
 ck("blocks39.names",same(before.map(r=>r.name),after.map(r=>r.name)));
 let unchanged=0,changed=0;
 for(const a of after){
  const b=before.find(r=>r.name===a.name),equal=a.full===b.full,expected=(equal?inv.complete_blocks.unchanged:inv.complete_blocks.changed).find(r=>r.name===a.name);
  ck("block.claim."+a.name,!!expected);
  ck("block.before_pin."+a.name,same(b.pin,expected.before));
  ck("block.after_pin."+a.name,same(a.pin,expected.after));
  ck("block.reconstruct."+a.name,a.signature+a.body===a.full&&b.signature+b.body===b.full);
  if(equal)unchanged++;else{
   changed++;ck("block.complete_before."+a.name,expected.before_text===b.full);ck("block.complete_after."+a.name,expected.after_text===a.full);
  }
  blocks.push({name:a.name,kind:a.kind,unchanged:equal,before:{source:B.pin,start_byte:b.start_byte,end_byte:b.end_byte,full:b.full,signature:b.signature,body:b.body,pin:b.pin},after:{source:C.pin,start_byte:a.start_byte,end_byte:a.end_byte,full:a.full,signature:a.signature,body:a.body,pin:a.pin}});
 }
 ck("blocks33unchanged6changed",unchanged===33&&changed===6);
 const G=n=>after.find(r=>r.name===n).full;
 const requiredUnchanged=["bounded_gzip","decode_object","copy_original","audit_axioms","prepare_shared_import_root","authenticate_qualified_forward","authenticate_reused_official","authenticate_current_official","authenticate_std2_original","authenticate_forest_originals","run_process","download_toolchain","restore_foundation","validate_activation"];
 for(const n of requiredUnchanged)ck("inherited_complete_runtime."+n,blocks.find(r=>r.name===n).unchanged);
 let cfgForward=clone(oldCfg);
 for(const op of ct.input_operations){ck("inputs.forward.before."+op.key,same(cfgForward[op.key],op.before));cfgForward[op.key]=clone(op.after);}
 ck("inputs30.forward_exact",JSON.stringify(cfgForward,null,2)+"\n"===cfgA.text);
 let cfgBackward=clone(cfg);
 for(const op of [...ct.input_operations].reverse()){ck("inputs.reverse.after."+op.key,same(cfgBackward[op.key],op.after));cfgBackward[op.key]=clone(op.before);}
 ck("inputs30.reverse_exact",JSON.stringify(cfgBackward,null,2)+"\n"===oldCfgA.text);
 ck("workflow8.forward",apply(oldWf.text,ct.workflow_operations,false,"workflow.forward")===wf.text);
 ck("workflow8.reverse",apply(wf.text,ct.workflow_operations,true,"workflow.reverse")===oldWf.text);
 ck("controls_counts_and_pins",ct.input_operations.length===30&&ct.workflow_operations.length===8&&same(ct.inputs_before,oldCfgA.pin)&&same(ct.inputs_after,cfgA.pin)&&same(ct.workflow_before,oldWf.pin)&&same(ct.workflow_after,wf.pin));
 ck("parser.exact110insert",parser.text===baseParser.text.replace(pi.insertion.after,pi.insertion.after+pi.insertion.text)&&H.utf8(pi.insertion.text).length===110);
 ck("parser.wholeinverse",parser.text.replace(pi.insertion.text,"")===baseParser.text);
 ck("parser.pins",same(pi.baseline,baseParser.pin)&&same(pi.current,parser.pin));
 const protocols=[...parser.text.matchAll(/^    ([a-z0-9_]+): \{prefix:/gm)].map(m=>m[1]),oldProtocols=[...baseParser.text.matchAll(/^    ([a-z0-9_]+): \{prefix:/gm)].map(m=>m[1]);
 ck("parser16families15preserved",protocols.length===16&&same(protocols.slice(1),oldProtocols)&&protocols[0]==="code1_head_core");
 for(const x of ["RETAINED_BEGIN_BASE64=","RETAINED_PART_BASE64=","RETAINED_END_BASE64="])ck("parser.emitter."+x,G("emit_retained_text").includes('"P196_CODE1_HEAD_CORE_'+x+'"'));
 ck("parser.result_marker",G("main").includes('"P196_CODE1_HEAD_CORE_SOURCE_RESULT_BASE64="'));
 ck("parser.schema",G("emit_retained_text").includes('"p196-code1-head-core-retained-text-parts-v1"')&&pi.insertion.text.includes('schema: "p196-code1-head-core-retained-text-parts-v1"'));
 ck("config.inert",cfg.ready===false&&cfg.source_stage_commit===null&&cfg.source_stage_tree===null&&cfg.tests===null&&cfg.restoration===null&&cfg.controller_review===null);
 ck("config.controller_pin",same(cfg.controller,C.pin));
 ck("config.fixed36",cfg.required_synthetic_tests===36&&cfg.import_layout_verification.synthetic_fixture_requirement===36&&rest.required_synthetic_cases===36);
 ck("config.fixed_scope",same(cfg.scope,contract.scope)&&same(cfg.scope,rest.scope));
 ck("config.base_CP191",cfg.source_checkpoint==="c07b1e33ed6fcb543f3af6f0a4ea6f75c2ebbcbb"&&cfg.source_checkpoint_role==="BASE_ONLY");
 ck("config.runtime_limits_unchanged",same(cfg.limits,oldCfg.limits)&&same(cfg.toolchain,oldCfg.toolchain)&&same(cfg.actions,oldCfg.actions));
 ck("config.currentselectors_empty",same(cfg.selected_official_modules,[])&&same(rest.selected_official_modules,[])&&same(rest.selected_std2_modules,[]));
 ck("config.api_history_pins",same(cfg.recent_originals_api,load("semantic_core1_recent_api").pin)&&same(cfg.subject_history,load("semantic_core1_history").pin));
 ck("config.staged12exact",Object.keys(cfg.staged_metadata_bindings).length===12&&same(cfg.staged_metadata_bindings,{...api.metadata_bindings,"RECENT_ORIGINALS_API.json":load("semantic_core1_recent_api").pin,"SUBJECT_HISTORY.json":load("semantic_core1_history").pin}));
 for(const [name,pin]of Object.entries(api.metadata_bindings))ck("config.staged."+name,same(cfg.staged_metadata_bindings[name],pin));
 ck("config.staged_API",same(cfg.staged_metadata_bindings["RECENT_ORIGINALS_API.json"],load("semantic_core1_recent_api").pin));
 ck("config.staged_history",same(cfg.staged_metadata_bindings["SUBJECT_HISTORY.json"],load("semantic_core1_history").pin));
 ck("workflow.digest",wf.text.includes("P196_INPUTS_SHA256: "+cfgA.pin.sha256));
 for(const [id,token]of [["attempt1",'os.environ["GITHUB_RUN_ATTEMPT"] != "1"'],["ready",'cfg["ready"] is not True'],["fixed36",'cfg["required_synthetic_tests"] != 36'],["contents_read","  contents: read"],["fixture120","--kill-after=5s 120s"],["fixture2GiB","2147483648"],["controller185m","--kill-after=15s 185m"],["tee_status",'controller_pipeline=("${PIPESTATUS[@]}")'],["upload_always","if: always()"],["unbuffered","185m python3 -u"]])ck("workflow.guard."+id,wf.text.includes(token));
 ck("workflow.preinstall_fixture_order",wf.text.indexOf("Verify frozen files and run 36")<wf.text.indexOf("Restore55 exact original imports"));
 const main=G("main"),native=G("authenticate_native33_originals"),recent=G("authenticate_recent_originals"),hist=G("authenticate_subject_history");
 ck("main.no_unused_authenticator_calls",!main.includes("authenticate_std2_original(")&&!main.includes("authenticate_forest_originals("));
 ck("main.auth_before_restore",main.indexOf('result["authenticated_recent_originals"] = authenticate_recent_originals')<main.indexOf("restore_foundation("));
 ck("main.metadata_pin_before_parse",main.indexOf('verify_bytes(recent_api_raw, RECENT_API_PIN')<main.indexOf("recent_api = strict_json"));
 ck("main.metadata_files_before_auth",main.indexOf("verify_bytes(metadata_raw, expected")<main.indexOf('result["authenticated_recent_originals"] = authenticate_recent_originals'));
 ck("main.raw_before_copy",main.indexOf("original = decode_object(")<main.indexOf("copy_original(original,"));
 ck("main.selected_mark_after_copy",main.indexOf("copy_original(original,")<main.indexOf('recent["raw_verification_completed"] = True'));
 ck("main.all_raw_before_compile",main.indexOf('"both selected Native33 raw original identities verified"')<main.indexOf("process = run_process("));
 ck("main.fixed_one_success",main.includes('"CODE1_HEAD_CORE_OFFICIAL_VERIFICATION_PASS" if len(passed) == 1')&&main.includes('"official_subjects": 1'));
 ck("main.raw_before_axiom_audit",main.indexOf('shutil.copyfile(object_path, retained_object)')<main.indexOf('audit = audit_axioms('));
 ck("main.chmod_before_success",main.indexOf('object_path.chmod(0o444)')<main.indexOf('row.update(status="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"'));
 ck("main.interrupt_and_rejection",main.includes('str(error).startswith("controller interrupted by signal ")')&&main.includes("passed.discard(module)")&&main.includes('row.update(status="OFFICIAL_AXIOM_OUTPUT_REJECTED"'));
 ck("main.no_195_adoption",main.includes('result["native195_raw_objects_adopted"] = 0'));
 ck("main.completed_lower_bound",main.includes('result["native_invocations_count_is_lower_bound"] = bool(result["started_without_final_process_record"])'));
 ck("history.no_prior_failure",hist.includes('"EXPLICIT_ONE_FIRST_INVOCATION_NO_OBSERVED_FAILURE_CLAIM"')&&hist.includes('saved["original_failure_claimed"] is False'));
 ck("history.disjoint_all33and55",hist.includes('not prior_modules.intersection(dict(SUBJECTS))')&&hist.includes('not originals.intersection(dict(SUBJECTS))'));
 ck("scope_exact",G("validate_scope").includes('len(originals) == 5 and len(foundation) == 50')&&G("validate_scope").includes('len(reached) == 56'));
 const M={};for(const d of load("semantic_core1_metadata_keys")){const a=load(d.key);ck("metadata.pin."+d.name,same(a.pin,api.metadata_bindings[d.name])&&same(H.pin(a.text),a.pin));M[d.name]=a.value||JSON.parse(a.text);}
 ck("metadata10",Object.keys(M).length===10&&Object.keys(api.metadata_bindings).length===10);
 ck("api.selected2",same(api.selected_modules,["P196.W20ScalarT240.ActualPackedCarryGates","P196.W20ScalarT240.PersistentThirdColumnSupport"])&&api.original_objects.length===2);
 ck("api.singlebatch",same(Object.keys(api.batches),["native33"]));
 ck("api.restoration_consumer",same(rest.recent_originals,api.original_objects)&&same(rest.prior_recent_verifications,api.batches)&&same(rest.selected_recent_modules,api.selected_modules));
 const O=M["RECENT_NATIVE33_RESULT.json"],A=M["RECENT_NATIVE33_AUTH.json"],L=M["RECENT_NATIVE33_OBJECTS.json"],P=M["RECENT_NATIVE33_RESTORATION.json"],Pub=M["RECENT_NATIVE33_PUBLICATION.json"],Bound=M["RECENT_NATIVE33_BOUNDARY.json"],RB=M["RECENT_NATIVE33_READBACKS.json"],Peer=M["RECENT_NATIVE33_CUSTODY_PEER.json"];
 const run={run_id:52068797408,run_attempt:1,job_id:160998588408,head:"5e47c88bb257f674b3becfb95bb35d7cdc84fb28"};
 ck("history.complete33_20_153",O.subjects.length===33&&O.native_invocations===20&&O.completed_process_records===20&&O.restored_original_count===153&&O.native_invocations_count_is_lower_bound===false&&same(O.started_without_final_process_record,[]));
 ck("history.run_head",O.activation.commit===run.head&&O.activation.run_id===String(run.run_id)&&O.activation.run_attempt===1&&same(Object.fromEntries(Object.keys(run).map(k=>[k,A[k]])),run));
 ck("history.auth613",A.checks.length===613&&A.checks.every(r=>r.pass===true)&&A.summary.successful_sources===14&&A.summary.failed_sources===6&&A.summary.blocked_sources===13);
 ck("history.globals",same(A.original_toolchain,O.toolchain)&&same(A.original_foundation,O.foundation));
 ck("history.full_receipts",same(A.original_dependency_authentication,{recent:O.authenticated_recent_originals,std2:O.authenticated_std2_original,qualified_forward:O.qualified_forward_original,selected_official:O.reused_official_originals,subject_history:O.subject_history_authentication,shared_import_root:O.shared_import_root}));
 const oldRows=P.original_objects.concat(P.foundation_bundle.selected),oldBy=new Map(oldRows.map(r=>[r.module,r])),current=rest.original_objects.concat(rest.foundation_bundle.selected),prior=current.filter(r=>!api.selected_modules.includes(r.module));
 ck("history.selected53of153",oldRows.length===153&&current.length===55&&prior.length===53);
 for(const r of prior)ck("history.prior_exact."+r.module,same(oldBy.get(r.module),r));
 ck("history.subject_order33",same(O.subjects.map(r=>r.module),P.subjects.map(r=>r.module)));
 const success=O.subjects.filter(r=>r.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"),fail=O.subjects.filter(r=>r.status==="OFFICIAL_COMPILE_FAILED"),blocked=O.subjects.filter(r=>r.status==="BLOCKED_BY_FAILED_SUBJECT");
 ck("history.outcomes14_6_13",success.length===14&&fail.length===6&&blocked.length===13&&O.subjects.length===33);
 ck("history.blocked_uninvoked",blocked.every(r=>!("execution"in r)));
 ck("history.rejected6",same(A.rejected.map(r=>r.module).sort(),fail.map(r=>r.module).sort()));
 for(const r of A.rejected){const orig=fail.find(x=>x.module===r.module);ck("history.rejected_full."+r.module,same(r.execution,orig.execution)&&same(r.source,orig.source)&&same(r.stdout,orig.execution.stdout)&&same(r.stderr,orig.execution.stderr));}
 for(const r of A.blocked)ck("history.blocked_full."+r.module,same(r,blocked.find(x=>x.module===r.module)));
 const successBy=new Map(success.map(r=>[r.module,r])),locBy=new Map(L.objects.map(r=>[r.module,r])),authBy=new Map(A.successes.map(r=>[r.module,r])),rbBy=new Map(RB.compressed_readbacks.map(r=>[r.pin.git_blob,r]));
 ck("history.complete14records",successBy.size===14&&locBy.size===14&&authBy.size===14&&rbBy.size===14);
 for(const [m,r]of successBy){const l=locBy.get(m),a=authBy.get(m),rb=rbBy.get(a.compressed.git_blob);
  ck("history.success.source."+m,same(r.source,l.source)&&same(r.source,a.source));
  ck("history.success.raw."+m,same(r.object,r.retained_original_object)&&same(r.object,l.raw_object)&&same(r.object,a.raw_object));
  ck("history.success.costs."+m,same(r.execution,l.original_execution)&&same(r.execution,a.original_execution));
  ck("history.success.axioms."+m,same(r.axioms,l.printed_axioms)&&same(r.axioms,a.printed_axioms));
  ck("history.success.compressed."+m,same(a.compressed,l.compressed)&&same(a.compressed,l.transport.pin)&&same(rb.pin,a.compressed));
  ck("history.success.readback."+m,rb.exact_original_base64===true&&rb.raw_gzip_decompression===false&&rb.path===l.transport.retained_path);
 }
 const custody=api.batches.native33.custody;
 ck("custody.publication_status",Pub.status==="EXACT_ORIGINAL_CUSTODY_PUBLISHED_RAW_REUSE_PENDING"&&Pub.ordinary_create_once===true&&Pub.forced===false);
 ck("custody.peer",Peer.status==="CLOSED_METADATA_BOUNDARY_ONLY_RAW_REUSE_PENDING"&&same(custody.independent_root_peer,api.metadata_bindings["RECENT_NATIVE33_CUSTODY_PEER.json"]));
 for(const k of ["commit","tree","sole_parent"])ck("custody.identity."+k,Pub[k]===custody[k]&&L[k]===custody[k]);
 ck("custody.prefix",Pub.owned_prefix===custody.prefix&&L.prefix===custody.prefix);
 ck("custody.boundary135_117",Bound.added_owned_leaves===135&&Bound.preserved_owned_leaves===117&&Bound.modifications===0&&Bound.deletions===0);
 ck("custody.original_raw_pending",A.raw_gzip_decompressions===0&&Pub.raw_objects_installed===0);
 for(const row of api.original_objects){const r=successBy.get(row.module),l=locBy.get(row.module);
  ck("selected.source."+row.module,same(row.source,r.source));
  ck("selected.object."+row.module,same(row.object,r.object));
  ck("selected.process."+row.module,same(row.original_execution,r.execution)&&r.execution.returncode===0&&r.execution.termination===null);
  ck("selected.axioms."+row.module,same(row.printed_axioms,r.axioms));
  ck("selected.transport."+row.module,same(row.transport.pin,l.compressed)&&row.transport.retained_commit===custody.commit&&row.transport.retained_path===l.transport.retained_path);
  ck("selected.toolchain."+row.module,same(row.original_toolchain,O.toolchain));
  ck("selected.qualification."+row.module,row.canonical_acceptance===false&&row.ledger_adoption===false&&same(row.historical_qualified_forward_preserved,O.qualified_forward_original));
 }
 ck("qualified_forward_unpromoted",O.qualified_forward_original.original_status==="QUALIFIED_LOCAL_DIAGNOSTIC_ONLY"&&O.qualified_forward_original.official_acceptance===false&&O.qualified_forward_original.canonical_acceptance===false);
 ck("current_history_exact",same(rest.subject_history,history)&&history.subjects.length===1&&history.counts.current_source_first_invocations===1);
 ck("controller_native33_complete_history_source",native.includes("for module, result in successful.items():")&&native.includes('len(successful) == 14')&&native.includes('len(failures) == 6')&&native.includes('len(blocked) == 13'));
 ck("controller_selected_subset_source",native.includes('len(current_objects) == 55 and len(selected_prior) == 53')&&native.includes('selected == NATIVE33_SELECTED_MODULES')&&recent.includes('"exact two restoration-only originals"'));
 return {schema:"p196-core1-independent-control-comparison-v1",status:"STATIC_SOURCE_CONTROL_AND_DATA_BINDINGS_PASS",controller:C.pin,baseline:B.pin,baseline_root_peer:load("semantic_core1_control_peer_reference_BASE_ROOT_REVIEW_json").pin,inputs:cfgA.pin,workflow:wf.pin,parser:parser.pin,metadata_contract:load("semantic_core1_contract").pin,restoration_consumer_binding:load("semantic_core1_restoration_artifact").pin,source_blocks:blocks,checks,check_count:checks.length,failed:checks.filter(r=>!r.pass),counts:{complete_blocks:39,unchanged_complete_blocks:33,changed_complete_blocks:6,controller_inverse_operations:17,input_fields:30,workflow_regions:8,parser_insert_bytes:110,original_history_subjects:33,current_originals:55,selected_native33_originals:2,current_subjects:1,prints:3,required_fixtures:36},qualification:"Full changed source semantics and exact retained-block identities were reviewed without invoking Python, AST, fixtures, controller, parser, payloads, host or Lean. Metadata is used only to verify the controller's exact consumer contract; the independent metadata peer remains Root-owned. Final fixture bindings, hosted36 and immutable candidate remain pending."};
}