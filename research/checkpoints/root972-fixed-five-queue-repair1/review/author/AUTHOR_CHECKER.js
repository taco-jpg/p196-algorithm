return function check(I){
 const H=new Function(I.hash_helper.body)();
 const rows=[];
 const add=(name,ok,detail=null)=>rows.push({name,pass:!!ok,detail});
 const same=(name,a,b)=>add(name,JSON.stringify(a)===JSON.stringify(b));
 const pinCheck=(name,x)=>same(name,H.pin(x.body),x.pin);
 for(const [k,v] of Object.entries(I.original))pinCheck("original_pin_"+k,v);
 for(const [k,v] of Object.entries(I.selected))pinCheck("selected_pin_"+k,v);
 const A=JSON.parse(I.original.plan.body),B=JSON.parse(I.selected.plan.body);
 const D=JSON.parse(I.selected.delta.body),S=JSON.parse(I.selected.stage.body);
 const C=I.selected.controller.body,T=I.selected.tests.body,W=I.selected.workflow.body;
 const OLD=I.original.controller.body;
 const M=JSON.parse(I.selected.activation.body);
 same("original_controller_reference",D.original.controller,I.original.controller.pin);
 same("original_plan_reference",D.original.plan,I.original.plan.pin);
 same("original_workflow_reference",D.original.workflow,I.original.workflow.pin);
 same("selected_controller_reference",D.selected.controller,I.selected.controller.pin);
 same("selected_plan_reference",D.selected.plan,I.selected.plan.pin);
 same("selected_workflow_reference",D.selected.workflow,I.selected.workflow.pin);
 same("selected_test_reference",D.selected.transport_tests,I.selected.tests.pin);
 function indexed(before,after,edits,label){
   let current=before;
   for(const [n,e] of edits.entries()){
     add(label+"_forward_slice_"+n,current.slice(e.offset,e.offset+e.before.length)===e.before,e.label);
     current=current.slice(0,e.offset)+e.after+current.slice(e.offset+e.before.length);
   }
   add(label+"_forward_whole",current===after);
   for(const [n,e] of edits.slice().reverse().entries()){
     add(label+"_inverse_slice_"+n,current.slice(e.offset,e.offset+e.after.length)===e.after,e.label);
     current=current.slice(0,e.offset)+e.before+current.slice(e.offset+e.after.length);
   }
   add(label+"_inverse_whole",current===before);
 }
 indexed(OLD,C,D.controller_indexed_edits,"controller");
 indexed(I.original.workflow.body,W,D.workflow_indexed_edits,"workflow");
 let inverse=JSON.parse(I.selected.plan.body);
 for(const d of D.plan_field_edits.slice().reverse()){
   let v=inverse;for(const k of d.path.slice(0,-1))v=v[k];
   same("plan_after_field_"+d.path.join("."),v[d.path.at(-1)],d.after);
   if(d.before_exists)v[d.path.at(-1)]=d.before;else delete v[d.path.at(-1)];
 }
 add("plan_inverse_whole",JSON.stringify(inverse,null,2)+"\n"===I.original.plan.body);
 same("whole_fresh_native_tuple_literal",A.fresh,B.fresh);
 same("all_source_order_literal",A.sources,B.sources);
 same("all_original_artifact_literal",A.original_artifact,B.original_artifact);
 same("all_original_helpers_literal",A.original,B.original);
 same("all_runtime_roots_literal",A.roots,B.roots);
 same("all_hydration_limits_literal",A.hydration_limits,B.hydration_limits);
 same("all_source_selection_literal",A.source_selection,B.source_selection);
 same("all_source_tuple_literal",A.source_tuple,B.source_tuple);
 same("all_provider_graph_literal",A.provider_graph,B.provider_graph);
 same("all_source_budget_fields_literal_except_disabled",Object.assign({},A.execution,{authorized:false}),B.execution);
 same("existing_preflight_counts_literal",A.preflight.counts,B.preflight.counts);
 for(const k of ["original_pin","donor_pin","queue_pin","donor_files","donor_controller","donor_plan",
                 "required_before_artifact_acquisition"])
   same("existing_preflight_"+k,A.preflight[k],B.preflight[k]);
 add("all_209_inputs",B.fresh.files.length===209);
 for(let i=0;i<A.fresh.files.length;i++)same("literal_native_input_"+i,A.fresh.files[i],B.fresh.files[i]);
 const packet="research/checkpoints/root972-fixed-five-queue-repair1";
 const workflow=".github/workflows/research-root972-fixed-five-queue-repair1.yml";
 add("new_packet_identity",C.includes('PACKET="'+packet+'"'));
 add("new_workflow_identity",C.includes('WORKFLOW="'+workflow+'"'));
 add("new_temp_identity",C.includes('TEMP_PREFIX="root972-fixed-five-queue-repair1"'));
 add("new_output_identity",C.includes('"p196-root972-fixed-five-queue-repair1-"+os.environ["GITHUB_RUN_ID"]'));
 add("disabled_hosted_plan",B.status==="DISABLED_HOSTED_FIXED_FIVE_REPAIR1_REVIEW_PENDING"&&B.execution.authorized===false);
 add("disabled_activation",M.status==="DISABLED_TEMPLATE_ONLY"&&M.independent_control_review===null&&M.stage_commit===null);
 same("activation_controller",M.controller,I.selected.controller.pin);
 same("activation_workflow",M.workflow,I.selected.workflow.pin);
 same("activation_plan",M.plan,I.selected.plan.pin);
 same("stage_packet",S.packet_path,packet);
 same("stage_workflow",S.workflow_path,workflow);
 same("stage_sole_activation",[...S.activation_rule.sole_child_delta],[{path:packet+"/ACTIVATE.json",status:"added",mode:"100644"}]);
 add("stage_file_count",S.stage_files.length===220);
 add("stage_unique_paths",new Set(S.stage_files.map(x=>x.path)).size===220);
 for(const r of B.fresh.files){
   const s=S.stage_files.find(x=>x.path===packet+"/files/"+r.path);
   add("stage_original_row_"+r.path,!!s&&JSON.stringify(s.pin)===JSON.stringify(r.pin)&&s.mode==="100644");
 }
 add("stage_no_actual_activation",!S.stage_files.some(x=>x.path.endsWith("/ACTIVATE.json")));
 same("stage_unchanged_tuple",S.unchanged_native_tuple,B.fresh);
 const validate=C.slice(C.indexOf("def validate_plan("),C.indexOf("def preflight_and_cache("));
 const preflight=C.slice(C.indexOf("def preflight_and_cache("),C.indexOf("def staged_contents_metadata("));
 const metadata=C.slice(C.indexOf("def staged_contents_metadata("),C.indexOf("def staged_input_binding("));
 const binding=C.slice(C.indexOf("def staged_input_binding("),C.indexOf("def stage_queue("));
 const stage=C.slice(C.indexOf("def stage_queue("),C.indexOf("def main("));
 add("one_new_binding_definition",(C.match(/^def staged_input_binding\(/gm)||[]).length===1);
 add("stage_replaces_only_failing_body_call",stage.includes('staged_input_binding(H,PACKET+"/files/"+row["path"],stage,G["pin3"](row["pin"]),data)')&&!stage.includes('H["content"]'));
 add("cache_hash_before_metadata",binding.indexOf('identity(data)==expected')<binding.indexOf('doc=staged_contents_metadata'));
 add("request_exact_commit",binding.includes('re.fullmatch(r"[0-9a-f]{40}",stage)')&&binding.includes('"?ref="+stage'));
 add("request_exact_safe_path",binding.includes('urllib.parse.quote(path,safe="/")')&&binding.includes('doc.get("path")==path'));
 add("metadata_exact_kind_size_sha",binding.includes('doc.get("type")=="file"')&&binding.includes('doc["size"]==expected["bytes"]')&&binding.includes('doc.get("sha")==expected["git_blob"]'));
 add("pin_bound_16mib",binding.includes('0<=expected["bytes"]<=16777216'));
 add("small_bound_derived",binding.includes('max(65536,2*expected["bytes"]+16384) if expected["bytes"]<=1048576 else 65536'));
 add("large_none_only",binding.includes('encoding=="none" and expected["bytes"]>1048576 and doc.get("content")==""'));
 add("inline_exact_cache",binding.includes('identity(inline)==expected and inline==data'));
 add("no_body_fallback",!binding.includes('download_url')&&!binding.includes('H["blob"]')&&!binding.includes('H["content"]'));
 add("one_metadata_request_no_retry",(binding.match(/staged_contents_metadata\(H,endpoint,maximum\)/g)||[]).length===1&&(metadata.match(/H\["OPENER"\]\.open/g)||[]).length===1&&!/\bwhile\b/.test(binding+metadata));
 add("metadata_explicit_object_accept",metadata.includes('"Accept":"application/vnd.github.object+json"'));
 add("metadata_original_authenticated_opener",metadata.includes('with H["OPENER"].open(request,timeout=60)'));
 add("metadata_original_token_namespace",metadata.includes('H["os"].environ["GITHUB_TOKEN"]'));
 add("metadata_exact_bounded_read",metadata.includes('raw=response.read(maximum+1)')&&metadata.includes('len(raw)<=maximum'));
 add("metadata_absolute_upper_bound",metadata.includes('0<maximum<=2113536'));
 add("metadata_fixed_repository",metadata.includes('"https://api.github.com/repos/"+REPOSITORY+"/"+endpoint'));
 add("metadata_exact_ref_pattern",metadata.includes('r"[^?#]+\\?ref=[0-9a-f]{40}"'));
 add("new_test_exact_request_header_assertion",T.includes('requests[1][2],"application/vnd.github.object+json"'));
 add("new_test_legacy_request_header_retained",T.includes('requests[0][2],"application/vnd.github+json"'));
 add("new_test_no_ambient_token_environment",!T.includes('HOST.os.environ')&&!T.includes('patch.dict')&&T.includes('"os":G["os"]'));
 same("plan_explicit_accept",B.staged_input_transport.accept,"application/vnd.github.object+json");
 add("plan_original_opener",B.staged_input_transport.reuse_original_authenticated_opener===true);
 add("transport_receipt_no_content",binding.includes('"fallback_body_requests":0')&&binding.includes('H["TRANSPORT"].append(record)'));
 add("new_gate_validated",validate.includes('P["preflight"]["transport_count"]==10'));
 add("new_gate_before_archive",C.indexOf('cache,C,memo=preflight_and_cache')<C.indexOf('archive=H["original_artifact"]'));
 add("new_test_fetch_bound",preflight.includes('(transport_tests,P["preflight"]["transport_pin"])'));
 add("new_pure_gate_called",preflight.includes('("pure_staged_transport_preflight",10,'));
 add("original_three_gates_retained",preflight.includes('("pure_original_preflight",14,')&&preflight.includes('("pure_donor_preflight",8,')&&preflight.includes('("pure_fixed_queue_preflight",16,'));
 add("transport_transcript_preserved",C.includes('"pure_staged_transport_preflight",\n'));
 add("new_test_source_count",(T.match(/^    def test_/gm)||[]).length===10);
 add("tests_use_real_209_rows",T.includes('self.assertEqual(len(rows),209)'));
 add("tests_pin_original_transport",T.includes('self.assertEqual(HOST.identity(TRANSPORT_RAW),HOST.TRANSPORT_PIN)'));
 add("tests_use_original_api_in_fake_opener",T.includes('n.name in ("api","need")')&&T.includes('"OPENER":Opener()')&&T.includes('literal_original_transport_api'));
 add("tests_have_binary_large_case",T.includes('1070064')&&T.includes('UnicodeDecodeError'));
 add("tests_have_measured_inline_case",T.includes('872364')&&T.includes('self.assertGreater(len(json.dumps(doc).encode()),1048576)'));
 add("tests_have_large_json_case",T.includes('2021803'));
 add("tests_reject_changed_cache_before_get",T.includes('def test_06_changed_cached_bytes_fail_before_any_api_request'));
 add("tests_reject_none_misuse",T.includes('def test_07_none_encoding_cannot_hide_small_or_nonempty_content'));
 add("tests_reject_metadata_mismatch",T.includes('def test_05_commit_path_size_blob_and_file_kind_are_all_bound'));
 add("tests_do_not_spawn",!T.includes('import subprocess')&&!T.includes('subprocess.'));
 add("tests_only_mock_opener",!T.includes('urlopen(')&&!T.includes('build_opener('));
 add("tests_exclusive_report",T.includes('Path(args.report).open("x"')&&T.includes('os.fsync'));
 add("workflow_trigger_new_only",W.includes('      - '+packet+'/ACTIVATE.json')&&!W.includes('queue-once/ACTIVATE.json'));
 add("workflow_contents_read_only",W.includes('contents: read')&&!W.includes('contents: write'));
 add("workflow_actions_read_only",W.includes('actions: read'));
 add("workflow_first_run_and_attempt",W.includes('GITHUB_RUN_NUMBER"]=="1"')&&W.includes('GITHUB_RUN_ATTEMPT"]=="1"'));
 add("workflow_shared_concurrency_retained",W.includes('group: p196-root972-fixed-five-queue\n'));
 add("workflow_original_helper_pins_literal",W.includes(JSON.stringify(B.original.transport_controller))&&W.includes(JSON.stringify(B.original_envelope)));
 add("workflow_exact_new_controller_pin",W.includes("CONTROLLER_PIN="+JSON.stringify(I.selected.controller.pin)));
 add("controller_exact_new_plan_pin",C.includes("PLAN_PIN="+JSON.stringify(I.selected.plan.pin)));
 const f=JSON.parse(I.original.failure.body);
 add("measured_failure_scope",JSON.stringify(Object.keys(f.source_consumption_exists).sort())===JSON.stringify(B.sources.slice().sort())&&B.sources.every(s=>f.source_consumption_exists[s]===false));
 add("measured_failure_message",f.owned_validation_message==="Response exceeds exact bounded transport");
 same("failure_pin_retained",B.measured_prior_attempt.envelope_failure,I.original.failure.pin);
 add("failure_native_inference_qualified",f.native_result_inferred===false);
 const fixtures=[];
 for(const n of [0,1,65536,647541,674856,711704,800281,872364,1048576,1048577,1070064,2021803,16777216]){
   const bound=n<=1048576?Math.max(65536,2*n+16384):65536;
   const b64=4*Math.ceil(n/3);
   const foldedWire=b64+2*Math.ceil(b64/60)+8192;
   fixtures.push({bytes:n,encoding:n<=1048576?"base64":"none",response_bound:bound,base64_bytes:b64,conservative_inline_wire_bytes:foldedWire});
   add("exact_bounded_wire_"+n,n<=1048576?foldedWire<=bound:bound===65536);
 }
 add("measured_872364_exceeds_old_limit",fixtures.find(x=>x.bytes===872364).base64_bytes>1048576);
 const media=JSON.parse(I.selected.media_correction.body);
 same("media_selected_controller",media.selected.Controller,I.selected.controller.pin);
 same("media_selected_tests",media.selected.TransportTests,I.selected.tests.pin);
 let testInverse=T;
 for(const [n,e] of media.test_indexed_edits.slice().reverse().entries()){
  add("media_test_inverse_"+n,testInverse.slice(e.offset,e.offset+e.after.length)===e.after);
  testInverse=testInverse.slice(0,e.offset)+e.before+testInverse.slice(e.offset+e.after.length);
 }
 add("media_test_whole_inverse",testInverse===I.original.pre_media_tests.body);
 const failed=rows.filter(r=>!r.pass);
 return {schema:"p196.fixed-five-staged-input-repair1-author-actual.v1",
  status:failed.length?"FAIL_SOURCE_COMPARISONS":"PASS_SOURCE_COMPARISONS_PYTHON_NOT_RUN",
  checks:rows.length,failed:failed.length,rows,wire_fixtures:fixtures,
  qualification:"Actual JavaScript source/identity/inverse and bounded-wire calculations only. The ten Python tests are supplied but NOT_RUN here; no artifact/log/native/provider/ref action."};
};