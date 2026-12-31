return function reviewUtf8Successor(I){
 const H=new Function(I.hash_library)(),checks=[];
 function ok(id,value,detail){checks.push({id,pass:!!value,...(!value?{detail}: {})});}
 function eq(id,a,b){ok(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});}
 function has(id,s,t){ok(id,s.includes(t),t);}
 function funcs(s){const out={};for(const m of s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)){const tail=s.slice(m.index),next=/\n(?=(?:def |class |[A-Z][A-Z_0-9]*\s*=|if __name__))/ .exec(tail);out[m[1]]=(next?tail.slice(0,next.index):tail).trim();}return out;}
 const A=JSON.parse(I.selected_activation_raw),O=JSON.parse(I.original_activation_raw),P=JSON.parse(I.selected.policy.body),R=JSON.parse(I.request_identity_raw),F=JSON.parse(I.failure_map),outcome=JSON.parse(I.original_outcome),receipt=JSON.parse(I.original_helper_receipt);
 const S=Object.fromEntries(Object.entries(I.selected).map(([k,v])=>[k,v.body]));
 const oldH=I.original_source_bodies["stage_one_exact_blob.py"],oldE=I.original_source_bodies["stage_original_blob.py"];
 const hf=funcs(S.helper),of=funcs(oldH),ef=funcs(S.entry),oe=funcs(oldE);
 const prefix="research/checkpoints/direct196-5c8c/terminal-three-ci";
 const paths={helper:prefix+"/stage_one_exact_blob.py",entry:prefix+"/stage_original_blob.py",policy:prefix+"/ORIGINAL_LARGE_BLOB_POLICY.json",workflow:".github/workflows/p196-terminal-three.yml",tests:prefix+"/test_original_blob_transport.py",fixtures:prefix+"/UTF8_REQUEST_FIXTURES.json"};
 const base="ef68abcc95f731c37f18798947f42eac46222388",head="0fe3ac8830518a63252fd3c6030228c25732c395",tree="7182986e09d68fdcac5f825994217a9c19148dd8";
 for(const[k,v]of Object.entries(I.selected)){
   eq("source.complete_pin."+k,H.pin(v.body),v.pin);
   const row=A.reviewed_files[paths[k]];
   eq("manifest.source_pin."+k,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},v.pin);
   eq("manifest.file_mode."+k,row.mode,"100644");
 }
 eq("actual_commit",I.git_commit.sha,head);eq("actual_tree",I.git_commit.tree.sha,tree);
 eq("actual_soleparent",I.git_commit.parents.map(x=>x.sha),[base]);
 eq("compare_base",I.git_compare.base,base);eq("compare_head",I.git_compare.head,head);
 eq("compare_merge_base",I.git_compare.merge_base_commit.sha,base);
 eq("compare_one_commit",I.git_compare.total_commits,1);eq("compare_behind",I.git_compare.behind_by,0);
 eq("compare_six_paths",I.git_compare.files.map(x=>x.filename).sort(),Object.values(paths).sort());
 eq("manifest_mode",A.mode,"maintenance_only");eq("manifest_base",A.base_commit,base);
 eq("manifest_parent",A.parents,[base]);eq("manifest_event_before",A.event_before,base);
 eq("manifest_pending_review",A.independent_control_review.status,"PENDING");
 eq("same_owned_ref",A.ref,O.ref);eq("same_packet",A.packet,O.packet);
 eq("same_unknown_prior_runs",A.unknown_prior_runs_untouched,O.unknown_prior_runs_untouched);
 eq("same_generated_outputs",A.reviewed_generated_outputs,O.reviewed_generated_outputs);
 eq("same_original_attempt",A.preserved_original_attempt,O.preserved_original_attempt);
 eq("same_connector_rejection",A.preserved_single_blob_connector_rejection,O.preserved_single_blob_connector_rejection);
 eq("delta_six_paths",A.delta.map(x=>x.path).sort(),Object.values(paths).sort());
 for(const row of A.delta){
   const n=A.reviewed_files[row.path];eq("delta.new."+row.path,row.new,{mode:n.mode,git_blob:n.git_blob});
   const o=O.reviewed_files[row.path];eq("delta.old."+row.path,row.old,o?{mode:o.mode,git_blob:o.git_blob}:null);
 }
 const unchanged=Object.keys(O.reviewed_files).filter(p=>!Object.values(paths).includes(p));
 eq("unchanged_execution_count",unchanged.length,63);
 for(const p of unchanged)eq("literal.execution."+p,A.reviewed_files[p],O.reviewed_files[p]);
 eq("selected_reviewed_count",Object.keys(A.reviewed_files).length,69);
 for(const map of ["unchanged_policy_files","reviewed_maintenance_files"]){
   eq("literal.map_keys."+map,Object.keys(A[map]).sort(),Object.keys(O[map]).sort());
   for(const[p,v]of Object.entries(O[map]))eq("literal."+map+"."+p,A[map][p],v);
 }
 eq("policy_count",Object.keys(A.unchanged_policy_files).length,10);eq("maintenance_count",Object.keys(A.reviewed_maintenance_files).length,5);
 ok("preserved_prior_prefix",O.preserved_prior_attempts.every((x,i)=>JSON.stringify(x)===JSON.stringify(A.preserved_prior_attempts[i])));
 eq("prior_attempt_additive_count",A.preserved_prior_attempts.length,O.preserved_prior_attempts.length+1);
 for(const path of Object.values(paths)){
   const slash=path.lastIndexOf("/"),parent=path.slice(0,slash),name=path.slice(slash+1);
   const t=I.tree_trace.find(x=>x.path===parent);
   ok("tree.parent_available."+path,!!t);
   const leaf=t?.response.tree.find(x=>x.path===name),r=A.reviewed_files[path];
   eq("tree.leaf."+path,leaf&&{mode:leaf.mode,type:leaf.type,sha:leaf.sha,size:leaf.size},{mode:r.mode,type:"blob",sha:r.git_blob,size:r.bytes});
 }
 for(const t of I.tree_trace)eq("tree.not_truncated."+t.path,t.response.truncated,false);
 eq("helper.old_function_count",Object.keys(of).length,23);
 eq("helper.new_function_count",Object.keys(hf).length,26);
 eq("helper.changed_old_function",Object.keys(of).filter(k=>of[k]!==hf[k]),["post_single_blob"]);
 eq("helper.added_functions",Object.keys(hf).filter(k=>!of[k]).sort(),["exact_utf8_request","safe_blob_error","safe_github_message"]);
 for(const[k,v]of Object.entries(of))if(k!=="post_single_blob")eq("literal.helper_function."+k,hf[k],v);
 eq("entry.changed_old_functions",Object.keys(oe).filter(k=>oe[k]!==ef[k]),["exact_policy","stage"]);
 eq("entry.added_function",Object.keys(ef).filter(k=>!oe[k]),["run_transport_tests"]);
 for(const[k,v]of Object.entries(oe))if(!["exact_policy","stage"].includes(k))eq("literal.entry_function."+k,ef[k],v);
 const df=funcs(I.diagnostic_only),uf=funcs(I.utf8_only);
 for(const k of ["safe_github_message","safe_blob_error"])eq("diagnostic_component_exact."+k,hf[k],df[k]);
 eq("utf8_component_exact",hf.exact_utf8_request,uf.exact_utf8_request);
 const post=hf.post_single_blob,request=hf.exact_utf8_request,diag=hf.safe_blob_error;
 has("strict_decode",request,'raw.decode("utf-8", "strict")');
 has("strict_roundtrip",request,'text.encode("utf-8", "strict") == raw');
 has("request_fields_order",request,'{"encoding": "utf-8", "content": text}');
 has("json_exact_options",request,'ensure_ascii=False, separators=(",", ":"), allow_nan=False');
 has("request_exact_measured_pin",request,'exact(payload, POST_REQUEST, "EXACT_MEASURED_UTF8_REQUEST")');
 ok("request_pin_before_attempt_flag",post.indexOf("payload = exact_utf8_request(raw)")<post.indexOf('receipt["post_attempts"] = 1'));
 ok("original_raw_identity_before_request",post.indexOf('exact(raw, MEMBER, "PRE_POST_COMPLETE_MEMBER")')<post.indexOf("payload = exact_utf8_request(raw)"));
 ok("receipt_before_network",post.indexOf("save_receipt(work, receipt)")<post.indexOf('conn.putrequest("POST"'));
 eq("single_POST_site",(S.helper.match(/putrequest\("POST"/g)||[]).length,1);
 has("fixed_POST_endpoint",post,'conn.putrequest("POST", BLOB_ENDPOINT, skip_accept_encoding=True)');
 has("streaming_bounded_send",post,"for start in range(0, len(view), IO_CHUNK):");
 has("request_identity_receipt",post,'receipt["post_request_pin"] = identity(payload)');
 has("status_saved_before_error_reader",post,'receipt["post_http_status"] = response.status');
 has("non201_diagnostic",post,'if response.status != 201:');
 has("diagnostic_before_error_raise",post,'receipt["post_error_diagnostic"] = safe_blob_error(response, conn, deadline)');
 has("exact201",post,"validate_response(response, 201, JSON_RESPONSE_MAX)");
 has("exact_returned_blob",post,'result.get("sha") == MEMBER["git_blob"]');
 has("no_auto_retry_comment",post,"No retry of POST");
 has("whole_readback_unchanged",hf.stage,'require(readback == raw, "WHOLE_READBACK_BYTE_EQUALITY")');
 has("uncertain_status_preserved",hf.stage,'"POST_OUTCOME_UNCONFIRMED_NO_AUTOMATIC_RETRY"');
 has("GET_scope_unchanged",hf.get_exact_blob,'pin["git_blob"] in ALLOWED_GETS');
 has("diagnostic_cap",diag,"read_response(response, conn, JSON_RESPONSE_MAX, deadline, body.extend)");
 has("no_raw_diag",diag,'"raw_response_persisted": False');
 has("no_request_diag",diag,'"request_content_persisted": False');
 has("no_headers_diag",diag,'"response_headers_persisted": False');
 has("canonical_HTTP_reason",diag,"reason = HTTPStatus(response.status).phrase");
 ok("server_reason_not_read",!diag.split("\n").filter(x=>!x.trimStart().startsWith("#")).join("\n").includes("response.reason"));
 has("response_digest_only",diag,'result["response_sha256"] = hashlib.sha256(raw).hexdigest()');
 has("error_items_cap",diag,"for item in errors[:8]:");
 has("error_resource_allowlist",diag,'("resource", SAFE_ERROR_RESOURCES)');
 has("error_field_allowlist",diag,'("field", SAFE_ERROR_FIELDS)');
 has("error_code_allowlist",diag,'("code", SAFE_ERROR_CODES)');
 has("message_allowlist",hf.safe_github_message,"if value in SAFE_GITHUB_MESSAGES:");
 has("message_length_cap",hf.safe_github_message,"len(value) > 512");
 has("bounded_numeric_message",hf.safe_github_message,"[0-9]{1,12}");
 ok("no_unrestricted_message_return",!hf.safe_github_message.includes("return str("));
 has("diagnostic_type_only",diag,'result["diagnostic_failure_type"] = type(error).__name__');
 ok("no_diagnostic_exception_message",!diag.includes("str(error)"));
 eq("policy_fixed_member",{bytes:P.original_member.bytes,sha256:P.original_member.sha256,git_blob:P.original_member.git_blob},Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,JSON.parse(I.original_outcome).original_member[k]])));
 eq("policy_fixed_carrier",P.carrier,Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,JSON.parse(I.original_outcome).original_carrier[k]])));eq("policy_fixed_layout",P.layout,Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,JSON.parse(I.original_outcome).original_layout[k]])));
 eq("policy_wire_pin",P.post_request_identity,R.wire);eq("wire_hash_complete",R.hash.status,"COMPLETE");eq("wire_same_pin",R.hash.pin,R.wire);
 eq("wire_size",R.wire.bytes,46185155);eq("old_wire_size",R.size.old_base64_request_bytes,56673458);
 eq("wire_reduction",56673458-46185155,10488303);eq("wire_roundtrip_evidence",R.size.JSON_roundtrip_original_text_exact,true);
 eq("request_encoder_pin",H.pin(I.request_encoder),R.encoder_hash_code_pin);
 eq("no422_cause_claim",R.no_size_cause_inference,true);
 eq("policy_permissions",P.permissions,{contents:"write",actions:"none",persist_credentials:false});
 eq("policy_limit_values",P.limits,{wall_seconds:1200,cpu_seconds:300,address_space_bytes:805306368,file_bytes:67108864,post_request_bytes:46185155,post_attempts:1,automatic_retries:0,job_minutes:25});
 eq("policy_diagnostics",P.diagnostics,{maximum_response_bytes:65536,maximum_error_items:8,allowed_values_only:true,raw_response_persisted:false,request_content_persisted:false,response_headers_persisted:false});
 eq("pure_test_pin",P.pure_tests.test,I.selected.tests.pin);eq("pure_fixture_pin",P.pure_tests.fixtures,I.selected.fixtures.pin);
 eq("pure_test_count",P.pure_tests.test_cases,9);eq("pure_test_blocks_post",P.pure_tests.must_pass_before_post,true);
 for(const x of ['read_exact_tree_file(checkout, TEST_PATH, test_pin)','read_exact_tree_file(checkout, FIXTURE_PATH, fixture_pin)','suite.countTestCases() == 9','result.wasSuccessful() and result.testsRun == 9','and not result.skipped','atomic_json(evidence / "TRANSPORT_TESTS.json", record)'])has("test_gate."+x,ef.run_transport_tests,x);
 ok("test_import_after_exact_reads",ef.run_transport_tests.indexOf("import test_original_blob_transport")>ef.run_transport_tests.indexOf("read_exact_tree_file(checkout, FIXTURE_PATH"));
 ok("test_before_authorization",ef.stage.indexOf("run_transport_tests(")<ef.stage.indexOf("authorization = {"));
 ok("test_after_policy_binding",ef.stage.indexOf("run_transport_tests(")>ef.stage.indexOf("policy = exact_policy("));
 ok("test_before_helper",ef.stage.indexOf("run_transport_tests(")<ef.stage.indexOf("outcome = stager.stage("));
 eq("actual_python_test_declarations",[...S.tests.matchAll(/^    def (test_\w+)\(/gm)].length,9);
 ok("test_has_no_network_call",!/\.request\(|\.putrequest\(|\.stage\(|post_single_blob\(|get_exact_blob\(/.test(S.tests));
 has("test_mock_restores_pin",S.tests,'with patch.object(subject, "POST_REQUEST", row["expected_wire_pin"]):');
 for(const t of ["test_invalid_utf8_fails_before_any_transport","test_valid_but_wrong_request_identity_fails_closed","test_unknown_message_and_arbitrary_fields_never_escape","test_oversized_body_is_not_read","test_unexpected_content_encoding_is_not_read","test_error_array_has_fixed_eight_item_cap","test_non_json_body_is_not_retained"])has("meaningful_test."+t,S.tests,t);
 function b64(s){const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];let v=0,bits=0;for(const c of s){if(c==="=")break;const n=abc.indexOf(c);if(n<0)throw Error("base64");v=(v<<6)|n;bits+=6;if(bits>=8){bits-=8;out.push((v>>bits)&255);}}return out;}
 function utf8(bytes){let s="";for(let i=0;i<bytes.length;){let x=bytes[i++],n;if(x<128)n=x;else if(x<224)n=((x&31)<<6)|(bytes[i++]&63);else if(x<240)n=((x&15)<<12)|((bytes[i++]&63)<<6)|(bytes[i++]&63);else n=((x&7)<<18)|((bytes[i++]&63)<<12)|((bytes[i++]&63)<<6)|(bytes[i++]&63);s+=String.fromCodePoint(n);}return s;}
 const fixtures=JSON.parse(S.fixtures);eq("four_exact_wire_fixtures",fixtures.length,4);
 for(const[r,row]of fixtures.entries()){const raw=utf8(b64(row.raw_base64)),wire=utf8(b64(row.expected_wire_base64));
   eq("fixture.identity."+r,H.pin(wire),row.expected_wire_pin);eq("fixture.json_wire."+r,wire,JSON.stringify({encoding:"utf-8",content:raw}));eq("fixture.roundtrip."+r,JSON.parse(wire).content,raw);}
 const hashes=[...S.workflow.matchAll(/"([^"\n]+)":"([0-9a-f]{64})"/g)].filter(m=>/\.(?:py|json)$/.test(m[1]));
 eq("workflow_all_bootstrap_hash_count",hashes.length,11);
 for(let i=0;i<hashes.length;i++){const m=hashes[i],pin=A.reviewed_files[prefix+"/"+m[1]];eq("bootstrap_checksum."+i+"."+m[1],m[2],pin?.sha256);}
 has("job_write_scope",S.workflow,"    permissions:\n      contents: write");
 has("workflow_default_read",S.workflow,"permissions:\n  contents: read");
 ok("no_actions_write_permission",!/actions:\s*write|pull-requests:\s*write|id-token:\s*write/.test(S.workflow));
 has("owned_push_only",S.workflow,"on:\n  push:\n    branches:\n      - research/direct196-terminal-three-5c8c");
 has("credentials_not_persisted",S.workflow,"persist-credentials: false");
 has("job_bound",S.workflow,"timeout-minutes: 25");has("stage_bound",S.workflow,"timeout-minutes: 22");
 eq("workflow_actions_literal",[...S.workflow.matchAll(/uses: ([^\n]+)/g)].map(x=>x[1]),[...I.original_source_bodies["workflow.yml"].matchAll(/uses: ([^\n]+)/g)].map(x=>x[1]));
 for(const t of ["load_activation(checkout, evidence)",'review.get("status") == "PASS"','activation["parents"] == [BASE]','activation["event_before"] == BASE','os.environ.pop("TERMINAL_ACTIONS_TOKEN", None)','os.environ.pop("LARGE_BLOB_TOKEN", None)'])has("entry_guard."+t,S.entry,t);
 eq("actual_original_run",F.run_id,52794391388);eq("actual_original422",F.post_http_status,422);eq("actual_original_post_count",F.post_attempts,1);eq("original_lookup404",F.raw_lookup_after_post,"404");
 eq("receipt_uncertain_status",receipt.status,"POST_OUTCOME_UNCONFIRMED_NO_AUTOMATIC_RETRY");eq("receipt422",receipt.post_http_status,422);eq("receipt_original_wire_size",receipt.post_request_bytes,56673458);eq("receipt21chunks",receipt.verified_chunks.length,21);
 eq("original_full_readback_not_entered",outcome.actual_observations.full_readback,"NOT_ENTERED");eq("original_returned_sha_null",outcome.actual_observations.returned_sha,null);
 eq("policy_prior_cause_unknown",P.preserved_http422_attempt.cause,"UNESTABLISHED");
 ok("no_candidate_native_import",!/(?:^|\n)(?:from|import) (?:run_native|lean|lake)\b/.test(S.helper+S.entry+S.tests));

 const Q=I.superseded_review_candidate;
 eq("test_portability.exact_two_edit_inverse",S.tests.replace("from http import HTTPStatus\n","").replace("HTTPStatus(422).phrase",'"Unprocessable Entity"'),Q.tests);
 has("test_portability.local_enum_import",S.tests,"from http import HTTPStatus");
 has("test_portability.local_enum_assertion",S.tests,'self.assertEqual(result["canonical_http_reason"], HTTPStatus(422).phrase)');
 has("test_portability.untrusted_reason_test_retained",S.tests,'self.assertNotIn("UNTRUSTED_SERVER_REASON", json.dumps(result))');
 const restoredPolicy=JSON.parse(S.policy);restoredPolicy.pure_tests.test=JSON.parse(Q.policy).pure_tests.test;
 eq("test_portability.policy_only_test_pin",restoredPolicy,JSON.parse(Q.policy));
 const oldTestPin=H.pin(Q.tests),oldPolicyPin=H.pin(Q.policy);
 eq("test_portability.workflow_only_two_hashes",S.workflow.replaceAll(I.selected.tests.pin.sha256,oldTestPin.sha256).replaceAll(I.selected.policy.pin.sha256,oldPolicyPin.sha256),Q.workflow);
 const QA=JSON.parse(Q.activation_raw);
 for(const k of ["helper","entry","fixtures"])eq("test_portability.literal_selected."+k,A.reviewed_files[paths[k]],QA.reviewed_files[paths[k]]);
 eq("test_portability.same_soleparent",Q.git_commit.parents.map(x=>x.sha),[base]);
 eq("test_portability.primary_source_pin",H.pin(I.portability_primary_source.body),I.portability_primary_source.pin);
 has("test_portability.official313_phrase",I.portability_primary_source.body,"UNPROCESSABLE_CONTENT = 422, 'Unprocessable Content'");
 has("test_portability.official313_alias",I.portability_primary_source.body,"UNPROCESSABLE_ENTITY = UNPROCESSABLE_CONTENT");

 const failures=checks.filter(c=>!c.pass);return {schema:"p196.utf8-diagnostic-single-blob.independent-check-result.v1",status:failures.length?"FINDINGS":"PASS_SOURCE_METADATA_EXECUTION_PENDING",passed:checks.length-failures.length,failed:failures.length,checks,failures,python_tests:"NOT_RUN_BY_REVIEWER_MANDATORY_BEFORE_POST",raw_member_acquisitions:0,POST_actions:0,native_actions:0,ref_actions:0};
};