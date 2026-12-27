function compareHead13Fixture(input,H){
 const out=[],check=(id,ok,evidence)=>out.push({id,pass:!!ok,evidence});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(t,p)=>same(H.pin(t),p);
 const {current,baseline,reader,contract,api,inverse}=input;
 for(const [name,obj] of Object.entries({current,baseline,reader,contract}))check(name+"_whole",pin(obj.text,obj.pin),obj.pin);
 check("reader_contract_binding",same(contract.value.reader,reader.pin),contract.value.reader);
 check("fixture_api_binding",same(api.fixture,current.pin)&&same(api.reader,reader.pin)&&same(api.contract,contract.pin),api.counts);
 let f=baseline.text,r=current.text;
 for(const op of inverse.operations){
  check("inverse_"+op.index+"_before_unique",f.split(op.before).length===2,op.name);
  f=f.replace(op.before,op.after);
  check("inverse_"+op.index+"_before_pin",pin(op.before,op.before_pin),op.name);
  check("inverse_"+op.index+"_after_pin",pin(op.after,op.after_pin),op.name);
  check("inverse_"+op.index+"_old_interval",H.utf8(baseline.text.slice(0,baseline.text.indexOf(op.before))).length===op.before_offset,op.name);
  check("inverse_"+op.index+"_new_interval",H.utf8(current.text.slice(0,current.text.indexOf(op.after))).length===op.after_offset,op.name);
 }
 for(const op of [...inverse.operations].reverse()){
  check("inverse_"+op.index+"_after_unique",r.split(op.after).length===2,op.name);r=r.replace(op.after,op.before);
 }
 check("whole_forward_inverse",f===current.text,inverse.operations.length);
 check("whole_reverse_inverse",r===baseline.text,inverse.operations.length);
 check("exact_18_edits",inverse.operations.length===18,inverse.operations.map(x=>x.name));
 for(const [label,source,records] of [["fixture",current,api.fixture_own],["baseline",baseline,api.baseline_own],["reader",reader,api.called_reader]]){
  const bytes=H.utf8(source.text);
  for(let i=0;i<records.length;i++){
   const a=records[i],id=label+"_"+i+"_"+a.qualified_name;
   check(id+"_span",same(Array.from(bytes.slice(a.offset_start,a.offset_end)),Array.from(H.utf8(a.full_source))),{start:a.offset_start,end:a.offset_end});
   check(id+"_full_pin",pin(a.full_source,a.full_pin),a.full_pin);
   check(id+"_type_pin",pin(a.type,a.type_pin),a.type_pin);
   check(id+"_body_pin",pin(a.body,a.body_pin),a.body_pin);
   check(id+"_join",a.type+a.separator+a.body===a.full_source,a.separator);
   check(id+"_decl",a.type.trimStart().startsWith(a.kind+" "+a.name),a.qualified_name);
  }
 }
 const own=api.fixture_own.filter(x=>x.indent===0),old=api.baseline_own.filter(x=>x.indent===0);
 const bmap=Object.fromEntries(old.map(x=>[x.name,x.full_source])),nmap=Object.fromEntries(own.map(x=>[x.name,x.full_source]));
 const unchanged=own.filter(x=>x.full_source===bmap[x.name]).map(x=>x.name);
 check("unchanged_13_complete_top_blocks",unchanged.length===13,unchanged);
 for(const name of ["require","pins","json_bytes","rejects","forbidden","Response","SequenceClock","BrokenResponse","archive_bytes","write_metadata","test_04_actual_redirect_stream_and_token_removal","test_05_stream_bounds_deadlines_partial_and_exclusive","test_06_bounded_hash_archive_identity_and_utf8_parts"])
  check("unchanged_"+name,nmap[name]===bmap[name],name);
 const tests=own.filter(x=>/^test_\d\d_/.test(x.name)),registered=[...api.tests_registration.matchAll(/\btest_\d\d_[A-Za-z0-9_]+/g)].map(x=>x[0]);
 check("12_cases",tests.length===12&&registered.length===12&&new Set(registered).size===12,registered);
 check("12_ids_unchanged",same(tests.map(x=>x.name.slice(5,7)),old.filter(x=>/^test_\d\d_/.test(x.name)).map(x=>x.name.slice(5,7))),tests.map(x=>x.name.slice(5,7)));
 check("registration_order",same(registered,tests.map(x=>x.name)),registered);
 check("fixture_decl_counts",api.counts.fixture_top_level===29&&api.counts.fixture_all_declarations===69&&api.counts.baseline_all_declarations===67,api.counts);
 check("reader_decl_counts",api.counts.reader_top_level===23&&api.counts.reader_all_declarations===32,api.counts);
 function constant(name){
  const start=current.text.indexOf(name+" = ");if(start<0)throw Error("constant "+name);
  const a=current.text.indexOf("{",start);let depth=0,end=-1;
  for(let i=a;i<current.text.length;i++){if(current.text[i]==="{")depth++;if(current.text[i]==="}"){depth--;if(depth===0){end=i+1;break;}}}
  return JSON.parse(current.text.slice(a,end));
 }
 check("reader_constant",same(constant("READER_PIN"),reader.pin),constant("READER_PIN"));
 check("contract_constant",same(constant("CONTRACT_PIN"),contract.pin),constant("CONTRACT_PIN"));
 check("exact8_history_constants",same(constant("HISTORY_PINS"),contract.value.bindings)&&Object.keys(constant("HISTORY_PINS")).length===8,Object.keys(constant("HISTORY_PINS")));
 check("baseline_peer_separate",same(constant("BASELINE_SOURCE_PEER_PIN"),contract.value.baseline_reader_peer),constant("BASELINE_SOURCE_PEER_PIN"));
 check("current_peer_final_input_pin",nmap.load_context.includes('pins((gate / "SOURCE_PEER.json").read_bytes()) == cfg["source_peer"]')&&!/\bSOURCE_PEER_PIN\b/.test(current.text),"no invented current peer digest");
 check("no_old_scope_tokens",!/\b(?:RAW_LOG_PIN|EXPECTED_MEMBERS|recovery_run_id|original_target|raw_log|RECOVERY_ARCHIVE)\b/.test(current.text),"old log-recovery fields removed");
 check("global_no_real_IO",nmap.deny_external_io.includes('(gzip, "decompress")')&&nmap.deny_external_io.includes('(subprocess, "Popen")')&&nmap.deny_external_io.includes('(socket.socket, "connect")'),"real IO and raw gzip denied");
 const requirements={
  test_01_strict_json_pins_and_fixed_eight_bindings:[
   'len(actual) == 8','("raw_object_gzip_decodes", 1)','("object_installations", 1)','("current_archive_transfer_ordinal", 2)',
   '("ORIGINAL_RESULT.json", ("subjects", 1, "object"), {})','("ORIGINAL_RESULT.json", ("subjects", 1, "axioms"), [])',
   '("ORIGINAL_AUTHENTICATION.json", ("new_original_objects",), [{}])','refresh_result_pin=','refresh_handoff_pin='],
  test_02_actual_activation_inverse_and_live_archive_identity:[
   'len(calls) == 7','("GITHUB_RUN_ATTEMPT", "2")','("conclusion", "success")'],
  test_03_api_endpoint_confinement_request_limits_and_bounds:[
   'api.TARGET["job_id"]','api.TARGET["run_id"]','"single original Head13 artifact"','"NO_RETRY"','"count bound"'],
  test_07_thirteen_selected_members_two_raw_headers_and_zip_limits:[
   'len(regular) == 15','len(opened) == 13','entry.filename in api.EXPECTED_SELECTED','extra.filename not in opened',
   '"both original raw copies"','"raw member length"','"archive inspection final"'],
  test_08_original_metadata_envelope_and_compressed_identity:[
   'checks, compressed = api.validate_member_metadata','"raw_identity_verified": False','"object_reusable": False',
   '("compressed_bytes", True)','"@" * len(bundle.envelope["data"])','data="AB=="','"exact compressed payload"'],
  test_09_blob_readback_cache_and_unknown_no_retry:[
   '"maximum_git_blob_bytes"','"never retried"','"CREATE_DISPATCHED", "CREATED_READBACK_PENDING"'],
  test_10_whole_archive_envelope_and_compressed_data_retention:[
   'api.compress_archive','FileExistsError','"compression final deadline"','api.retain_binary_parts',
   'len(ordinary) == 12','manifest["selected_member_count"]','"raw_object_identity_verified"',
   '"unselected_archive_members_not_inflated"','"Data compressed identity"'],
  run_mocked_main:[
   'latch["current_transfer_ordinal"] == 1','"archive_published"','"ORIGINAL_ARCHIVE_CUSTODY.json"',
   'real_read_members(raw, deadline)','real_compress_archive(raw, path, deadline)',
   'real_validate_member_metadata(members, records)','"original_archive_gzip_parts/part0000.bin"',
   '"P196_HEAD13_DATA_ARTIFACT_CUSTODY_RESULT_BASE64="'],
  test_11_main_success_latch_order_and_complete_retention:[
   '"COMPLETE_ORIGINAL_ARTIFACT_AND_DATA_GZIP_RETAINED_RAW_PENDING"','run.result["archive_member_count"] == 15',
   'run.result["selected_member_count"] == 13','len(run.hash_calls) == 2','"raw_object_gzip_decodes"'],
  test_12_main_failures_preserve_bytes_and_revoke_success:[
   '"unknown_blob"','"partial_download"','"latch_collision"','"final_hash_failure"','"late_finalization"',
   '"final_receipt_failure"','"archive_compression_failure"','"metadata_failure"','"envelope_publication_failure"',
   'if mode in ("late_finalization", "final_receipt_failure"):','"complete_receipt_success_revoked"'],
  main:[
   '"p196-head13-data-artifact-custody-synthetic12-result-v1"','len(outcomes) == 12','with deny_external_io():',
   '"source_peer": None if ctx is None else ctx.cfg["source_peer"]','"raw_object_gzip_decodes": 0']
 };
 for(const [name,tokens] of Object.entries(requirements))for(let i=0;i<tokens.length;i++)check("source_contract_"+name+"_"+i,nmap[name].includes(tokens[i]),tokens[i]);
 for(const [key,expected] of Object.entries({required_synthetic_tests:12,current_archive_transfer_ordinal:1,maximum_current_archive_requests:1,original_job_log_requests:0,Lean_invocations:0,source_invocations:0,raw_object_gzip_decodes:0,object_installations:0}))
  check("contract_scope_"+key,contract.value[key]===expected,{actual:contract.value[key],expected});
 check("contract_members13",contract.value.selected_members.length===13,contract.value.selected_members);
 check("contract_header_only2",contract.value.original_raw_member_headers_only.length===2,contract.value.original_raw_member_headers_only);
 check("main_finalize_condition_only2",nmap.test_12_main_failures_preserve_bytes_and_revoke_success.includes('if mode in ("late_finalization", "final_receipt_failure"):\n                require(run.result["finalization_failure"]'),"source author correction");
 return {schema:"p196-head13-data-fixture-static-author-comparison-v1",status:out.every(x=>x.pass)?"PASS":"FAIL",checks:out.length,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass),rows:out,execution:{Python_AST:0,Python_import:0,fixture:0,reader:0,original_endpoint:0,raw_object_decode:0,Lean:0,ref_changes:0}};
}
