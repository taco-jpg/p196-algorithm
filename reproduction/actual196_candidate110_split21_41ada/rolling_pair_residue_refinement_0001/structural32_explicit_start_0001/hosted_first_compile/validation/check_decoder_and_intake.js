function checkCurrentStructural32(arg){
 const s=arg.state,H=arg.identity,o=s.objects,f=s.files,c=s.config,old=arg.oldProjection;
 const root="/workspace/scratch/41adaf5a294f",runtime=root+"/"+c.runtime,plan=o["plan.json"],inv=o["compile_source/harness/import_inventory.json"],req=o["requirements.json"],inputs=o["compile_source/harness/execution_inputs.json"];
 const rows=[],canonical=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canonical).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";
 function ck(id,a,e){const r={id:arg.phase+"/"+id,status:canonical(a)===canonical(e)?"PASS":"FAIL",actual:a,expected:e};rows.push(r);if(arg.onRecord)arg.onRecord(r);if(r.status!=="PASS")throw Error(r.id);}
 const has=(path,text,id)=>ck(id||path+"/"+text,f[path].raw.includes(text),true),keyed=(a,key)=>Object.fromEntries(a.map(x=>[x[key],x])),pin3=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 try {
 
 const projection=o["owned_decoder/role_projection.json"],binding=o["owned_decoder/binding_contract.json"],exp=o["stdout_export_contract.json"],intake=o["original_intake_contract.json"],decoder=f["owned_decoder/decode_owned_original.js"].raw,producer=f["print_retained_diagnostics.py"].raw;
 ck("37_counts",[projection.role_count,binding.role_count,exp.role_count,intake.role_count],[37,37,37,37]);ck("unique_roles",new Set(projection.roles.map(x=>x.role)).size,37);
 for(const row of projection.roles){
  ck("contract_role/"+row.role,binding.roles[row.index],{role:row.role,javascript_path_expression:row.javascript_expression});
  ck("producer_role/"+row.role,exp.roles[row.index],{role:row.role,python_path_expression:row.python_expression,python_root:row.python_root});
  ck("decoder_literal/"+row.role,decoder.includes("['"+row.role+"',"+row.javascript_expression+"]"),true);
  ck("producer_literal/"+row.role,producer.includes("('"+row.role+"', "+row.python_expression+", "+row.python_root+")"),true);ck("role_order/"+row.role,row.index,projection.roles.indexOf(row));
 }
 ck("source_scope",binding.scope,{module:c.module,source:c.source,endpoint_count:7,endpoints:c.endpoints,accepted_dependencies:14,prospective_target_closure:15,pending_FULL_dependencies:0});
 for(const obj of [binding,exp,intake])ck("bounds/"+obj.schema,[obj.maximum_file_bytes,obj.maximum_total_bytes,obj.chunk_bytes,obj.maximum_original_utf8_bytes],[4194304,16777216,3072,67108864]);
 ck("current_decoder_pin",pin3(binding.decoder),f["owned_decoder/decode_owned_original.js"].pin);ck("current_producer_pin",pin3(binding.producer),f["print_retained_diagnostics.py"].pin);ck("source_decoder_not_invoked",binding.decoder_or_fixture_evaluated,false);
 for(const key of ["actual_provider_workspace","actual_source_commit","actual_run_id","actual_job_id","actual_attempt","actual_log_sha256","actual_log_bytes","actual_original_binding_review"])ck("unbound/"+key,binding[key],null);
 ck("intake_budgets",[intake.original_log_request_budget,intake.decoder_invocation_budget,intake.archive_read_budget],[1,1,0]);ck("header_bounds",[intake.bounded_predecoder_metadata_gate.maximum_headers,intake.bounded_predecoder_metadata_gate.maximum_header_bytes_each,intake.bounded_predecoder_metadata_gate.kind_key_order_independent],[2,8192,true]);
 ck("custody_first",intake.bounded_predecoder_metadata_gate.whole_original_UTF8_bytes_SHA256_Git_before_headers,true);ck("no_payload_gate",intake.bounded_predecoder_metadata_gate.payload_chunks_or_terminal_inspected,false);ck("decoder_function",decoder.includes("function "+c.decoder_function+"(log)"),true);
 const start=decoder.indexOf("function "+c.decoder_function),oldRaw=arg.donorFiles["owned_decoder/decode_owned_original.js"].raw,oldStart=oldRaw.indexOf("function decodeRollingPairResidueMemory");
 ck("unchanged_byte_helper_prefix",H.pinText(decoder.slice(0,start)),H.pinText(oldRaw.slice(0,oldStart)));
 ck("decoder_protocol",decoder.includes(c.protocol),true);ck("producer_protocol",producer.includes(c.protocol),true);ck("canonical_begin_order",projection.roles[0].role,"coordinator_failure");ck("canonical_terminal_role",projection.roles[36].role,"completion");
 ck("producer_sorted_keys",producer.includes("json.dumps(value, sort_keys=True, separators=(',', ':'))"),true);ck("parser_whole_UTF8_limit",decoder.includes("const MAX_ORIGINAL_LOG_UTF8_BYTES=67108864;"),true);
 return {phase:arg.phase,status:"PASS",checks:rows,subject_calls:0,old_successful_checks_replayed:0};
 } catch(e) {return {phase:arg.phase,status:"FAILED_CURRENT_METADATA_OBLIGATION",error:String(e),checks:rows,subject_calls:0,old_successful_checks_replayed:0};}
}