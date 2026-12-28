return function inspectUniformDecoderSource(input,H){
 const rows=[],norm=x=>x===undefined?"<undefined>":Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;
 const eq=(id,a,b)=>rows.push({id,status:JSON.stringify(norm(a))===JSON.stringify(norm(b))?"PASS":"FAIL",actual:norm(a),expected:norm(b)});
 const E=input.envelopes,R=p=>E[p].raw,J=p=>E[p].data,decoder=R("owned_decoder/decode_owned_original.js"),producer=R("print_retained_diagnostics.py"),oldDecoder=R("history/accepted_donor_programs/owned_decoder/decode_owned_original.js"),dc=J("owned_decoder/binding_contract.json"),sc=J("stdout_export_contract.json"),rp=J("owned_decoder/role_projection.json"),intake=J("original_intake_contract.json"),plan=J("plan.json"),cfg=J("metadata/current_construction_config.json");
 const take=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i+a.length);if(i<0||j<0)throw Error("Missing text boundary: "+a);return s.slice(i,j);};
 try{
 const spans=[["sha256Bytes","function sha256Bytes(input) {","function decode"],["encode","  function encode(bytes) {","  function decode(value) {"],["decode","  function decode(value) {","  const ROOT="],["sameObject","  function sameObject(a,b) {","  function header(v)"],["header","  function header(v)","  const files="]];
 for(const [name,a,b] of spans)eq("unchanged_helper/"+name,take(decoder,a,b)===take(oldDecoder,a,b),true);
 const gate=take(decoder,"  const MAX_ORIGINAL_LOG_UTF8_BYTES","  const alphabet=");
 eq("whole_UTF8_gate/unchanged",gate===take(oldDecoder,"  const MAX_ORIGINAL_LOG_UTF8_BYTES","  const alphabet="),true);
 eq("whole_UTF8_gate/bytes",H.pinText(gate).bytes,566);
 eq("whole_UTF8_gate/before_split",decoder.indexOf("const MAX_ORIGINAL_LOG_UTF8_BYTES")<decoder.indexOf("log.split('\\n')"),true);
 eq("whole_UTF8_gate/before_JSON",decoder.indexOf("const MAX_ORIGINAL_LOG_UTF8_BYTES")<decoder.indexOf("JSON.parse("),true);
 const jsRows=[...take(decoder,"  const selections=[","\n  ];").matchAll(/^\s*\['([^']+)',([^\r\n]+)\],?$/gm)].map(m=>({role:m[1],expression:m[2]}));
 const pyRows=[...take(producer,"    selections = [","\n    ]").matchAll(/^\s*\('([^']+)', ([^,\r\n]+), ([^)\r\n]+)\),$/gm)].map(m=>({role:m[1],expression:m[2],root:m[3]}));
 eq("roles/source_count",[jsRows.length,pyRows.length,rp.roles.length,dc.roles.length,sc.roles.length],[37,37,37,37,37]);
 const v={ROOT:"/workspace/scratch/41adaf5a294f"};
 v.D=v.ROOT+"/uniform_residue_parity_data_0001/first_compile";v.STATE=v.D+"/hosted_first_compile";v.STAGING="/tmp/p196_uniform_residue_parity_data_0001_first_compile_staging/UniformResidueParityData0001/attempt_0001";v.ATTEMPT=v.D+"/compile_history/UniformResidueParityData0001/attempt_0001";v.PACKAGE="/home/runner/work/p196-algorithm/p196-algorithm/"+plan.package;v.GATE=v.D+"/official_gate";v.OFFICIAL=v.GATE+"/transport_kernel_verification/UniformResidueParityData0001/attempt_0001";
 eq("roles/current_variables",rp.variables,v);
 for(let i=0;i<rp.roles.length;i++){
  const row=rp.roles[i],id="role/"+i+"/"+row.role;
  eq(id+"/index",row.index,i);
  eq(id+"/decoder_source",jsRows[i],{role:row.role,expression:row.javascript_expression});
  eq(id+"/producer_source",pyRows[i],{role:row.role,expression:row.python_expression,root:row.python_root});
  eq(id+"/decoder_contract",dc.roles[i],{role:row.role,javascript_path_expression:row.javascript_expression});
  eq(id+"/producer_contract",sc.roles[i],{role:row.role,python_path_expression:row.python_expression,python_root:row.python_root});
  const m=/^([A-Z]+)\+'([^']+)'$/.exec(row.javascript_expression);
  eq(id+"/literal_expression",Boolean(m),true);
  eq(id+"/canonical_path",m?v[m[1]]+m[2]:null,row.canonical_expected_path);
 }
 eq("roles/unique_names",new Set(rp.roles.map(x=>x.role)).size,37);
 eq("roles/unique_paths",new Set(rp.roles.map(x=>x.canonical_expected_path)).size,37);
 eq("roles/protocols",[dc.protocol,sc.protocol,rp.protocol,intake.protocol],Array(4).fill(cfg.protocol));
 eq("decoder/protocol_literal",decoder.includes("v.schema==='"+cfg.protocol+"'"),true);
 eq("producer/protocol_literal",producer.includes("'schema': '"+cfg.protocol+"'"),true);
 for(const [k,value] of [["maximum_file_bytes",4194304],["maximum_total_bytes",16777216],["chunk_bytes",3072],["maximum_original_utf8_bytes",67108864]]){
  eq("decoder/limit/"+k,dc[k],value);eq("producer/limit/"+k,sc[k],value);eq("intake/limit/"+k,intake[k],value);
 }
 for(const s of ["v.files_planned===37","v.maximum_file_bytes===4194304","v.maximum_total_bytes===16777216","v.chunk_bytes===3072","v.bytes<=4194304&&total+v.bytes<=16777216","records.length===37","v.chunks===Math.ceil(v.bytes/3072)","active.parts.length===v.chunks&&active.bytes.length===v.bytes","pin.sha256===v.sha256&&pin.bytes===v.bytes","requireValue(begin&&!active&&end","proof_acceptance:false","original_proof_stage_status:'NOT_INFERRED'"])eq("decoder/invariant/"+s,decoder.includes(s),true);
 for(const s of ["MAX_FILE_BYTES = 4 * 1024 * 1024","MAX_TOTAL_BYTES = 16 * 1024 * 1024","CHUNK_BYTES = 3072","os.O_RDONLY | os.O_NOFOLLOW","if parent.is_symlink()","path.lstat()","stream.read(before.st_size + 1)","identity(before) != identity(after)","identity(before) != identity(current)","'REFUSED_FILE_CHANGED_BEFORE_READ'","'RETAINED_IN_ARTIFACT_ONLY_SIZE_BOUND'","'proof_status_not_inferred': True"])eq("producer/invariant/"+s,producer.includes(s),true);
 eq("producer/no_subject_launch",/\bsubprocess\b|\bexec\(|\beval\(|\bos\.system\b|\bimportlib\b/.test(producer),false);
 eq("decoder/no_subject_launch",/\bfetch\(|\btools\.|\bspawn\(|\brequire\(|\bimport\(/.test(decoder),false);
 eq("decoder/current_function",dc.function_name,cfg.decoder_function);
 eq("decoder/function_declaration",decoder.includes("function "+dc.function_name+"(log) {"),true);
 eq("decoder/current_source",dc.scope.source,input.files["compile_source/UniformResidueParityData0001.lean.txt"].pin);
 eq("decoder/ordered_endpoints",dc.scope.endpoints,plan.endpoints);
 eq("decoder/endpoint_count",dc.scope.endpoint_count,1);
 for(const k of ["actual_provider_workspace","actual_source_commit","actual_run_id","actual_job_id","actual_attempt","actual_log_sha256","actual_log_bytes","actual_original_binding_review","current_operations_commit","current_plan","current_source_manifest"])eq("decoder/unbound/"+k,dc[k],null);
 eq("decoder/workspace_not_actual",[rp.expected_workspace_is_not_actual_binding,rp.actual_workspace],[true,null]);
 eq("intake/Root_only",intake.owner,"Root");
 eq("intake/budgets",[intake.original_log_request_budget,intake.decoder_invocation_budget,intake.archive_read_budget],[1,1,0]);
 eq("intake/header_bounds",[intake.bounded_predecoder_metadata_gate.maximum_headers,intake.bounded_predecoder_metadata_gate.maximum_header_bytes_each,intake.bounded_predecoder_metadata_gate.kind_key_order_independent],[2,8192,true]);
 eq("intake/no_payload_at_gate",intake.bounded_predecoder_metadata_gate.payload_chunks_or_terminal_inspected,false);
 eq("intake/whole_before_headers",intake.bounded_predecoder_metadata_gate.whole_original_UTF8_bytes_SHA256_Git_before_headers,true);
 eq("intake/expected_success_exports",intake.expected_success_exports,34);
 eq("intake/expected_absent",intake.expected_success_absent,["coordinator_failure","restoration_failure","native_runtime_failed"]);
 eq("intake/counters",[intake.original_log_requests,intake.decoder_invocations,intake.archive_reads,intake.proof_calls],[0,0,0,0]);
 eq("decoder/not_evaluated",dc.decoder_or_fixture_evaluated,false);
 }catch(error){rows.push({id:"checker_exception",status:"FAIL",error_class:error.name,message:String(error.message)});}
 return {schema:"p196.independent.uniform_residue_parity.current_decoder_source_checks.v1",scope:"Source-only literal role/path projection, unchanged byte helpers, current bounds and future gate requirements. The decoder, producer and fixtures are not invoked.",rows,pass:rows.filter(x=>x.status==="PASS").length,fail:rows.filter(x=>x.status==="FAIL").length,decoder_calls:0,producer_calls:0,fixture_calls:0,original_calls:0,archive_calls:0,proof_calls:0,prior_validators_replayed:0};
};
