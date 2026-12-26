function verifyDecoderSource(f,H) {
  const results=[]; function need(v,label){if(!v)throw new Error(label);results.push(label);}
  const source=f['decode_owned_stdout.js'],parent=f['reference/accepted_native_decoder.js'];
  const derivation=JSON.parse(f['derivation.json']),contract=JSON.parse(f['decoder_contract.json']);
  let cursor=parent,total=0;
  for(const op of derivation.operations){
    const from=op.from,to=op.to,count=op.count;
    need(cursor.split(from).length-1===count,'literal occurrence '+results.length);
    cursor=cursor.split(from).join(to);total+=count;
  }
  need(cursor===source,'whole forward bytes');
  for(const op of [...derivation.operations].reverse()){cursor=cursor.split(op.to).join(op.from);}
  need(cursor===parent,'whole inverse bytes');
  need(derivation.operation_count===5&&derivation.replacement_count===7&&total===7,'exact five/seven operations');
  need(H(source).sha256===contract.decoder_sha256&&H(source).bytes===contract.decoder_bytes,'raw decoder identity');
  need(H(f['producer.py']).sha256===contract.producer_sha256&&H(f['producer.py']).bytes===contract.producer_bytes,'producer identity');
  need(contract.fixed_roles.length===25&&new Set(contract.fixed_roles.map(r=>r.role)).size===25,'25 exact roles');
  for(const r of contract.fixed_roles){
    need(r.path.startsWith('/workspace/scratch/41adaf5a294f/profile_original_numeric_extension/checkout_repair1_compile/')||
      r.path.startsWith('/home/runner/work/p196-algorithm/p196-algorithm/reproduction/actual196_profile_original_numeric_extension_41ada/hosted_first_official/'),'owned role '+r.role);
  }
  for(const k of ['original_source_commit','original_run_id','original_job_id','original_attempt','original_log_sha256','original_log_bytes','actual_decoder_binding'])
    need(contract[k]===null,'future official slot '+k);
  need(contract.original_compiled_evidence.run_id===51890834209&&contract.original_compiled_evidence.source_commit==='07e82050b07ec5861925b1129f2819d006a868f6'&&contract.original_compiled_evidence.original_log_requests===1&&contract.original_compiled_evidence.original_log_decodes===0&&contract.original_compiled_evidence.original_log_request_status==='UNKNOWN_NO_TEXT_TRANSPORT_CLOSED_NEVER_RETRY'&&contract.original_compiled_evidence.recovery_run_id===51895306234&&contract.original_compiled_evidence.recovery_selected_members===8&&contract.original_compiled_evidence.recovery_log_decodes===1,'compile and recovery identities remain distinct from future official');
  need(contract.maximum_file_bytes===4194304&&contract.maximum_total_bytes===16777216&&contract.chunk_bytes===3072,'unchanged bounded export');
  const intervals=[
    ['sha256Bytes','function sha256Bytes(','function decode'],
    ['encode','  function encode(','  function decode('],
    ['decode','  function decode(','  const ROOT='],
    ['sameObject','  function sameObject(','  function header('],
    ['header','  function header(','\n  for(']
  ];
  const helpers={};
  for(const [name,start,end] of intervals){
    const a=parent.indexOf(start),b=parent.indexOf(end,a+start.length),c=source.indexOf(start),d=source.indexOf(end,c+start.length);
    need(a>=0&&b>a&&c>=0&&d>c,'helper boundaries '+name);
    const old=parent.slice(a,b),current=source.slice(c,d);
    need(old===current,'unchanged helper '+name);helpers[name]=H(old);
  }
  need(contract.proof_acceptance===false&&contract.decoder_invocations===0&&contract.source_evaluations===0,'inert source only');
  return {status:'PASS_DECODER_LITERAL_SOURCE_ONLY',checks:results.length,checks_passed:results,unchanged_helpers:helpers,decoder_invocations:0,fixtures:0,original_log_reads:0,archive_reads:0,proof_calls:0};
}
