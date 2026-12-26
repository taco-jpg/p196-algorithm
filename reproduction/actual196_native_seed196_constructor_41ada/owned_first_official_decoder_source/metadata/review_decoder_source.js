function reviewSeed196ConstructorDecoderSources(b,H) {
  const checks=[];const check=(id,ok)=>{checks.push({id,pass:!!ok});if(!ok)throw Error(id);};
  check('exact-decoder-pin',H(b.source).sha256===b.contract.decoder_sha256&&H(b.source).bytes===b.contract.decoder_bytes);
  check('exact-producer-pin',H(b.producer).sha256===b.contract.producer_sha256&&H(b.producer).bytes===b.contract.producer_bytes);
  let f=b.parent_source;
  for(const [i,o] of b.derivation.operations.entries()){
    check('forward-count-'+i,f.split(o.from).length-1===o.count);
    f=f.split(o.from).join(o.to);
  }
  check('complete-forward',f===b.source);
  let inv=b.source;
  for(const o of b.derivation.operations.slice().reverse()){
    for(const pos of o.positions_in_output.slice().reverse()){
      check('inverse-literal-'+pos,inv.slice(pos,pos+o.to.length)===o.to);
      inv=inv.slice(0,pos)+o.from+inv.slice(pos+o.to.length);
    }
  }
  check('complete-inverse',inv===b.parent_source);
  check('parent-review-is-source-pass',JSON.parse(b.parent_review).status.startsWith('PASS_'));
  const part=(s,start,end)=>{const i=s.indexOf(start),j=end?s.indexOf(end,i+start.length):s.indexOf('\n',i);check('helper-locators-'+start,i>=0&&j>i);return s.slice(i,j);};
  const helperSpecs=[
    ['sha256Bytes','function sha256Bytes(input) {','function decode'],
    ['encode','  function encode(bytes) {','  function decode(value) {'],
    ['decode','  function decode(value) {',"  const ROOT="],
    ['sameObject','  function sameObject(a,b) {','  function header(v) {'],
    ['header','  function header(v) {',null]
  ];
  const helpers=helperSpecs.map(([name,s,e])=>{const a=part(b.parent_source,s,e),z=part(b.source,s,e);check('unchanged-helper-'+name,a===z);return {name,...H(z)};});
  const root='/workspace/scratch/41adaf5a294f',d=root+'/'+b.config.d,g=d+'/official_gate',a=g+'/transport_kernel_verification/'+b.config.group+'/attempt_0001',pkg='/home/runner/work/p196-algorithm/p196-algorithm/'+b.config.prefix;
  const constants={ROOT:root,D:d,STATE:d+'/hosted_first_official',GATE:g,ATTEMPT:a,PACKAGE:pkg,package:pkg};
  const js=b.source.slice(b.source.indexOf('  const selections=['),b.source.indexOf('  ];',b.source.indexOf('  const selections=[')));
  const py=b.producer.slice(b.producer.indexOf('    selections = ['),b.producer.indexOf('    ]',b.producer.indexOf('    selections = [')));
  const jr=[...js.matchAll(/\['([a-z_]+)',([A-Z]+)\+'([^']+)'\]/g)].map(m=>({role:m[1],path:constants[m[2]]+m[3]}));
  const pr=[...py.matchAll(/\('([a-z_]+)', ([A-Za-z]+) \/ '([^']+)', (ROOT|workspace)\)/g)].map(m=>({role:m[1],path:constants[m[2]]+'/'+m[3]}));
  check('all-25-source-roles',jr.length===25&&pr.length===25&&b.contract.fixed_roles.length===25);
  for(let i=0;i<25;i++){check('producer-decoder-role-'+i,JSON.stringify(jr[i])===JSON.stringify(pr[i]));check('contract-role-'+i,JSON.stringify(jr[i])===JSON.stringify(b.contract.fixed_roles[i]));}
  check('protocol',b.source.includes("v.schema==='"+b.contract.protocol+"'")&&b.producer.includes("'schema': '"+b.contract.protocol+"'"));
  for(const [field,value] of Object.entries({maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,original_log_acquisition_limit:1,decoder_invocation_limit:1}))check('bound-'+field,b.contract[field]===value);
  for(const field of ['original_source_commit','original_run_id','original_job_id','original_attempt','original_log_sha256','original_log_bytes','actual_decoder_binding'])check('future-null-'+field,b.contract[field]===null);
  check('exact-compile-source',b.contract.original_compiled_evidence.source_commit===b.config.original_source&&b.contract.original_compiled_evidence.run_id===b.config.original_run&&b.contract.original_compiled_evidence.job_id===b.config.original_job);
  check('no-proof-acceptance',b.contract.proof_acceptance===false&&b.contract.original_compiled_evidence.official_acceptance===false&&b.contract.source_evaluations===0&&b.contract.decoder_invocations===0&&b.contract.original_log_reads===0);
  return {schema:'p196-native-seed196-constructor-official-decoder-source-checks-v1',status:'PASS_SOURCE_METADATA_ONLY',check_count:checks.length,checks,unchanged_helpers:helpers,exact_roles:jr,decoder_invocations:0,original_log_reads:0,subject_calls:0};
}