function sha256Bytes(input) {
  const bytes=Array.from(input);
  if(bytes.some(n=>!Number.isInteger(n)||n<0||n>255))throw Error('Invalid byte');
  const length=bytes.length;
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const ro=(n,b)=>(n>>>b)|(n<<(32-b));
  bytes.push(128);while(bytes.length%64!==56)bytes.push(0);
  const hi=Math.floor(length/536870912),lo=(length*8)>>>0;
  bytes.push((hi>>>24)&255,(hi>>>16)&255,(hi>>>8)&255,hi&255,(lo>>>24)&255,(lo>>>16)&255,(lo>>>8)&255,lo&255);
  for(let off=0;off<bytes.length;off+=64){
    const w=new Array(64);
    for(let i=0;i<16;i++)w[i]=((bytes[off+4*i]<<24)|(bytes[off+4*i+1]<<16)|(bytes[off+4*i+2]<<8)|bytes[off+4*i+3])>>>0;
    for(let i=16;i<64;i++){
      const x=w[i-15],y=w[i-2],s0=ro(x,7)^ro(x,18)^(x>>>3),s1=ro(y,17)^ro(y,19)^(y>>>10);
      w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;
    }
    let [a,b,c,d,e,f,g,z]=h;
    for(let i=0;i<64;i++){
      const t1=(z+(ro(e,6)^ro(e,11)^ro(e,25))+((e&f)^((~e)&g))+K[i]+w[i])>>>0;
      const t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
      z=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    const v=[a,b,c,d,e,f,g,z];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])>>>0;
  }
  return {sha256:h.map(n=>n.toString(16).padStart(8,"0")).join(""),bytes:length};
}
function utf8Bytes(text){const out=[];for(const ch of text){const c=ch.codePointAt(0);if(c<128)out.push(c);else if(c<2048)out.push(192|(c>>6),128|(c&63));else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return out;}
function decodeExtensionOriginalCompileRecovery(log, binding) {
  const alphabet='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
  const requireValue=(v,m)=>{if(!v)throw Error(m);};
  requireValue(typeof log==='string'&&log.length<=33554432,'Bounded new recovery log only');
  requireValue(binding&&binding.schema==='p196-extension-original-compile-recovery-log-binding-v1'&&
    binding.status==='BOUND_ACTUAL_RECOVERY_LOG_FOR_ONCE_ONLY_CUSTODY','Actual reviewed recovery binding');
  requireValue(binding.original_run===51890834209&&binding.original_job===160431638305&&
    binding.original_source==='07e82050b07ec5861925b1129f2819d006a868f6'&&
    binding.original_artifact===17889712313&&binding.original_artifact_sha256==='717a021fbd316136ee0d36073e761849b148ae8b696d8cc80100c93299406e27'&&
    binding.original_log_retries===0&&binding.previous_decoder_invocations===0,'Held original identity and no repeated intake');
  requireValue(/^[0-9a-f]{40}$/.test(binding.recovery_source)&&
    /^[0-9a-f]{64}$/.test(binding.independent_review_sha256)&&
    Number.isSafeInteger(binding.recovery_run)&&binding.recovery_run>0&&binding.recovery_run!==51890834209&&
    Number.isSafeInteger(binding.recovery_job)&&binding.recovery_job>0&&binding.recovery_job!==160431638305&&
    binding.recovery_attempt===1,'Distinct first recovery source/run/job');
  const run=binding.provider_run,job=binding.provider_job;
  requireValue(run&&run.id===binding.recovery_run&&run.head_sha===binding.recovery_source&&
    run.run_attempt===1&&run.head_branch==='research/41ada-original-numeric-extension-original-artifact-recovery1'&&
    run.path==='.github/workflows/research-41ada-original-numeric-extension-original-artifact-recovery1.yml'&&run.status==='completed'&&run.event==='push'&&
    run.repository?.full_name==='taco-jpg/p196-algorithm','Exact current recovery provider run');
  requireValue(job&&job.id===binding.recovery_job&&job.run_id===binding.recovery_run&&
    job.name==='export'&&job.status==='completed','Exact current recovery provider job');
  const logPin=sha256Bytes(utf8Bytes(log));
  requireValue(logPin.bytes<=33554432&&logPin.sha256===binding.log_sha256&&logPin.bytes===binding.log_bytes,'Exact once-acquired recovery raw log');
  function encode(bytes) {
    let s='';
    for(let i=0;i<bytes.length;i+=3) {
      const left=bytes.length-i,n=(bytes[i]<<16)|((bytes[i+1]||0)<<8)|(bytes[i+2]||0);
      s+=alphabet[(n>>>18)&63]+alphabet[(n>>>12)&63]+(left>1?alphabet[(n>>>6)&63]:'=')+(left>2?alphabet[n&63]:'=');
    }
    return s;
  }
  function decode(value) {
    requireValue(typeof value==='string'&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(value),'Canonical base64 shape');
    const out=[];
    for(let i=0;i<value.length;i+=4) {
      const a=alphabet.indexOf(value[i]),b=alphabet.indexOf(value[i+1]);
      const c=value[i+2]==='='?0:alphabet.indexOf(value[i+2]),d=value[i+3]==='='?0:alphabet.indexOf(value[i+3]);
      const n=(a<<18)|(b<<12)|(c<<6)|d;
      out.push((n>>>16)&255);if(value[i+2]!=='=')out.push((n>>>8)&255);if(value[i+3]!=='=')out.push(n&255);
    }
    requireValue(encode(out)===value,'Canonical base64 bits');
    return out;
  }
  const files={},prefix='P196_EXTENSION_COMPILE_RECOVERY ';
  const allowed=["provider/export_source_commit.json","provider/export_source_runs.json","provider/original_run.json","provider/original_artifact.json","selected_directory_metadata.json","original/compile_receipt","original/compiled_object","original/source_snapshot","original/compiler_log","original/compiled_only_report","original/native_runtime_ready","original/execution_context","original/completion","execution_receipt.json"]; let lastRole=-1;
  const limits=[262144,262144,262144,262144,65536,4194304,4194304,6994,262144,262144,65536,262144,65536,65536], minimum=[1,1,1,1,1,1,64,6994,0,1,1,1,1,1];
  const selections=[{"role":"compile_receipt","candidates":["tmp/p196_profile_original_numeric_extension_checkout_repair1_compile_staging/ProfileOriginalNumericExtension/attempt_0001/receipt.json"],"minimum_bytes":1,"maximum_bytes":4194304,"expected_sha256":null},{"role":"compiled_object","candidates":["tmp/p196_profile_original_numeric_extension_checkout_repair1_compile_staging/ProfileOriginalNumericExtension/attempt_0001/module.olean"],"minimum_bytes":64,"maximum_bytes":4194304,"expected_sha256":null},{"role":"source_snapshot","candidates":["tmp/p196_profile_original_numeric_extension_checkout_repair1_compile_staging/ProfileOriginalNumericExtension/attempt_0001/source.lean.snapshot"],"minimum_bytes":6994,"maximum_bytes":6994,"expected_sha256":"1e7f4e9d3bf0e0b5a7ab1c008f12f6371c206ed66722a0fd321e25fc7637304f"},{"role":"compiler_log","candidates":["tmp/p196_profile_original_numeric_extension_checkout_repair1_compile_staging/ProfileOriginalNumericExtension/attempt_0001/compiler.log"],"minimum_bytes":0,"maximum_bytes":262144,"expected_sha256":null},{"role":"compiled_only_report","candidates":["workspace/scratch/41adaf5a294f/profile_original_numeric_extension/checkout_repair1_compile/hosted_checkout_repair1_compile/compiled_only_report.json"],"minimum_bytes":1,"maximum_bytes":262144,"expected_sha256":null},{"role":"native_runtime_ready","candidates":["workspace/scratch/41adaf5a294f/profile_original_numeric_extension/checkout_repair1_compile/hosted_runtime/NATIVE_RUNTIME_READY.json"],"minimum_bytes":1,"maximum_bytes":65536,"expected_sha256":null},{"role":"execution_context","candidates":["home/runner/work/p196-algorithm/p196-algorithm/reproduction/actual196_profile_original_numeric_extension_41ada/hosted_checkout_repair1_compile/execution_evidence/context.json","reproduction/actual196_profile_original_numeric_extension_41ada/hosted_checkout_repair1_compile/execution_evidence/context.json"],"minimum_bytes":1,"maximum_bytes":262144,"expected_sha256":null},{"role":"completion","candidates":["home/runner/work/p196-algorithm/p196-algorithm/reproduction/actual196_profile_original_numeric_extension_41ada/hosted_checkout_repair1_compile/execution_evidence/completion.json","reproduction/actual196_profile_original_numeric_extension_41ada/hosted_checkout_repair1_compile/execution_evidence/completion.json"],"minimum_bytes":1,"maximum_bytes":65536,"expected_sha256":null}];
  let active=null,end=null,frames=0,totalBytes=0,originalBytes=0;
  for(const line of log.split('\n')) {
    const at=line.indexOf(prefix);
    if(at<0)continue;
    requireValue(at===0||/^(?:\uFEFF)?\d{4}-\d\d-\d\dT[^\s]+\s+$/.test(line.slice(0,at)),'Unexpected protocol line prefix');
    const v=JSON.parse(line.slice(at+prefix.length).trim());
    requireValue(v&&typeof v==='object'&&!Array.isArray(v),'Protocol object');
    requireValue(!end,'Frame after EXPORT_END');frames++;
    if(v.type==='FILE_BEGIN') {
      requireValue(!active&&typeof v.label==='string'&&!Object.prototype.hasOwnProperty.call(files,v.label),'Unique sequential file');
      requireValue(Number.isSafeInteger(v.bytes)&&v.bytes>=0&&v.bytes<=4194304&&/^[0-9a-f]{64}$/.test(v.sha256),'Bounded file identity');
      requireValue(v.chunks===Math.ceil(v.bytes/3072),'Exact chunk count');
      const position=allowed.indexOf(v.label); requireValue(position>=0&&position>lastRole,'Exact ordered selected export label'); lastRole=position;
      requireValue(v.bytes>=minimum[position]&&v.bytes<=limits[position],'Exact per-role byte bounds');
      totalBytes+=v.bytes;requireValue(totalBytes<=10485760,'Bounded total raw output');
      if(position>=5&&position<=12){originalBytes+=v.bytes;requireValue(originalBytes<=8388608,'Bounded original selected bodies');}
      active={pin:v,parts:[],bytes:[]};
    } else if(v.type==='FILE_CHUNK') {
      requireValue(active&&v.label===active.pin.label&&v.index===active.parts.length&&v.index<active.pin.chunks,'Ordered chunk');
      const bytes=decode(v.base64);
      const expected=Math.min(3072,active.pin.bytes-3072*v.index);
      requireValue(bytes.length===expected,'Exact chunk byte count');
      active.parts.push(v.base64);active.bytes.push(...bytes);
    } else if(v.type==='FILE_END') {
      requireValue(active&&v.label===active.pin.label&&v.bytes===active.pin.bytes&&v.sha256===active.pin.sha256&&v.origin===active.pin.origin&&v.chunks===active.pin.chunks,'End identity');
      requireValue(active.parts.length===v.chunks&&active.bytes.length===v.bytes,'Complete raw bytes');
      const pin=sha256Bytes(active.bytes);requireValue(pin.sha256===v.sha256&&pin.bytes===v.bytes,'Exact exported SHA256');
      let utf8=null;
      try {utf8=decodeURIComponent(active.bytes.map(b=>'%'+b.toString(16).padStart(2,'0')).join(''));}catch(_){}
      files[v.label]={bytes:v.bytes,sha256:v.sha256,origin:v.origin,base64:active.parts.join(''),utf8};
      active=null;
    } else if(v.type==='EXPORT_END') {
      requireValue(!active&&v.original_artifact===17889712313&&v.original_artifact_sha256==='717a021fbd316136ee0d36073e761849b148ae8b696d8cc80100c93299406e27'&&v.proof_calls===0&&v.git_write_calls===0&&v.original_proof_acceptance_inferred===false,'Exact selected-original-compile recovery final scope');
      requireValue(['PASS_SELECTED_ORIGINAL_COMPILE_BYTE_EXPORT_ONLY','INCOMPLETE_ORIGINAL_COMPILE_EXPORT_NO_PROOF_INFERENCE'].includes(v.status),'Exact exporter outcome');
      requireValue(files['execution_receipt.json']&&files['execution_receipt.json'].sha256===v.receipt_sha256,'Raw execution receipt bound');
      end=v;
    } else throw Error('Unknown protocol record');
  }
  requireValue(!active&&end,'Complete exporter log protocol');
  requireValue(Object.keys(files).length<=14,'Bounded exported-file count');
  const receipt=JSON.parse(files['execution_receipt.json'].utf8);
  requireValue(receipt.schema==='p196-extension-original-compile-recovery-execution-v1'&&
    receipt.hosted_source===binding.recovery_source&&receipt.hosted_run===binding.recovery_run&&
    receipt.hosted_attempt===1&&receipt.hosted_job_name==='export'&&receipt.status===end.status,
    'Export receipt belongs to the reviewed new recovery');
  requireValue(receipt.original_source===binding.original_source&&receipt.original_run===51890834209&&
    receipt.original_job===160431638305&&receipt.original_attempt===1&&
    receipt.original_artifact===17889712313&&receipt.original_artifact_bytes===49440317&&
    receipt.original_artifact_sha256===binding.original_artifact_sha256&&
    receipt.original_log_request_attempts===1&&receipt.original_raw_log_received===false&&
    receipt.original_decoder_invocations===0&&receipt.original_log_retries===0&&
    receipt.original_log_requests===0&&receipt.original_log_transport_cause==='UNKNOWN'&&
    receipt.unselected_body_reads===0&&receipt.proof_calls===0&&receipt.git_write_calls===0&&
    receipt.compiler_calls===0&&receipt.checker_calls===0&&receipt.restoration_calls===0&&
    receipt.control_calls===0&&receipt.query_executions===0&&receipt.reader_reruns===0&&
    receipt.original_receipt_interpretations===0&&receipt.original_receipts_reserialized===false&&
    receipt.original_proof_acceptance_inferred===false&&receipt.automatic_retry===false,
    'Custody scope and zero subject calls');
  requireValue([0,1].includes(receipt.original_archive_downloads)&&
    [0,1].includes(receipt.central_directory_reads)&&
    Number.isSafeInteger(receipt.selected_member_reads)&&receipt.selected_member_reads>=0&&receipt.selected_member_reads<=8,
    'Bounded actual recovery counters');
  if(end.status==='PASS_SELECTED_ORIGINAL_COMPILE_BYTE_EXPORT_ONLY') {
    requireValue(Object.keys(files).length===14&&allowed.every(k=>Object.prototype.hasOwnProperty.call(files,k)),
      'All fourteen success-export bodies');
    requireValue(receipt.original_archive_downloads===1&&receipt.central_directory_reads===1&&
      receipt.selected_member_reads===8&&receipt.original_archive_preserved===true&&
      receipt.original_archive_bytes===49440317&&receipt.original_archive_sha256===binding.original_artifact_sha256,
      'Complete preserved original archive and exactly eight reads');
    const directory=JSON.parse(files['selected_directory_metadata.json'].utf8);
    requireValue(directory.original_artifact===17889712313&&
      directory.original_artifact_sha256===binding.original_artifact_sha256&&
      directory.central_directory_reads===1&&directory.other_member_bodies_read===0&&
      directory.full_original_materialization===false&&directory.original_log_requests===0&&
      Number.isSafeInteger(directory.original_directory_entries)&&directory.original_directory_entries<=16384&&
      Number.isSafeInteger(directory.original_directory_files)&&directory.original_directory_files>=8&&
      Array.isArray(directory.selected_members)&&directory.selected_members.length===8&&
      Array.isArray(receipt.selected_members)&&receipt.selected_members.length===8,
      'Exact selected directory scope');
    for(let i=0;i<selections.length;i++) {
      const expected=selections[i],found=directory.selected_members[i],record=receipt.selected_members[i];
      const label='original/'+expected.role,f=files[label];
      requireValue(found.role===expected.role&&expected.candidates.includes(found.path)&&
        found.bytes===f.bytes&&record.archive_path===found.path&&record.label===label&&
        record.bytes===f.bytes&&record.sha256===f.sha256&&record.origin===f.origin,
        'Exact original selected-member custody');
      if(expected.expected_sha256!==null)requireValue(f.sha256===expected.expected_sha256,'Known accepted source bytes');
    }
    requireValue(directory.selected_total_bytes===originalBytes&&originalBytes<=8388608,'Original selected aggregate');
    const source=JSON.parse(files['provider/export_source_commit.json'].utf8);
    const listing=JSON.parse(files['provider/export_source_runs.json'].utf8);
    const old=JSON.parse(files['provider/original_run.json'].utf8);
    const artifact=JSON.parse(files['provider/original_artifact.json'].utf8);
    requireValue(source.sha===binding.recovery_source&&Array.isArray(source.parents)&&source.parents.length===1,
      'Recovery source differs from original source');
    requireValue(Array.isArray(listing.workflow_runs)&&listing.workflow_runs.some(r=>r.id===binding.recovery_run&&r.head_sha===binding.recovery_source),
      'Current recovery run observed by exporter');
    requireValue(old.id===51890834209&&old.head_sha===binding.original_source&&old.run_attempt===1&&
      old.status==='completed'&&old.conclusion==='success'&&
      artifact.id===17889712313&&artifact.size_in_bytes===49440317&&
      artifact.digest==='sha256:'+binding.original_artifact_sha256&&
      artifact.workflow_run?.id===51890834209&&artifact.workflow_run?.head_sha===binding.original_source,
      'Actual original provider identities retained without proof acceptance');
  }
  return {schema:'p196-extension-original-compile-recovery-stdout-decoding-v1',
    status:'PASS_RAW_STDOUT_BYTES_DECODED_ONLY',frames,files,exporter_end:end,
    binding:{recovery_source:binding.recovery_source,recovery_run:binding.recovery_run,
      recovery_job:binding.recovery_job,recovery_attempt:1,log_sha256:binding.log_sha256,log_bytes:binding.log_bytes},
    artifact_downloads:0,archive_scans:0,proof_calls:0,original_log_retries:0,
    original_proof_acceptance:false,original_receipt_interpretations:0};
}
