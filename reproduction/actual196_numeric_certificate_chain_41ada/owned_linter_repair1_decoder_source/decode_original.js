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
function decodeNumericCertificateChainRepair1OwnedOriginalDiagnostics(log) {
  const alphabet='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
  const requireValue=(v,m)=>{if(!v)throw Error(m);};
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
  const selections=[
  [
    "coordinator_failure",
    "/home/runner/work/p196-algorithm/p196-algorithm/reproduction/actual196_numeric_certificate_chain_41ada/hosted_linter_repair_0001/execution_evidence/failure.json"
  ],
  [
    "batch_verification",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/batch_verified.json"
  ],
  [
    "restoration_driver_log",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/hosted_fixed_batch/restoration_driver.log"
  ],
  [
    "restoration_failure",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/hosted_fixed_batch/restoration_failure.json"
  ],
  [
    "restoration_started",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/hosted_fixed_batch/restoration_started.json"
  ],
  [
    "runtime_restoration_log",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/hosted_fixed_batch/runtime_restoration.log"
  ],
  [
    "runtime_layout_receipt",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/hosted_fixed_batch/runtime_layout_receipt.json"
  ],
  [
    "download_receipt",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/hosted_fixed_batch/download_receipt.json"
  ],
  [
    "restored_inputs",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/hosted_fixed_batch/restored_inputs.json"
  ],
  [
    "native_runtime_ready",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/hosted_runtime/NATIVE_RUNTIME_READY.json"
  ],
  [
    "0_stage_started",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/00_ProfileCompactCertificateCompleteness/started.json"
  ],
  [
    "0_compile_invocation",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/00_ProfileCompactCertificateCompleteness/compile_invocation.json"
  ],
  [
    "0_compiler_log",
    "/tmp/p196_profile_numeric_certificate_chain_repair1_00_ProfileCompactCertificateCompleteness/ProfileCompactCertificateCompleteness/attempt_0001/compiler.log"
  ],
  [
    "0_compile_receipt",
    "/tmp/p196_profile_numeric_certificate_chain_repair1_00_ProfileCompactCertificateCompleteness/ProfileCompactCertificateCompleteness/attempt_0001/receipt.json"
  ],
  [
    "0_compile_mirrors",
    "/tmp/p196_profile_numeric_certificate_chain_repair1_00_ProfileCompactCertificateCompleteness/ProfileCompactCertificateCompleteness/attempt_0001/mirrors.json"
  ],
  [
    "0_object",
    "/tmp/p196_profile_numeric_certificate_chain_repair1_00_ProfileCompactCertificateCompleteness/ProfileCompactCertificateCompleteness/attempt_0001/module.olean"
  ],
  [
    "0_source_snapshot",
    "/tmp/p196_profile_numeric_certificate_chain_repair1_00_ProfileCompactCertificateCompleteness/ProfileCompactCertificateCompleteness/attempt_0001/source.lean.snapshot"
  ],
  [
    "0_official_wrapper_log",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/00_ProfileCompactCertificateCompleteness/official_wrapper.log"
  ],
  [
    "0_official_started",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/00_ProfileCompactCertificateCompleteness/official_invocation_started.json"
  ],
  [
    "0_official_plan",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/00_ProfileCompactCertificateCompleteness/official_gate/plan.json"
  ],
  [
    "0_official_invocation",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/00_ProfileCompactCertificateCompleteness/official_gate/invocations/ProfileCompactCertificateCompleteness.json"
  ],
  [
    "0_official_receipt",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/00_ProfileCompactCertificateCompleteness/official_gate/transport_kernel_verification/ProfileCompactCertificateCompleteness/attempt_0001/receipt.json"
  ],
  [
    "0_kernel_log",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/00_ProfileCompactCertificateCompleteness/official_gate/transport_kernel_verification/ProfileCompactCertificateCompleteness/attempt_0001/official_kernel_replay.log"
  ],
  [
    "0_audit_log",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/00_ProfileCompactCertificateCompleteness/official_gate/transport_kernel_verification/ProfileCompactCertificateCompleteness/attempt_0001/imported_axiom_audit.log"
  ],
  [
    "0_audit_query",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/00_ProfileCompactCertificateCompleteness/official_gate/transport_kernel_verification/ProfileCompactCertificateCompleteness/attempt_0001/AxiomAudit.lean"
  ],
  [
    "0_stage_verified",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/00_ProfileCompactCertificateCompleteness/stage_verified.json"
  ],
  [
    "1_stage_started",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/01_ProfileCheckedNumericCharacterization/started.json"
  ],
  [
    "1_compile_invocation",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/01_ProfileCheckedNumericCharacterization/compile_invocation.json"
  ],
  [
    "1_compiler_log",
    "/tmp/p196_profile_numeric_certificate_chain_repair1_01_ProfileCheckedNumericCharacterization/ProfileCheckedNumericCharacterization/attempt_0001/compiler.log"
  ],
  [
    "1_compile_receipt",
    "/tmp/p196_profile_numeric_certificate_chain_repair1_01_ProfileCheckedNumericCharacterization/ProfileCheckedNumericCharacterization/attempt_0001/receipt.json"
  ],
  [
    "1_compile_mirrors",
    "/tmp/p196_profile_numeric_certificate_chain_repair1_01_ProfileCheckedNumericCharacterization/ProfileCheckedNumericCharacterization/attempt_0001/mirrors.json"
  ],
  [
    "1_object",
    "/tmp/p196_profile_numeric_certificate_chain_repair1_01_ProfileCheckedNumericCharacterization/ProfileCheckedNumericCharacterization/attempt_0001/module.olean"
  ],
  [
    "1_source_snapshot",
    "/tmp/p196_profile_numeric_certificate_chain_repair1_01_ProfileCheckedNumericCharacterization/ProfileCheckedNumericCharacterization/attempt_0001/source.lean.snapshot"
  ],
  [
    "1_official_wrapper_log",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/01_ProfileCheckedNumericCharacterization/official_wrapper.log"
  ],
  [
    "1_official_started",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/01_ProfileCheckedNumericCharacterization/official_invocation_started.json"
  ],
  [
    "1_official_plan",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/01_ProfileCheckedNumericCharacterization/official_gate/plan.json"
  ],
  [
    "1_official_invocation",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/01_ProfileCheckedNumericCharacterization/official_gate/invocations/ProfileCheckedNumericCharacterization.json"
  ],
  [
    "1_official_receipt",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/01_ProfileCheckedNumericCharacterization/official_gate/transport_kernel_verification/ProfileCheckedNumericCharacterization/attempt_0001/receipt.json"
  ],
  [
    "1_kernel_log",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/01_ProfileCheckedNumericCharacterization/official_gate/transport_kernel_verification/ProfileCheckedNumericCharacterization/attempt_0001/official_kernel_replay.log"
  ],
  [
    "1_audit_log",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/01_ProfileCheckedNumericCharacterization/official_gate/transport_kernel_verification/ProfileCheckedNumericCharacterization/attempt_0001/imported_axiom_audit.log"
  ],
  [
    "1_audit_query",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/01_ProfileCheckedNumericCharacterization/official_gate/transport_kernel_verification/ProfileCheckedNumericCharacterization/attempt_0001/AxiomAudit.lean"
  ],
  [
    "1_stage_verified",
    "/workspace/scratch/41adaf5a294f/profile_numeric_certificate_chain/linter_repair_0001/stages/01_ProfileCheckedNumericCharacterization/stage_verified.json"
  ]
];
  const absentStatuses=['REFUSED_OUTSIDE_OWNED_ROOT','REFUSED_SYMLINK','ABSENT_FROM_THIS_EXECUTION','REFUSED_NONREGULAR',
    'RETAINED_IN_ARTIFACT_ONLY_SIZE_BOUND','READ_ERROR_ORIGINAL_ARTIFACT_REMAINS',
    'REFUSED_FILE_CHANGED_BEFORE_READ','REFUSED_FILE_CHANGED_DURING_READ'];
  function sameObject(a,b) {
    const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();
    return JSON.stringify(ak)===JSON.stringify(bk)&&ak.every(k=>JSON.stringify(a[k])===JSON.stringify(b[k]));
  }
  function header(v) {const result={...v};delete result.kind;delete result.chunks;return result;}
  const files={},records=[];
  let active=null,begin=null,end=null,frames=0,total=0;
  for(const line of log.split('\n')) {
    if(!line.includes('"kind":"OWNED_'))continue;
    const at=line.indexOf('{');
    requireValue(at===0||/^(?:\uFEFF)?\d{4}-\d\d-\d\dT[^\s]+\s+$/.test(line.slice(0,at)),'Exact diagnostic protocol line prefix');
    const v=JSON.parse(line.slice(at).trim());
    requireValue(v&&typeof v==='object'&&!Array.isArray(v),'Diagnostic object');
    requireValue(!end,'Diagnostic frame after terminal record');frames++;
    if(v.kind==='OWNED_DIAGNOSTIC_BEGIN') {
      requireValue(!begin&&!active&&records.length===0,'Unique diagnostic beginning');
      requireValue(v.schema==='p196-fixed-numeric-certificate-chain-linter-repair1-owned-original-stdout-v1'&&v.mode==='READ_ONLY_ORIGINAL_EXISTING_FILES'&&
        v.files_planned===42&&v.maximum_file_bytes===4194304&&v.maximum_total_bytes===33554432&&v.chunk_bytes===3072&&
        v.no_stage_success_inferred_from_presence_or_absence===true,'Exact frozen diagnostic scope');
      for(const k of ['proof_calls','restoration_calls','compiler_calls','checker_calls','controls','queries','network_calls','git_writes'])
        requireValue(v[k]===0,'Read-only diagnostic counter '+k);
      begin=v;
    } else if(v.kind==='OWNED_FILE_NOT_EXPORTED') {
      requireValue(begin&&!active&&records.length<42,'Sequential absent-file record');
      const expected=selections[records.length];
      requireValue(v.role===expected[0]&&v.path===expected[1]&&absentStatuses.includes(v.status),'Exact absent-file role/path/status');
      requireValue(!Object.prototype.hasOwnProperty.call(files,v.role),'No repeated file role');
      requireValue(Object.keys(v).every(k=>['kind','role','path','status','bytes','error_class'].includes(k)),'Bounded absent-file fields');
      if('bytes' in v)requireValue(Number.isSafeInteger(v.bytes)&&v.bytes>=0,'Exact absent-file size');
      if('error_class' in v)requireValue(typeof v.error_class==='string'&&/^[A-Za-z_][A-Za-z_0-9]{0,127}$/.test(v.error_class),'Bounded error class');
      records.push(header(v));
    } else if(v.kind==='OWNED_FILE_BEGIN') {
      requireValue(begin&&!active&&records.length<42,'Sequential file beginning');
      const expected=selections[records.length];
      requireValue(v.role===expected[0]&&v.path===expected[1]&&v.status==='EXACT_RAW_BYTES'&&!Object.prototype.hasOwnProperty.call(files,v.role),'Exact file role/path/status');
      requireValue(Number.isSafeInteger(v.bytes)&&v.bytes>=0&&v.bytes<=4194304&&total+v.bytes<=33554432&&/^[0-9a-f]{64}$/.test(v.sha256),'Bounded exact file identity');
      requireValue(v.chunks===Math.ceil(v.bytes/3072),'Exact file chunk count');
      requireValue(Object.keys(v).sort().join(',')==='bytes,chunks,kind,path,role,sha256,status','Exact file header fields');
      active={pin:v,parts:[],bytes:[]};
    } else if(v.kind==='OWNED_FILE_CHUNK') {
      requireValue(active&&v.role===active.pin.role&&v.index===active.parts.length&&v.index<active.pin.chunks,'Ordered diagnostic chunk');
      requireValue(Object.keys(v).sort().join(',')==='data_base64,index,kind,role','Exact chunk fields');
      const bytes=decode(v.data_base64),expected=Math.min(3072,active.pin.bytes-3072*v.index);
      requireValue(bytes.length===expected,'Exact chunk size');
      active.parts.push(v.data_base64);active.bytes.push(...bytes);
    } else if(v.kind==='OWNED_FILE_END') {
      requireValue(active&&sameObject(header(v),header(active.pin))&&v.chunks===active.pin.chunks&&
        Object.keys(v).sort().join(',')==='bytes,chunks,kind,path,role,sha256,status','Exact diagnostic end identity');
      requireValue(active.parts.length===v.chunks&&active.bytes.length===v.bytes,'Complete diagnostic file');
      const pin=sha256Bytes(active.bytes);requireValue(pin.sha256===v.sha256&&pin.bytes===v.bytes,'Raw diagnostic SHA256/size');
      let utf8=null;
      try{utf8=decodeURIComponent(active.bytes.map(b=>'%'+b.toString(16).padStart(2,'0')).join(''));}catch(_){}
      files[v.role]={path:v.path,bytes:v.bytes,sha256:v.sha256,base64:active.parts.join(''),utf8};
      records.push(header(v));total+=v.bytes;active=null;
    } else if(v.kind==='OWNED_DIAGNOSTIC_END') {
      requireValue(begin&&!active&&records.length===42,'All42 fixed diagnostic records completed');
      requireValue(v.raw_bytes_exported===total&&v.files_exported===Object.keys(files).length&&Array.isArray(v.file_records)&&v.file_records.length===42,'Exact terminal file/byte counts');
      requireValue(v.file_records.every((r,i)=>sameObject(r,records[i])),'Exact original ordered terminal inventory');
      requireValue(v.authoritative_full_bytes_remain_in_the_always_retained_original_artifact===true&&v.proof_status_not_inferred===true,'No proof inference from diagnostic records');
      for(const k of ['compiler_calls','checker_calls','restoration_calls','controls','queries','git_writes'])
        requireValue(v[k]===0,'Read-only terminal diagnostic counter '+k);
      end=v;
    } else throw Error('Unknown owned diagnostic record');
  }
  requireValue(begin&&!active&&end,'Complete original owned diagnostic protocol');
  return {schema:'p196-fixed-numeric-certificate-chain-linter-repair1-owned-original-stdout-decoding-v1',status:'PASS_EXACT_RAW_DIAGNOSTIC_BYTES_ONLY',
    frames,files,records,diagnostic_begin:begin,diagnostic_end:end,
    original_proof_stage_status:'NOT_INFERRED',proof_acceptance:false,
    artifact_downloads:0,archive_scans:0,compiler_calls:0,checker_calls:0,proof_calls:0};
}
