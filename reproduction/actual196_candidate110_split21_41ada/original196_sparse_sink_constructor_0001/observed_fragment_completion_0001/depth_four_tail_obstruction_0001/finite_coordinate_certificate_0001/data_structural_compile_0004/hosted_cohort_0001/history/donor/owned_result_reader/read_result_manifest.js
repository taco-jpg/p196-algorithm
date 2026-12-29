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

function readOriginal196FiniteDataResourceOptionsCompile0003ResultManifest(raw, binding) {
  const fail=m=>{throw Error(m);}, need=(v,m)=>{if(!v)fail(m);};
  const H40=/^[0-9a-f]{40}$/,H64=/^[0-9a-f]{64}$/;
  const safe=x=>Number.isSafeInteger(x)&&x>=0;
  const utf8=[];
  need(typeof raw==='string'&&raw.length<=4194304,'BOUNDED_MANIFEST_STRING');
  for(const ch of raw){
    const c=ch.codePointAt(0);need(c<0xd800||c>0xdfff,'UNPAIRED_SURROGATE');
    if(c<128)utf8.push(c);
    else if(c<2048)utf8.push(0xc0|(c>>6),0x80|(c&63));
    else if(c<65536)utf8.push(0xe0|(c>>12),0x80|((c>>6)&63),0x80|(c&63));
    else utf8.push(0xf0|(c>>18),0x80|((c>>12)&63),0x80|((c>>6)&63),0x80|(c&63));
  }
  need(utf8.length<=4194304,'MANIFEST_UTF8_CAP');
  const actualHash=sha256Bytes(utf8);
  need(binding&&binding.schema==='p196.original196_finite_data_resource_options_compile0003.actual_result_reader_binding.v1'&&
       binding.status==='ROOT_BOUND_EXACT_SAVED_RESULT_METADATA'&&
       binding.result_manifest.bytes===actualHash.bytes&&
       binding.result_manifest.sha256===actualHash.sha256&&
       H40.test(binding.result_manifest.git_blob),'WHOLE_MANIFEST_IDENTITY');
  let at=0;
  const space=()=>{while(at<raw.length&&/[\x20\t\r\n]/.test(raw[at]))at++;};
  const string=()=>{
    need(raw[at]==='"','JSON_STRING');const start=at++;
    while(at<raw.length){const c=raw[at++];if(c==='\\'){at++;continue;}if(c==='"')return JSON.parse(raw.slice(start,at));}
    fail('UNTERMINATED_JSON_STRING');
  };
  function value(){
    space();const c=raw[at];
    if(c==='"')return string();
    if(c==='{'){
      at++;space();const out=Object.create(null),seen=new Set();
      if(raw[at]==='}'){at++;return out;}
      while(true){
        space();const k=string();need(!seen.has(k),'DUPLICATE_JSON_KEY');seen.add(k);
        space();need(raw[at++]===':','JSON_COLON');out[k]=value();space();
        const end=raw[at++];if(end==='}')return out;need(end===',','JSON_OBJECT_SEPARATOR');
      }
    }
    if(c==='['){
      at++;space();const out=[];if(raw[at]===']'){at++;return out;}
      while(true){out.push(value());space();const end=raw[at++];if(end===']')return out;need(end===',','JSON_ARRAY_SEPARATOR');}
    }
    for(const [token,x]of [['true',true],['false',false],['null',null]])if(raw.slice(at,at+token.length)===token){at+=token.length;return x;}
    const found=/^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/.exec(raw.slice(at));
    need(found!==null,'JSON_VALUE');at+=found[0].length;const n=Number(found[0]);
    need(Number.isSafeInteger(n),'MANIFEST_EXACT_INTEGER');return n;
  }
  const m=value();space();need(at===raw.length,'TRAILING_JSON_DATA');
  const canonical=x=>x===null||typeof x!=='object'?JSON.stringify(x):
    Array.isArray(x)?'['+x.map(canonical).join(',')+']':
    '{'+Object.keys(x).sort().map(k=>JSON.stringify(k)+':'+canonical(x[k])).join(',')+'}';
  const same=(a,b)=>canonical(a)===canonical(b);
  const relative=p=>typeof p==='string'&&p.length>0&&!p.includes('\\')&&!p.includes('\0')&&
    !p.startsWith('/')&&p.split('/').every(x=>x&&x!=='.'&&x!=='..');
  const pin=p=>p&&safe(p.bytes)&&H64.test(p.sha256)&&H40.test(p.git_blob);
  const protocol='p196-original196-finite-data-resource-options-compile0003-owned-result-v1';
  need(m.schema==='p196.original196_finite_data_resource_options_compile0003.published_result_manifest.v1'&&m.protocol===protocol&&
       m.status==='EXACT_AVAILABLE_CUSTODY_BYTES_COPIED_PENDING_INDEPENDENT_REVIEW'&&
       m.scope_id==='original196_finite_data_resource_options_compile0003','CURRENT_STAGED_PROTOCOL');
  need(H40.test(binding.result_commit)&&H40.test(binding.result_tree)&&
       binding.result_parent===binding.actual.source_commit&&
       binding.result_prefix===m.result_prefix&&m.source_parent===binding.operations_commit,
       'RESULT_PUBLICATION_IDENTITY');
  const a=m.actual,b=binding.actual;
  need(a.candidate===b.source_commit&&a.run_id===b.run_id&&a.attempt===1&&b.attempt===1&&
       a.event==='push'&&b.event==='push'&&a.branch===b.branch&&
       a.workflow_path===b.workflow_path&&a.job_name==='finite-stages'&&
       b.job_name==='finite-stages'&&safe(b.job_id)&&b.job_id>0&&
       a.numeric_job_id===null&&a.provider_metadata_binding_pending===true,
       'CURRENT_SOURCE_RUN_JOB_SCOPE');
  need(same(m.source_control_index,binding.control_index)&&same(m.source_plan,binding.plan)&&
       same(m.stage_manifest,binding.stage_manifest)&&
       same(m.publication_contract,binding.publication_contract)&&
       same(m.stage_order,binding.stage_order)&&m.stage_order.length===1,
       'FROZEN_SOURCE_STAGE_BINDINGS');
  need(m.part_bytes===1048576&&m.maximum_files===2048&&m.maximum_total_bytes===1140850688&&
       Array.isArray(m.files)&&m.files.length===m.file_count&&m.file_count<=2048&&
       safe(m.total_bytes)&&m.total_bytes<=1140850688,'FILE_MAP_BOUNDS');
  need(m.complete_available_directory_inventory===true&&Array.isArray(m.root_inventory)&&
       m.root_inventory.length===3&&
       same(m.root_inventory.map(x=>({label:x.label,path:x.path})),binding.root_inventory),
       'EXACT_AVAILABLE_ROOT_INVENTORY');
  for(const r of m.root_inventory)need(typeof r.present==='boolean'&&safe(r.file_count)&&
       (r.present||r.file_count===0),'EXPLICIT_ROOT_ABSENCE');
  const paths=new Set(),parts=new Map(),stages=Array.from({length:1},(_,i)=>({
    ordinal:i+1,module:m.stage_order[i].module,available_paths:[],status:'RAW_AVAILABILITY_ONLY_NOT_SEMANTICALLY_REVIEWED'}));
  let total=0;
  for(const f of m.files){
    need(relative(f.path)&&/^(work|wrapper|restoration)\//.test(f.path)&&!paths.has(f.path)&&
         safe(f.bytes)&&H64.test(f.sha256)&&H40.test(f.computed_git_blob)&&
         f.semantic_acceptance===false&&Array.isArray(f.parts)&&f.parts.length>0,'EXACT_LOGICAL_FILE');
    paths.add(f.path);total+=f.bytes;need(total<=1140850688,'TOTAL_FILE_BOUND');
    let offset=0;
    for(let i=0;i<f.parts.length;i++){
      const p=f.parts[i];need(pin(p)&&p.ordinal===i+1&&p.offset===offset&&p.bytes<=1048576&&
        p.path==='parts/'+p.git_blob+'.raw'&&
        (i===f.parts.length-1||p.bytes===1048576)&&
        (p.bytes>0||(f.bytes===0&&f.parts.length===1)),'ORDERED_PART_LAYOUT');
      if(parts.has(p.path))need(same(parts.get(p.path),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),'REPEATED_PART_CONFLICT');
      else parts.set(p.path,{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
      offset+=p.bytes;
    }
    need(offset===f.bytes,'PARTS_SUM_TO_WHOLE');
    if(f.parts.length===1)need(f.representation==='WHOLE_GIT_BLOB'&&f.git_blob===f.parts[0].git_blob&&
      f.computed_git_blob===f.git_blob&&f.sha256===f.parts[0].sha256,'ACTUAL_WHOLE_GIT_BLOB');
    else need(f.representation==='ORDERED_GIT_PARTS'&&f.git_blob===null,'NO_FICTITIOUS_WHOLE_GIT_CUSTODY');
    const match=/^work\/custody\/stages\/([0-9]{2})\//.exec(f.path);
    if(match){const n=Number(match[1]);need(n>=1&&n<=1,'STAGE_PATH_RANGE');stages[n-1].available_paths.push(f.path);}
  }
  need(total===m.total_bytes&&parts.size===m.unique_part_blobs,'EXACT_TOTALS');
  for(const r of m.root_inventory)need(
       m.files.filter(f=>f.path.startsWith(r.label+'/')).length===r.file_count,
       'ROOT_FILE_COUNT');
  need(m.root_inventory.reduce((n,r)=>n+r.file_count,0)===m.file_count,'ROOT_TOTAL_COUNT');
  need(m.semantic_stage_result_inferred===false&&m.Root_FULL===false&&
       m.subject_calls_by_publisher===0&&m.archive_acquisitions===1&&
       m.artifact_metadata_GETs===1&&m.signed_body_GETs===1&&m.ref_mutations===0&&
       m.old_scopes_reentered===false&&m.complete_work_root_included===true&&
       m.oversize_or_missing_subject_outputs_never_accepted===true&&
       m.full_object_git_custody_only_when_single_actual_blob===true,'NO_INFERRED_ACCEPTANCE');
  need(m.export_job_name==='publish-custody'&&m.export_numeric_job_id===null&&
       binding.export_job_name==='publish-custody'&&safe(binding.export_job_id)&&
       binding.export_job_id>0&&binding.export_job_id!==b.job_id,
       'SEPARATE_EXPORT_PROVIDER_JOB_BINDING');
  const x=m.snapshot_import,q=m.subject_snapshot_manifest;
  need(x&&x.schema==='p196.third.staged.snapshot_import_receipt.v1'&&
       x.status==='COMPLETE_OPAQUE_BYTE_CUSTODY_NO_PROOF_ACCEPTANCE'&&
       same(x.binding,binding.snapshot_binding)&&same(x.artifact,binding.snapshot_artifact)&&
       same(x.snapshot_manifest,q)&&same(q,binding.subject_snapshot_manifest)&&
       same(x.attempted_GETs,{metadata_GET:1,archive_API_GET:1,signed_redirect_GET:1})&&
       x.files===m.file_count&&x.payload_bytes===m.total_bytes&&
       x.subject_calls===0&&x.Git_mutations===0&&x.whole_archive_retained===true&&
       x.numeric_job_ids_pending_Root_provider_binding===true,
       'EXACT_OPAQUE_SNAPSHOT_TRANSFER_BINDING');
  need(q&&safe(q.bytes)&&q.bytes>0&&q.bytes<=4194304&&H64.test(q.sha256)&&
       H40.test(q.computed_git_blob)&&typeof m.snapshot_manifest_raw_utf8==='string'&&
       m.snapshot_manifest_raw_utf8.length<=4194304,'EMBEDDED_SNAPSHOT_MANIFEST_BOUND');
  const snapshotBytes=[];
  for(const ch of m.snapshot_manifest_raw_utf8){
    const c=ch.codePointAt(0);need(c<0xd800||c>0xdfff,'SNAPSHOT_UNPAIRED_SURROGATE');
    if(c<128)snapshotBytes.push(c);
    else if(c<2048)snapshotBytes.push(0xc0|(c>>6),0x80|(c&63));
    else if(c<65536)snapshotBytes.push(0xe0|(c>>12),0x80|((c>>6)&63),0x80|(c&63));
    else snapshotBytes.push(0xf0|(c>>18),0x80|((c>>12)&63),0x80|((c>>6)&63),0x80|(c&63));
  }
  const snapshotHash=sha256Bytes(snapshotBytes);
  need(snapshotHash.bytes===q.bytes&&snapshotHash.sha256===q.sha256,
       'EXACT_EMBEDDED_SUBJECT_MANIFEST_BYTES');
  need(binding.snapshot_binding.scope==='original196_finite_data_resource_options_compile0003'&&
       binding.snapshot_binding.candidate_sha===b.source_commit&&
       binding.snapshot_binding.source_parent_sha===binding.operations_commit&&
       binding.snapshot_binding.run_id===b.run_id&&binding.snapshot_binding.run_attempt===1&&
       binding.snapshot_binding.control_index_sha256===binding.control_index.sha256&&
       binding.snapshot_binding.subject_job_key==='finite-stages'&&
       binding.snapshot_binding.export_job_key==='publish-custody'&&
       safe(x.artifact.bytes)&&x.artifact.bytes>0&&x.artifact.bytes<=1207959552&&
       x.artifact.name==='p196-original196-finite-data-resource-options-compile0003-snapshot-'+b.run_id+'-1'&&
       H64.test(x.artifact.sha256)&&safe(x.artifact.id)&&x.artifact.id>0,
       'CURRENT_SNAPSHOT_ACTUAL_TUPLE');
  need(same(m.Root_copy_reservation,binding.Root_copy_reservation)&&
       same(m.Root_publication_reservation,binding.Root_publication_reservation)&&
       pin(binding.Root_copy_reservation)&&pin(binding.Root_publication_reservation),
       'SEPARATE_RESERVED_COPY_AND_PUBLICATION');
  return {schema:'p196.original196_finite_data_resource_options_compile0003.result_locator_reading.v1',
    status:'PASS_MANIFEST_IDENTITY_AND_EXACT_PART_LOCATORS_ONLY',
    protocol,actual:binding.actual,result_commit:binding.result_commit,
    result_tree:binding.result_tree,result_prefix:m.result_prefix,
    manifest_identity:{...actualHash,git_blob:binding.result_manifest.git_blob},
    snapshot_import:m.snapshot_import,subject_snapshot_manifest:q,
    snapshot_manifest_raw_utf8:m.snapshot_manifest_raw_utf8,
    files:m.files,root_inventory:m.root_inventory,parts:[...parts].map(([path,p])=>({path,...p})),stages,
    raw_file_bytes_verified:false,ordered_whole_objects_verified:false,
    independent_per_stage_actual_review_pending:true,Root_FULL:false,
    compiler_calls:0,kernel_calls:0,source_predicate_calls:0,search_calls:0,
    original_requests:0,archive_requests:0,ref_mutations:0};
}
