function metadataSha256Sequential(length,nextByte) {
  if(!Number.isSafeInteger(length)||length<0||length>134217728||typeof nextByte!=='function')throw Error('Bounded metadata byte source');
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const ro=(n,b)=>(n>>>b)|(n<<(32-b));
  const hi=Math.floor(length/536870912),lo=(length*8)>>>0;
  const tail=[(hi>>>24)&255,(hi>>>16)&255,(hi>>>8)&255,hi&255,(lo>>>24)&255,(lo>>>16)&255,(lo>>>8)&255,lo&255];
  const paddedLength=Math.ceil((length+9)/64)*64;
  function byteAt(i){
    if(i<length){const value=nextByte();if(!Number.isInteger(value)||value<0||value>255)throw Error('Invalid metadata byte');return value;}
    if(i===length)return 128;
    return i<paddedLength-8?0:tail[i-(paddedLength-8)];
  }
  for(let off=0;off<paddedLength;off+=64){
    const w=new Array(64);
    for(let i=0;i<16;i++)w[i]=((byteAt(off+4*i)<<24)|(byteAt(off+4*i+1)<<16)|(byteAt(off+4*i+2)<<8)|byteAt(off+4*i+3))>>>0;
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
function decodeSparseSafetySink0001FirstCompileDiagnostics(log,binding) {
  const MiB=1048576,MAX_ORIGINAL=128*MiB,MAX_DIRECTORY=64*MiB,MAX_VIRTUAL=MiB;
  const MAX_TOTAL=65*MiB,MAX_FILE=16*MiB,MAX_FILES=128,MAX_ENTRIES=256,MAX_PATH=512;
  const MAX_ERRORS=128,CHUNK=3072,MAX_RECORD=8192,MAX_CHUNK_RECORD=4608,MAX_PROTOCOL=112*MiB;
  const MAX_CHUNK_FRAMES=22315,MAX_METADATA_FRAMES=261,MAX_PREFIX=128;
  const PROTOCOL='p196-sparse-safety-sink-0001-first-compile-owned-stdout-v1';
  const SCOPE='sparse-safety-sink-0001-first-compile';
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
  const object=v=>v!==null&&typeof v==='object'&&!Array.isArray(v);
  const hex=(v,n)=>typeof v==='string'&&new RegExp('^[0-9a-f]{'+n+'}$').test(v);
  const integer=(v,cap)=>Number.isSafeInteger(v)&&v>=0&&v<=cap;
  const decimal=v=>typeof v==='string'&&/^[1-9][0-9]*$/.test(v);
  const same=(a,b)=>{
    if(a===b)return true;
    if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>same(v,b[i]));
    if(!object(a)||!object(b))return false;
    const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();
    return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&same(a[k],b[k]));
  };
  function keys(v,expected){
    requireValue(object(v)&&same(Object.keys(v).sort(),expected.slice().sort()),'Exact object fields');
  }
  function safePath(value){
    return typeof value==='string'&&value.length>0&&value.length<=MAX_PATH&&
      /^[\x20-\x7e]+$/.test(value)&&!value.includes('\\')&&!value.startsWith('/')&&
      value.split('/').every(p=>p!==''&&p!=='.'&&p!=='..');
  }
  function utf8Length(value){
    let n=0;
    for(const point of value){
      const code=point.codePointAt(0);
      requireValue(code<0xD800||code>0xDFFF,'No unpaired UTF8 surrogate');
      n+=code<=0x7f?1:code<=0x7ff?2:code<=0xffff?3:4;
      requireValue(n<=MAX_ORIGINAL,'Whole original UTF8 bound');
    }
    return n;
  }
  function utf8Reader(value){
    let at=0,pending=[],position=0;
    return function(){
      if(position<pending.length)return pending[position++];
      requireValue(at<value.length,'UTF8 source exhaustion');
      const code=value.codePointAt(at);at+=code>0xffff?2:1;
      pending=code<=0x7f?[code]:code<=0x7ff?[0xc0|(code>>>6),0x80|(code&63)]:
        code<=0xffff?[0xe0|(code>>>12),0x80|((code>>>6)&63),0x80|(code&63)]:
        [0xf0|(code>>>18),0x80|((code>>>12)&63),0x80|((code>>>6)&63),0x80|(code&63)];
      position=1;return pending[0];
    };
  }
  function bytePin(bytes,length=bytes.length){
    let at=0;return metadataSha256Sequential(length,()=>bytes[at++]);
  }
  function boundedAscii(raw,cap){
    requireValue(raw.length<=cap&&/^[\x09\x0a\x0d\x20-\x7e]*$/.test(raw),'Bounded ASCII diagnostic JSON');
  }
  const files=Object.create(null),records=[],errors=[];
  let original=null,begin=null,end=null,abort=null,active=null,inventory=null;
  let frames=0,chunkFrames=0,metadataFrames=0,protocolBytes=0,framedBytes=0,total=0;
  let originalVerified=false,bindingVerified=false;
  function outcome(status,complete){
    let partial=null;
    if(active&&active.offset>0&&!Object.prototype.hasOwnProperty.call(files,active.pin.role)){
      partial={role:active.pin.role,path:active.pin.path,status:'VERIFIED_CHUNK_PREFIX_ONLY',
        bytes:active.offset,sha256:bytePin(active.bytes,active.offset).sha256,
        base64:active.parts.join(''),expected_whole:{bytes:active.pin.bytes,sha256:active.pin.sha256},
        whole_identity_verified:false};
    }
    return {schema:'p196.sparse_safety_sink0001.first_compile.decoded_stdout.v1',status,
      complete_admitted_directory_bytes:complete,files,records,partial_file:partial,inventory,
      diagnostic_begin:begin,diagnostic_end:end,diagnostic_abort:abort,errors,
      original_identity:original,original_identity_verified:originalVerified,binding_fields_verified:bindingVerified,
      frames,chunk_frames:chunkFrames,metadata_frames:metadataFrames,protocol_bytes:protocolBytes,
      framed_protocol_bytes_including_prefix:framedBytes,raw_bytes_preserved:total,
      maximum_original_bytes:MAX_ORIGINAL,maximum_directory_bytes:MAX_DIRECTORY,
      maximum_virtual_inventory_bytes:MAX_VIRTUAL,maximum_total_bytes:MAX_TOTAL,
      raw_binary_encoding:'canonical_base64',direct_whole_git_blob_claimed:false,
      decoder_calls:1,producer_calls:0,compiler_calls:0,kernel_calls:0,restoration_calls:0,
      original_provider_calls:0,archive_calls:0,network_calls:0,file_writes:0,git_writes:0,
      compilation_acceptance_inferred:false,object_acceptance_inferred:false,proof_acceptance_inferred:false,
      archive_required_for_complete_diagnostics:false,
      incomplete_payload_requires_separate_disposition:!complete};
  }
  try {
    requireValue(object(binding)&&binding.schema==='p196.sparse_safety_sink0001.first_compile.actual_decoder_binding.v1'&&
      binding.status==='READY_FOR_ONE_SAVED_ORIGINAL_DECODE','Current typed decoder binding');
    requireValue(binding.protocol===PROTOCOL&&binding.compile_scope_id===SCOPE,'Exact binding protocol and scope');
    requireValue(object(binding.original)&&integer(binding.original.bytes,MAX_ORIGINAL)&&binding.original.bytes>0&&
      hex(binding.original.sha256,64)&&hex(binding.original.git_blob,40)&&hex(binding.original.custody_commit,40)&&
      safePath(binding.original.path),'Exact saved whole-original identity');
    requireValue(object(binding.actual_environment),'Actual environment binding');
    const actual=binding.actual_environment;
    keys(actual,['candidate_sha','run_id','attempt','event','branch','repository','logical_job']);
    requireValue(hex(actual.candidate_sha,40)&&decimal(actual.run_id)&&actual.attempt==='1'&&actual.event==='push'&&
      actual.branch==='research/41ada-sparse-safety-sink-0001-first-compile'&&
      actual.repository==='taco-jpg/p196-algorithm'&&actual.logical_job==='compile-sparse-safety-sink','Exact actual workflow tuple');
    requireValue(decimal(binding.provider_job_id)&&binding.provider_status==='completed'&&
      ['success','failure','cancelled','timed_out','action_required','neutral','skipped','stale'].includes(binding.provider_conclusion)&&
      hex(binding.provider_metadata_commit,40)&&hex(binding.provider_run_sha256,64)&&hex(binding.provider_jobs_sha256,64),
      'Saved complete provider metadata binding; conclusion is not proof status');
    requireValue(binding.output_directory==='/home/runner/work/_temp/p196-sparse-safety-sink-0001-first-compile-output',
      'Exact owned hosted output directory');
    requireValue(object(binding.expected_context),'Current source and authorization context');
    const context=binding.expected_context;
    const hashes=['transport_plan_sha256','compile_plan_sha256','producer_sha256','decoder_sha256','coordinator_sha256',
      'import_inventory_sha256','compile_authorization_sha256','transport_authorization_sha256',
      'Root_source_API_sha256','partial_import_adoption_sha256','dependency_gate_sha256','current_context_FULL_sha256','current_sparse_FULL_sha256'];
    keys(context,[...hashes,'Root_reservation_commit','candidate_controls_parent','accepted_context_authority_commit','source_API_authority_commit','current_context_FULL_commit','current_sparse_FULL_commit']);
    for(const key of hashes)requireValue(hex(context[key],64),'Exact current context hash '+key);
    for(const key of ['Root_reservation_commit','candidate_controls_parent','accepted_context_authority_commit','source_API_authority_commit','current_context_FULL_commit','current_sparse_FULL_commit'])
      requireValue(hex(context[key],40),'Exact current context commit '+key);
    requireValue(context.accepted_context_authority_commit==='0b748778c156c8e2d34e9bb48d6e87e6c22fd51d'&&
      context.source_API_authority_commit==='f28cc20c631dc4b221b79bbf1a9e3ae91e1512f5'&&
      context.current_sparse_FULL_commit==='f1a9a548cb3319e5c6a071ca57fd774472dbd3d4',
      'Exact accepted dependency authority remains separate from current operations');
    requireValue(Array.isArray(binding.expected_output_paths)&&binding.expected_output_paths.length===35&&
      binding.expected_output_paths.every(safePath)&&
      same(binding.expected_output_paths,[...new Set(binding.expected_output_paths)].sort()),'Exact expected 35 output paths');
    requireValue(object(binding.gate)&&binding.gate.whole_identity_verified===true&&binding.gate.headers_observed===2&&
      binding.gate.maximum_header_bytes===8192&&binding.gate.first_role==='directory_inventory'&&
      hex(binding.gate.postcustody_review_sha256,64)&&hex(binding.gate.observer_receipt_sha256,64)&&
      hex(binding.gate.Root_decoder_reservation_commit,40),'Accepted bounded postcustody and separate Root decoder reservation');
    requireValue(object(binding.allowances)&&same(binding.allowances,{
      original_invocations:1,observer_invocations:1,decoder_invocations_before:0,decoder_limit:1,
      archive_limit:0,archive_invocations:0,original_closed:true,observer_closed:true,automatic_retry:false}),
      'One separately reserved current decoder; old scopes stay closed');
    bindingVerified=true;
    requireValue(typeof log==='string'&&log.length<=MAX_ORIGINAL,'Bounded complete saved original string');
    const length=utf8Length(log);
    original=metadataSha256Sequential(length,utf8Reader(log));
    requireValue(original.bytes===binding.original.bytes&&original.sha256===binding.original.sha256,
      'Whole original identity must match before any frame observation');
    original={...original,git_blob_supplied_by_custody:binding.original.git_blob,
      custody_commit:binding.original.custody_commit,path:binding.original.path};
    originalVerified=true;
    function checkInventory(v){
      keys(v,['schema','directory','directory_state','inventory_complete','snapshot_stable','controls_admitted',
        'entries','entry_count','files','regular_file_count','captured_file_count','captured_directory_bytes',
        'absent_expected_paths','expected_paths_available','errors','errors_truncated','complete_directory_bytes',
        'admitted_complete_diagnostic','artifact_required_for_omitted_bytes','compile_or_proof_status_inferred']);
      requireValue(v.schema==='p196.sparse_safety_sink0001.first_compile.directory_inventory.v1'&&
        v.directory===begin.directory&&['ABSENT','PRESENT','REFUSED_ROOT','UNAVAILABLE'].includes(v.directory_state),
        'Exact inventory schema and directory boundary');
      const bools=['inventory_complete','snapshot_stable','controls_admitted','expected_paths_available',
        'errors_truncated','complete_directory_bytes','admitted_complete_diagnostic',
        'artifact_required_for_omitted_bytes','compile_or_proof_status_inferred'];
      for(const key of bools)requireValue(typeof v[key]==='boolean','Typed inventory flag '+key);
      requireValue(v.controls_admitted===begin.controls_admitted&&!v.compile_or_proof_status_inferred,
        'Inventory source admission and no proof inference');
      requireValue(Array.isArray(v.entries)&&v.entries.length<=MAX_ENTRIES&&v.entry_count===v.entries.length,
        'Bounded complete directory entry list');
      let previous=null,regular=0;
      const paths=new Set(),capturedEntries=new Map();
      for(const row of v.entries){
        requireValue(object(row)&&safePath(row.path)&&!paths.has(row.path)&&
          (previous===null||previous<row.path),'Unique ordered directory paths');
        previous=row.path;paths.add(row.path);
        requireValue(['DIRECTORY','REGULAR','SYMLINK','NONREGULAR'].includes(row.type)&&
          typeof row.observed_bytes_decimal==='string'&&/^(?:0|[1-9][0-9]*)$/.test(row.observed_bytes_decimal),
          'Typed entry and exact decimal size');
        if(row.type==='REGULAR'){
          regular++;
          if(row.capture_status==='EXACT_RAW_BYTES'){
            keys(row,['path','type','observed_bytes_decimal','capture_status','export_role']);
            requireValue(/^file_[0-9]{4}$/.test(row.export_role)&&!capturedEntries.has(row.export_role),
              'Unique captured entry role');
            capturedEntries.set(row.export_role,row);
          }else{
            keys(row,['path','type','observed_bytes_decimal','capture_status']);
            requireValue(row.capture_status==='NOT_CAPTURED_EXPLICIT_BOUNDARY','Explicit file capture boundary');
          }
        }else keys(row,['path','type','observed_bytes_decimal']);
      }
      requireValue(v.regular_file_count===regular&&Array.isArray(v.files)&&v.files.length<=MAX_FILES&&
        v.captured_file_count===v.files.length&&capturedEntries.size===v.files.length&&
        begin.files_planned===v.files.length+1,'Exact inventory file counts');
      let sum=0,priorPath=null;
      for(let i=0;i<v.files.length;i++){
        const row=v.files[i];keys(row,['role','path','bytes','sha256','chunks']);
        requireValue(row.role==='file_'+String(i).padStart(4,'0')&&safePath(row.path)&&
          (priorPath===null||priorPath<row.path)&&integer(row.bytes,MAX_FILE)&&hex(row.sha256,64)&&
          row.chunks===Math.ceil(row.bytes/CHUNK),'Ordered bounded inventory file identity');
        priorPath=row.path;sum+=row.bytes;
        const entry=capturedEntries.get(row.role);
        requireValue(entry&&entry.path===row.path&&entry.observed_bytes_decimal===String(row.bytes),
          'Captured file has matching observed directory entry');
      }
      requireValue(sum<=MAX_DIRECTORY&&v.captured_directory_bytes===sum,'Exact captured directory total');
      requireValue(Array.isArray(v.absent_expected_paths)&&v.absent_expected_paths.every(safePath)&&
        same(v.absent_expected_paths,[...new Set(v.absent_expected_paths)].sort()),'Ordered explicit absences');
      if(v.expected_paths_available)
        requireValue(same(v.absent_expected_paths,binding.expected_output_paths.filter(p=>!paths.has(p))),
          'Every expected absent path recorded');
      else requireValue(v.absent_expected_paths.length===0&&!v.controls_admitted,'Unavailable expected inventory is explicit');
      requireValue(Array.isArray(v.errors)&&v.errors.length<=MAX_ERRORS,'Bounded error boundaries');
      for(const error of v.errors){
        keys(error,['path','code','detail']);
        requireValue(typeof error.path==='string'&&error.path.length<=MAX_PATH&&
          typeof error.code==='string'&&/^[A-Z][A-Z_0-9]*$/.test(error.code)&&
          typeof error.detail==='string'&&Array.from(error.detail).length<=512,'Exact error record shape');
      }
      const nonregular=v.entries.some(r=>r.type!=='DIRECTORY'&&r.type!=='REGULAR');
      const complete=v.inventory_complete&&v.snapshot_stable&&regular===v.files.length&&!nonregular;
      requireValue(v.complete_directory_bytes===complete&&v.artifact_required_for_omitted_bytes===!complete,
        'No omitted bytes hidden by completeness flag');
      requireValue(v.admitted_complete_diagnostic===(complete&&v.controls_admitted&&!v.errors.length&&!v.errors_truncated),
        'Exact complete diagnostic admission');
      if(v.inventory_complete)requireValue(!v.errors_truncated,'Complete inventory cannot omit error boundaries');
      if(v.directory_state==='ABSENT')requireValue(v.entries.length===0&&v.files.length===0,'Absent directory is empty, not successful');
      if(v.directory_state==='UNAVAILABLE'||v.directory_state==='REFUSED_ROOT')
        requireValue(!v.complete_directory_bytes,'Unavailable directory cannot be complete');
      return v;
    }
    const fileKeys=['kind','role','path','origin','status','bytes','sha256','chunks'];
    const counters=['proof_calls','compiler_calls','kernel_calls','restoration_calls','network_calls','file_writes','git_writes'];
    for(let offset=0;offset<log.length;){
      const nl=log.indexOf('\n',offset),stop=nl<0?log.length:nl;
      let line=log.slice(offset,stop);
      offset=nl<0?log.length:nl+1;
      if(!/"kind"\s*:\s*"OWNED_/.test(line))continue;
      const originalLineLength=line.length+(nl<0?0:1);
      if(line.endsWith('\r'))line=line.slice(0,-1);
      const brace=line.indexOf('{');
      requireValue(brace>=0,'Protocol JSON boundary');
      const prefix=line.slice(0,brace);
      requireValue(utf8Length(prefix)<=MAX_PREFIX&&
        (prefix===''||/^(?:\uFEFF)?\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z\s+$/.test(prefix)),
        'Exact bounded provider timestamp prefix');
      const json=line.slice(brace);
      boundedAscii(json,MAX_RECORD);
      const v=JSON.parse(json);
      requireValue(object(v)&&typeof v.kind==='string','Owned protocol object');
      const isChunk=v.kind==='OWNED_FILE_CHUNK',lineCap=isChunk?MAX_CHUNK_RECORD:MAX_RECORD;
      requireValue(json.length+1<=lineCap,'Per-frame bound includes produced LF');
      requireValue(!end&&!abort,'No protocol frame after terminal or abort');
      frames++;protocolBytes+=json.length+1;
      framedBytes+=originalLineLength-prefix.length+utf8Length(prefix);
      if(isChunk)chunkFrames++;else metadataFrames++;
      requireValue(chunkFrames<=MAX_CHUNK_FRAMES&&metadataFrames<=MAX_METADATA_FRAMES&&
        protocolBytes<=MAX_PROTOCOL&&framedBytes<=MAX_ORIGINAL,'Exact cumulative protocol bounds');
      if(v.kind==='OWNED_DIAGNOSTIC_BEGIN'){
        keys(v,['kind','protocol','mode','compile_scope_id','actual_environment','context','directory','files_planned',
          'maximum_directory_bytes','maximum_virtual_inventory_bytes','maximum_total_bytes','maximum_file_bytes',
          'maximum_files','maximum_entries','maximum_path_bytes','maximum_errors','chunk_bytes',
          'maximum_record_bytes','maximum_chunk_record_bytes','maximum_protocol_bytes','maximum_original_bytes',
          'maximum_chunk_frames','maximum_metadata_frames','controls_admitted',...counters,'no_success_inferred']);
        requireValue(!begin&&!active&&records.length===0&&frames===1,'Unique first protocol header');
        const fixed={protocol:PROTOCOL,mode:'READ_ONLY_SPARSE_FIRST_COMPILE_OUTPUT',compile_scope_id:SCOPE,
          maximum_directory_bytes:MAX_DIRECTORY,maximum_virtual_inventory_bytes:MAX_VIRTUAL,
          maximum_total_bytes:MAX_TOTAL,maximum_file_bytes:MAX_FILE,maximum_files:MAX_FILES,
          maximum_entries:MAX_ENTRIES,maximum_path_bytes:MAX_PATH,maximum_errors:MAX_ERRORS,chunk_bytes:CHUNK,
          maximum_record_bytes:MAX_RECORD,maximum_chunk_record_bytes:MAX_CHUNK_RECORD,
          maximum_protocol_bytes:MAX_PROTOCOL,maximum_original_bytes:MAX_ORIGINAL,
          maximum_chunk_frames:MAX_CHUNK_FRAMES,maximum_metadata_frames:MAX_METADATA_FRAMES,no_success_inferred:true};
        for(const [key,value]of Object.entries(fixed))requireValue(v[key]===value,'Frozen protocol field '+key);
        for(const key of counters)requireValue(v[key]===0,'Read-only producer counter '+key);
        requireValue(same(v.actual_environment,binding.actual_environment)&&typeof v.controls_admitted==='boolean'&&
          integer(v.files_planned,MAX_FILES+1)&&v.files_planned>=1,'Current actual and planned file count');
        requireValue(v.directory===binding.output_directory||(!v.controls_admitted&&v.directory===null),
          'Owned output directory or explicit unavailable boundary');
        requireValue(v.controls_admitted?same(v.context,binding.expected_context):v.context===null,
          'Exact current admitted context or explicit control failure');
        begin=v;
      }else if(v.kind==='OWNED_FILE_BEGIN'){
        keys(v,fileKeys);
        requireValue(begin&&!active&&records.length<begin.files_planned,'Sequential file beginning');
        let expected;
        if(records.length===0){
          expected={role:'directory_inventory',path:'@producer/directory_inventory.json',origin:'GENERATED_READ_ONLY_METADATA'};
          requireValue(integer(v.bytes,MAX_VIRTUAL),'Virtual inventory size');
        }else{
          requireValue(inventory,'Whole validated inventory precedes directory bytes');
          const row=inventory.files[records.length-1];
          requireValue(row,'No unlisted file role');
          expected={...row,origin:'EXISTING_DIRECTORY_FILE'};
        }
        for(const [key,value]of Object.entries(expected))requireValue(v[key]===value,'Exact file binding '+key);
        requireValue(v.status==='EXACT_RAW_BYTES'&&integer(v.bytes,MAX_FILE)&&hex(v.sha256,64)&&
          v.chunks===Math.ceil(v.bytes/CHUNK)&&total+v.bytes<=MAX_TOTAL&&
          !Object.prototype.hasOwnProperty.call(files,v.role),'Bounded unique whole-file identity');
        active={pin:v,parts:[],bytes:new Uint8Array(v.bytes),offset:0};
      }else if(v.kind==='OWNED_FILE_CHUNK'){
        keys(v,['kind','role','index','data_base64']);
        requireValue(active&&v.role===active.pin.role&&v.index===active.parts.length&&
          v.index<active.pin.chunks,'Sequential exact chunk identity');
        const bytes=decode(v.data_base64),expected=Math.min(CHUNK,active.pin.bytes-active.offset);
        requireValue(bytes.length===expected,'Exact final or complete chunk length');
        active.bytes.set(bytes,active.offset);active.offset+=bytes.length;active.parts.push(v.data_base64);
      }else if(v.kind==='OWNED_FILE_END'){
        keys(v,fileKeys);
        requireValue(active,'File end requires active file');
        const before={...active.pin};delete before.kind;
        const after={...v};delete after.kind;
        requireValue(same(before,after)&&active.parts.length===v.chunks&&active.offset===v.bytes,
          'Complete ordered file with identical begin and end');
        const identity=bytePin(active.bytes);
        requireValue(identity.bytes===v.bytes&&identity.sha256===v.sha256,'Whole raw file identity');
        const completed={role:v.role,path:v.path,origin:v.origin,status:v.status,bytes:v.bytes,sha256:v.sha256,
          chunks:v.chunks,base64:active.parts.join(''),raw_git_blob:null};
        files[v.role]=completed;records.push(after);total+=v.bytes;
        if(v.role==='directory_inventory'){
          let text='';
          for(let i=0;i<active.bytes.length;i++){
            const code=active.bytes[i];
            requireValue(code===9||code===10||code===13||(code>=32&&code<=126),'Inventory exact ASCII JSON');
            text+=String.fromCharCode(code);
          }
          inventory=checkInventory(JSON.parse(text));
        }
        active=null;
      }else if(v.kind==='OWNED_DIAGNOSTIC_END'){
        keys(v,['kind','protocol','status','files_exported','raw_bytes_exported','directory_bytes_exported',
          'inventory_sha256','inventory_complete','snapshot_stable','controls_admitted','complete_directory_bytes',
          'admitted_complete_diagnostic','artifact_required_for_omitted_bytes',
          'artifact_preservation_is_workflow_intent_only','proof_status_not_inferred',...counters]);
        requireValue(begin&&inventory&&!active&&records.length===begin.files_planned&&
          records.length===inventory.files.length+1,'All inventoried files must precede terminal');
        requireValue(v.protocol===PROTOCOL&&v.files_exported===records.length&&v.raw_bytes_exported===total&&
          v.directory_bytes_exported===inventory.captured_directory_bytes&&
          v.inventory_sha256===files.directory_inventory.sha256,'Exact terminal counts and inventory identity');
        for(const key of ['inventory_complete','snapshot_stable','controls_admitted','complete_directory_bytes',
          'admitted_complete_diagnostic','artifact_required_for_omitted_bytes'])
          requireValue(v[key]===inventory[key],'Exact terminal inventory flag '+key);
        requireValue(v.status===(inventory.admitted_complete_diagnostic?'COMPLETE_DIRECTORY_BYTES_ONLY':
          'INCOMPLETE_DIAGNOSTIC_EXPLICIT_BOUNDARIES')&&v.artifact_preservation_is_workflow_intent_only===true&&
          v.proof_status_not_inferred===true,'Explicit transport-only terminal');
        for(const key of counters)requireValue(v[key]===0,'Read-only terminal counter '+key);
        end=v;
      }else if(v.kind==='OWNED_DIAGNOSTIC_ABORT'){
        keys(v,['kind','protocol','status','error_class','detail','protocol_bytes_before_abort',
          'artifact_required_for_omitted_bytes','proof_status_not_inferred']);
        requireValue(begin&&v.protocol===PROTOCOL&&v.status==='INCOMPLETE_DIAGNOSTIC_PRODUCER_ABORT'&&
          typeof v.error_class==='string'&&/^[A-Za-z_][A-Za-z_0-9]*$/.test(v.error_class)&&
          typeof v.detail==='string'&&Array.from(v.detail).length<=512&&
          v.protocol_bytes_before_abort===protocolBytes-(json.length+1)&&
          v.artifact_required_for_omitted_bytes===true&&v.proof_status_not_inferred===true,
          'Exact explicit producer abort boundary');
        abort=v;
      }else throw Error('Unknown owned protocol kind');
    }
    requireValue(begin,'No complete protocol beginning');
    if(abort)return outcome('INCOMPLETE_DIAGNOSTIC_PRODUCER_ABORT',false);
    requireValue(end&&!active,'Missing complete terminal or unfinished file');
    return outcome(inventory.admitted_complete_diagnostic?
      'PASS_EXACT_COMPLETE_DIRECTORY_BYTES_ONLY':'INCOMPLETE_DIAGNOSTIC_EXPLICIT_BOUNDARIES',
      inventory.admitted_complete_diagnostic);
  }catch(error){
    errors.push({code:originalVerified?'DECODING_INCOMPLETE_OR_REJECTED':'WHOLE_IDENTITY_OR_BINDING_REJECTED',
      message:String(error&&error.message||error).slice(0,1024)});
    return outcome(originalVerified?'INCOMPLETE_DIAGNOSTIC_NO_ACCEPTANCE':'REJECTED_BEFORE_FRAME_PARSE',false);
  }
}
