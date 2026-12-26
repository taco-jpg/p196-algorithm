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
function decodeJointOriginalQueryExport(log) {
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
  const files={},prefix='P196_JOINT_QUERY_EXPORT ';
  const allowed=["provider/export_source_commit.json","provider/export_source_runs.json","provider/original_run.json","provider/original_artifact.json","selected_directory_metadata.json","workspace/scratch/41adaf5a294f/profile_strengthened_witness/first_compile/official_gate/transport_kernel_verification/ProfileStrengthenedWitness/attempt_0001/AxiomAudit.lean","execution_receipt.json"]; let lastRole=-1;
  let active=null,end=null,frames=0;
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
      if(position===5)requireValue(v.bytes>0&&v.bytes<=16384,'Bounded original query');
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
      requireValue(!active&&v.original_artifact===17849616904&&v.original_artifact_sha256==='4dc8c00202b2e14e395678de298f8a8068cdef4d2e0033151eee75cd349c9736'&&v.proof_calls===0&&v.git_write_calls===0&&v.original_proof_acceptance_inferred===false,'Exact single-original-query export final scope');
      requireValue(['PASS_SINGLE_ORIGINAL_AXIOM_QUERY_BYTE_EXPORT_ONLY','INCOMPLETE_ORIGINAL_QUERY_EXPORT_NO_PROOF_INFERENCE'].includes(v.status),'Exact exporter outcome');
      requireValue(files['execution_receipt.json']&&files['execution_receipt.json'].sha256===v.receipt_sha256,'Raw execution receipt bound');
      end=v;
    } else throw Error('Unknown protocol record');
  }
  requireValue(!active&&end,'Complete exporter log protocol');
  requireValue(Object.keys(files).length<=7,'Bounded exported-file count');
  if(end.status==='PASS_SINGLE_ORIGINAL_AXIOM_QUERY_BYTE_EXPORT_ONLY')requireValue(Object.keys(files).length===7&&allowed.every(k=>Object.prototype.hasOwnProperty.call(files,k)),'All seven success-export bodies');
  return {schema:'p196-joint-original-query-stdout-decoding-v1',status:'PASS_RAW_STDOUT_BYTES_DECODED_ONLY',frames,files,exporter_end:end,artifact_downloads:0,archive_scans:0,proof_calls:0,original_proof_acceptance:false,original_query_evaluations:0};
}
