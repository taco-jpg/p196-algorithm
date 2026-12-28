"use strict";
/*
 * Byte-custody helper only. No I/O, acquisition, evaluation of subject code,
 * semantic acceptance, or whole-object Git upload occurs here.
 * The caller supplies one already-custodied part and persists each returned
 * state/receipt before proceeding. Restored states must themselves have exact
 * authenticated checkpoint custody; structural validation cannot authenticate
 * arbitrary caller-supplied chaining words.
 */
function makeRescueOrderedBinaryWholeFileVerifier() {
  const PART_BYTES = 262144;
  const WHOLE_BYTES_CAP = 603979776;
  const PARTS_CAP = 3392;
  const STATE_SCHEMA = "p196.binary_stream_state.v1";
  const FILE_SCHEMA = "p196.ordered_binary_file_state.v1";
  const HEX40 = /^[0-9a-f]{40}$/;
  const HEX64 = /^[0-9a-f]{64}$/;
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const INITIAL256=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const INITIAL1=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];
  const ro=(n,b)=>(n>>>b)|(n<<(32-b));
  const rot=(v,n)=>(v<<n)|(v>>>(32-n));
  function require(ok,message) { if(!ok) throw Error(message); }
  function natural(n,cap) { return Number.isSafeInteger(n)&&n>=0&&n<=cap; }
  function relativePath(path) {
    return typeof path==="string"&&path.length>0&&path.length<=4096&&
      !path.startsWith("/")&&!path.includes("\\")&&!/[\u0000-\u001f\u007f]/.test(path)&&
      path.split("/").every(x=>x!==""&&x!=="."&&x!=="..");
  }
  function headerBytes(length) {
    const s="blob "+length+"\0", out=new Uint8Array(s.length);
    for(let i=0;i<s.length;i++) out[i]=s.charCodeAt(i);
    return out;
  }
  function makeHash(algorithm,saved) {
    require(algorithm==="sha1"||algorithm==="sha256","Unknown hash algorithm");
    const width=algorithm==="sha1"?5:8;
    let h=(algorithm==="sha1"?INITIAL1:INITIAL256).slice();
    let total=0,used=0,closed=false;
    const block=new Uint8Array(64);
    const w=new Uint32Array(algorithm==="sha1"?80:64);
    if(saved!==undefined) {
      require(saved&&saved.schema===STATE_SCHEMA&&saved.algorithm===algorithm,"Hash state schema");
      require(natural(saved.bytes,WHOLE_BYTES_CAP+64),"Hash state byte count");
      require(Array.isArray(saved.h)&&saved.h.length===width&&saved.h.every(x=>natural(x,0xffffffff)),"Hash state words");
      require(Array.isArray(saved.tail)&&saved.tail.length<64&&saved.tail.every(x=>natural(x,255)),"Hash state tail");
      require(saved.bytes%64===saved.tail.length,"Hash state tail offset");
      h=saved.h.slice();total=saved.bytes;used=saved.tail.length;
      for(let i=0;i<used;i++)block[i]=saved.tail[i];
    }
    function compress256(bytes,off) {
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
      h[0]=(h[0]+a)>>>0;h[1]=(h[1]+b)>>>0;h[2]=(h[2]+c)>>>0;h[3]=(h[3]+d)>>>0;
      h[4]=(h[4]+e)>>>0;h[5]=(h[5]+f)>>>0;h[6]=(h[6]+g)>>>0;h[7]=(h[7]+z)>>>0;
    }
    function compress1(bytes,pos) {
      for(let i=0;i<16;i++)w[i]=((bytes[pos+4*i]<<24)|(bytes[pos+4*i+1]<<16)|(bytes[pos+4*i+2]<<8)|bytes[pos+4*i+3])>>>0;
      for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
      let[a,b,c,d,e]=h;
      for(let i=0;i<80;i++){
        const f=i<20?((b&c)|((~b)&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
        const tmp=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30)>>>0;b=a;a=tmp;
      }
      h[0]=(h[0]+a)>>>0;h[1]=(h[1]+b)>>>0;h[2]=(h[2]+c)>>>0;
      h[3]=(h[3]+d)>>>0;h[4]=(h[4]+e)>>>0;
    }
    const compress=algorithm==="sha1"?compress1:compress256;
    function update(bytes) {
      require(!closed,"Hash already finalized");
      require(bytes instanceof Uint8Array&&bytes.length<=PART_BYTES,"One bounded Uint8Array required");
      require(natural(total+bytes.length,WHOLE_BYTES_CAP+64),"Hash stream size cap");
      total+=bytes.length;
      let off=0;
      if(used!==0) {
        while(used<64&&off<bytes.length)block[used++]=bytes[off++];
        if(used===64){compress(block,0);used=0;}
      }
      while(off+64<=bytes.length){compress(bytes,off);off+=64;}
      while(off<bytes.length)block[used++]=bytes[off++];
    }
    function snapshot() {
      require(!closed,"Finalized hash has no resumable state");
      const tail=[];
      for(let i=0;i<used;i++)tail.push(block[i]);
      return {schema:STATE_SCHEMA,algorithm,bytes:total,h:h.slice(),tail};
    }
    function finish() {
      require(!closed,"Hash already finalized");
      closed=true;
      const length=total;
      block[used++]=128;
      if(used>56) {
        while(used<64)block[used++]=0;
        compress(block,0);used=0;
      }
      while(used<56)block[used++]=0;
      const hi=Math.floor(length/536870912),lo=(length*8)>>>0;
      block[56]=(hi>>>24)&255;block[57]=(hi>>>16)&255;block[58]=(hi>>>8)&255;block[59]=hi&255;
      block[60]=(lo>>>24)&255;block[61]=(lo>>>16)&255;block[62]=(lo>>>8)&255;block[63]=lo&255;
      compress(block,0);
      return h.map(n=>n.toString(16).padStart(8,"0")).join("");
    }
    return {update,snapshot,finish};
  }
  function validateDescriptor(d) {
    require(d&&relativePath(d.path),"Whole file path");
    require(natural(d.bytes,WHOLE_BYTES_CAP)&&HEX64.test(d.sha256)&&HEX40.test(d.computed_git_blob),"Whole file identity");
    require(d.semantic_acceptance===false,"Descriptor must remain byte custody only");
    require(Array.isArray(d.parts)&&d.parts.length>=1&&d.parts.length<=PARTS_CAP,"Part count cap");
    require(d.parts.length===Math.max(1,Math.ceil(d.bytes/PART_BYTES)),"Canonical ordered-part count");
    let offset=0;
    for(let i=0;i<d.parts.length;i++) {
      const p=d.parts[i],expectedBytes=Math.min(PART_BYTES,d.bytes-offset);
      require(p&&p.ordinal===i+1&&p.offset===offset,"Part ordinal or contiguous offset");
      require(natural(p.bytes,PART_BYTES)&&p.bytes===expectedBytes,"Canonical part size");
      require(HEX64.test(p.sha256)&&HEX40.test(p.git_blob)&&p.path==="parts/"+p.git_blob+".raw","Part identity/path");
      offset+=p.bytes;
    }
    require(offset===d.bytes,"Whole coverage");
    if(d.parts.length===1) {
      require(d.representation==="WHOLE_GIT_BLOB"&&d.git_blob===d.computed_git_blob&&d.git_blob===d.parts[0].git_blob,"Single-part representation");
      require(d.sha256===d.parts[0].sha256,"Single-part SHA256 binding");
    } else {
      require(d.representation==="ORDERED_GIT_PARTS"&&d.git_blob===null,"Multipart representation");
    }
    return d;
  }
  function fileIdentity(d) {
    return {path:d.path,bytes:d.bytes,sha256:d.sha256,computed_git_blob:d.computed_git_blob,
      representation:d.representation,git_blob:d.git_blob,part_count:d.parts.length};
  }
  function validateFileState(d,s) {
    validateDescriptor(d);
    require(s&&s.schema===FILE_SCHEMA&&s.status==="IN_PROGRESS_BYTE_CUSTODY_ONLY","File state schema/status");
    const id=fileIdentity(d);
    require(s.file&&Object.keys(id).every(k=>s.file[k]===id[k]),"File state identity");
    require(natural(s.validated_parts,d.parts.length)&&s.next_ordinal===s.validated_parts+1,"File state part position");
    let expectedOffset=0;
    for(let i=0;i<s.validated_parts;i++)expectedOffset+=d.parts[i].bytes;
    require(s.offset===expectedOffset,"File state offset");
    require(s.sha256&&s.sha256.bytes===s.offset,"SHA256 state byte coverage");
    require(s.git_sha1&&s.git_sha1.bytes===headerBytes(d.bytes).length+s.offset,"Git SHA1 state byte coverage");
    require(s.semantic_acceptance===false,"File state semantic boundary");
    return id;
  }
  function beginFile(descriptor) {
    const d=validateDescriptor(descriptor);
    const sha256=makeHash("sha256"),git=makeHash("sha1");
    git.update(headerBytes(d.bytes));
    return {schema:FILE_SCHEMA,status:"IN_PROGRESS_BYTE_CUSTODY_ONLY",file:fileIdentity(d),
      validated_parts:0,next_ordinal:1,offset:0,sha256:sha256.snapshot(),git_sha1:git.snapshot(),
      semantic_acceptance:false};
  }
  function appendPart(descriptor,state,bytes) {
    const d=descriptor,id=validateFileState(d,state);
    require(state.validated_parts<d.parts.length,"All parts already supplied");
    const p=d.parts[state.validated_parts];
    require(bytes instanceof Uint8Array&&bytes.length===p.bytes&&bytes.length<=PART_BYTES,"Exact bounded part bytes");
    const partSha=makeHash("sha256"),partGit=makeHash("sha1");
    partGit.update(headerBytes(p.bytes));partSha.update(bytes);partGit.update(bytes);
    const observedSha256=partSha.finish(),observedGit=partGit.finish();
    require(observedSha256===p.sha256&&observedGit===p.git_blob,"Part byte identity mismatch");
    const wholeSha=makeHash("sha256",state.sha256),wholeGit=makeHash("sha1",state.git_sha1);
    wholeSha.update(bytes);wholeGit.update(bytes);
    const next={schema:FILE_SCHEMA,status:"IN_PROGRESS_BYTE_CUSTODY_ONLY",file:id,
      validated_parts:state.validated_parts+1,next_ordinal:state.next_ordinal+1,
      offset:state.offset+bytes.length,sha256:wholeSha.snapshot(),git_sha1:wholeGit.snapshot(),
      semantic_acceptance:false};
    return {state:next,receipt:{schema:"p196.ordered_binary_part_progress.v1",
      status:"PASS_EXACT_PART_AND_STREAM_PROGRESS",file_path:d.path,part_path:p.path,
      ordinal:p.ordinal,offset:p.offset,bytes:bytes.length,sha256:observedSha256,git_blob:observedGit,
      whole_bytes_processed:next.offset,whole_byte_identity_complete:false,semantic_acceptance:false}};
  }
  function finishFile(descriptor,state) {
    const d=descriptor,id=validateFileState(d,state);
    require(state.validated_parts===d.parts.length&&state.offset===d.bytes,"Whole file still incomplete");
    const sha256=makeHash("sha256",state.sha256).finish();
    const computedGit=makeHash("sha1",state.git_sha1).finish();
    require(sha256===d.sha256&&computedGit===d.computed_git_blob,"Whole file identity mismatch");
    return {schema:"p196.ordered_binary_whole_file_receipt.v1",status:"PASS_EXACT_WHOLE_BINARY_BYTE_IDENTITY",
      ...id,sha256,computed_git_blob:computedGit,verified_parts:state.validated_parts,
      whole_byte_identity_complete:true,whole_git_blob_uploaded_by_this_helper:false,
      new_acquisition_calls:0,subject_calls:0,semantic_acceptance:false};
  }
  function decodeBase64Part(raw,expectedBytes) {
    require(typeof raw==="string"&&natural(expectedBytes,PART_BYTES),"Bounded base64 input");
    require(raw.length<=2*4*Math.ceil(expectedBytes/3)+2,"Base64 text cap");
    const s=raw.replace(/[\r\n]/g,""),alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    require(s.length===4*Math.ceil(expectedBytes/3),"Exact base64 encoded length");
    const out=new Uint8Array(expectedBytes);
    let at=0;
    for(let i=0;i<s.length;i+=4) {
      const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]),pc=s[i+2]==="=",pd=s[i+3]==="=";
      const c=pc?0:alphabet.indexOf(s[i+2]),d=pd?0:alphabet.indexOf(s[i+3]);
      require(!(a<0||b<0||c<0||d<0||(pc&&!pd)||((pc||pd)&&i+4!==s.length)||(pc&&(b&15)!==0)||(pd&&!pc&&(c&3)!==0)),"Noncanonical base64");
      const v=(a<<18)|(b<<12)|(c<<6)|d;
      require(at<expectedBytes,"Base64 decoded overflow");out[at++]=(v>>>16)&255;
      if(!pc){require(at<expectedBytes,"Base64 decoded overflow");out[at++]=(v>>>8)&255;}
      if(!pd){require(at<expectedBytes,"Base64 decoded overflow");out[at++]=v&255;}
    }
    require(at===expectedBytes,"Base64 decoded underflow");
    return out;
  }
  return {beginFile,appendPart,finishFile,decodeBase64Part,
    limits:{part_bytes:PART_BYTES,whole_bytes:WHOLE_BYTES_CAP,parts:PARTS_CAP},
    semantic_acceptance:false,internal_IO:false};
}
