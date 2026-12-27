(function reviewFollowingR1Original(input) {
"use strict";
function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};}
function sha256Bytes(input){const b=Array.from(input); const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};}
function sha1Bytes(input){const b=Array.from(input),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

function decodeBase64(text){const s=text.replace(/\s+/g,"");const pad=s.indexOf("=");if(s.length%4!==0||/[^A-Za-z0-9+/=]/.test(s)||(pad>=0&&(s.length-pad>2||[...s.slice(pad)].some(c=>c!=="="))))throw Error("Invalid base64");const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];for(let i=0;i<s.length;i+=4){const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]),c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);out.push((a<<2)|(b>>4));if(s[i+2]!=="=")out.push(((b&15)<<4)|(c>>2));if(s[i+3]!=="=")out.push(((c&3)<<6)|d);}return out;}
  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256Text(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }

const checks=[],findings=[];
function check(scope,name,condition,details=null){if(!condition)throw Error(scope+": "+name+(details===null?"":" "+JSON.stringify(details)));checks.push({scope,name,status:"PASS",...(details===null?{}:{details})});}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function corePin(p){return {bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};}
function checkPin(scope,name,raw,p){const a=pin(raw);check(scope,name,eq(a,corePin(p)),{actual:a,expected:corePin(p)});return a;}
function getRaw(scope,p){const raw=input.collection.raw_texts[p.git_blob];check(scope,"complete raw text "+p.git_blob,typeof raw==="string");checkPin(scope,"raw identity "+p.git_blob,raw,p);return raw;}
function functionText(s,name){const start=s.indexOf("def "+name+"(");if(start<0)throw Error("Missing function "+name);let end=s.indexOf("\ndef ",start+5);if(end<0)end=s.length;return s.slice(start,end).trimEnd()+"\n";}
function axiomParse(text,names){const re=/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs;const matches=[...text.matchAll(re)],out={};for(const m of matches)out[m[1]]=(m[2]||"").split(",").map(x=>x.trim()).filter(Boolean);if(matches.length!==names.length||Object.keys(out).length!==names.length||!eq(Object.keys(out).sort(),[...names].sort())||text.replace(re,"").trim())throw Error("Unexpected axiom output");for(const xs of Object.values(out))if(xs.some(x=>!["propext","Classical.choice","Quot.sound"].includes(x)))throw Error("Forbidden axiom");return out;}
function endpointAudit(s){const a=s.indexOf("\nexample\n");const b=s.indexOf("\n#print axioms",a);if(a<0||b<0)throw Error("Literal audit span missing");return s.slice(a+1,b).trimEnd()+"\n";}
function imports(s){return [...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)).filter(x=>x.startsWith("P196."));}
const expected={
  "following": {
    "module": "P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourAncestorFollowing",
    "source": "aecedd13cf913712ce463858f299132bba3a124f",
    "audit": "bd0ca18f866d186c7c1797e5e665383b0b207086",
    "activation": "914dc2a80dcdd96dd8290843f82e79bc6e68830e",
    "result": "9f5940062bfbc6451e258f889e110c073d23f0fe",
    "review": {
      "bytes": 60396,
      "sha256": "09d045acfb33fd7a500b79d753ca6075c9fcbf26152300199ba553a12f5469e2",
      "git_blob": "f42f5464c49c63ab10d9942079166eea5f045c2a"
    },
    "object": {
      "bytes": 4385912,
      "sha256": "6918a7814500792ac5e5e0588a6b7cd3224546e5d022fedbb22122e9671a163e",
      "git_blob": "36b29317b39da182f7b4ab0517896d273fc02851"
    },
    "source_commit": "123ee3bdae8f450cbfca60722511bfedd38d713a",
    "old_modules": 90,
    "copied_files": 185,
    "prior_checks": 66
  }
};
check("collection","read-only actual collection mode",input.collection.operation==="DATA_ONLY_READ_HASH_NO_IMPORT_NO_NATIVE"&&input.collection.native_processes===0&&input.collection.provider_original_acquisitions===0&&input.collection.ref_mutations===0);
check("collection","exact FollowingR1 original",eq(Object.keys(input.collection.originals),["following"]));
const runtime=input.collection.runtime,helper=runtime.stage_helper.text,driver=runtime.driver.text;
checkPin("runtime","original stage helper",helper,{bytes:29007,sha256:"a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6",git_blob:"1168180f307e7f4dd05e81a8a07198923e75fbac"});
checkPin("runtime","actual original driver",driver,{bytes:4268,sha256:"d4e0a4acdb569de4fe4c7643b9963cc8b850bfb7d3618931573f30bad68551a2",git_blob:"c67f92f0f24640dec5431268f8af2211831bee20"});
for(const [k,v]of Object.entries(runtime))checkPin("runtime","complete runtime text "+k,v.text,v.pin);
const ctl=JSON.parse(runtime.runtime_control.text),receipt=JSON.parse(runtime.runtime_receipt.text),manifest=JSON.parse(runtime.runtime_manifest.text);
check("runtime","accepted export receipt raw pin",pin(runtime.runtime_receipt.text).sha256===ctl.runtime.export_receipt_sha256);
check("runtime","accepted manifest raw pin",pin(runtime.runtime_manifest.text).sha256===ctl.runtime.manifest_sha256&&receipt.manifest_sha256===ctl.runtime.manifest_sha256);
check("runtime","same Lean toolchain",ctl.toolchain===receipt.toolchain&&receipt.toolchain===manifest.toolchain&&ctl.toolchain==="leanprover/lean4:v4.19.0");
check("runtime","same checker commit",ctl.checker_commit===receipt.checker_commit&&receipt.checker_commit===manifest.checker_commit&&receipt.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
check("runtime","accepted export is data-only",receipt.status==="PASS_TOOL_EXPORT"&&receipt.p196_compilations===0&&receipt.p196_replays===0&&receipt.proof_acceptance_credit===0);
check("runtime","same exact compiler/checker pins",["lean_sha256","checker_sha256"].every(k=>receipt[k]===manifest[k]&&receipt[k]===ctl.runtime[k]));
const limitBody=functionText(helper,"limits"),runBody=functionText(helper,"run_stage"),validateBody=functionText(helper,"validate_runtime");
check("runtime","real memory and CPU limits",limitBody.includes("resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))")&&limitBody.includes("resource.setrlimit(resource.RLIMIT_CPU, (SECONDS, SECONDS))")&&helper.includes("MEMORY = 8 * 1024**3")&&helper.includes("SECONDS = 1200"));
check("runtime","real wall bound and process kill",runBody.includes("process.wait(timeout=SECONDS)")&&runBody.includes("os.killpg(process.pid, signal.SIGKILL)")&&runBody.includes("preexec_fn=limits"));
check("runtime","same-object replay and audit checks",runBody.includes("stage in {'replay', 'audit'}")&&runBody.includes("record.get('input_object_sha256') == record.get('object_sha256')"));
check("runtime","snapshot checks before and after native",runBody.split("check_snapshots(snapshots)").length-1===2&&driver.includes("h.check_snapshots(snapshots);h.validate_runtime(args,control)"));
check("runtime","runtime validated before and after stages",driver.split("h.validate_runtime(args,control)").length-1===2&&validateBody.includes("digest(executable) == receipt[key] == manifest[key] == pin[key]"));
check("runtime","explicit local execution, no hidden provider run",driver.includes("p.add_argument('--execute-local',action='store_true',required=True)")&&driver.includes("github_run=None"));
check("runtime","fresh output and copied old files",driver.includes("assert not output.exists()")&&driver.includes("assert old.stat().st_size==d['bytes'] and h.digest(old)==d['sha256']")&&driver.includes("assert h.digest(new)==d['sha256']"));
check("runtime","exact three-stage sequence",driver.includes("stages=[('compile',[str(args.compiler),'-DwarningAsError=true','-j1','-o',str(obj),str(source)]),('replay',[str(args.checker),a['module']]),('audit',[str(args.compiler),'-DwarningAsError=true','-j1',str(audit)])]"));
const reports={};

for(const label of ["following"]){
 const e=expected[label],o=input.collection.originals[label],begin=checks.length,read=(key)=>getRaw(label,o.records[key]),source=read("source"),audit=read("ImportedAudit.lean"),a=JSON.parse(read("ACTIVATION.json")),m=JSON.parse(read("ENDPOINTS.json")),result=JSON.parse(read("RESULT.json")),reuse=JSON.parse(read("evidence/dependency-reuse.json"));
 check(label,"exact selected original identities",o.module===e.module&&o.records.source.git_blob===e.source&&o.records["ImportedAudit.lean"].git_blob===e.audit&&o.records["ACTIVATION.json"].git_blob===e.activation&&o.records["RESULT.json"].git_blob===e.result);
 const peerRaw=input.source_reviews[label];checkPin(label,"prior independent source review",peerRaw,e.review);const peer=JSON.parse(peerRaw);
 check(label,"prior source review is exact source-only authority",peer.status==="PASS_SOURCE_API_MATHEMATICS_DELTA_STATIC_ONLY"&&peer.check_count===e.prior_checks&&peer.module===e.module&&peer.full_endpoint_count===1&&peer.source.git_blob===e.source&&peer.audit.git_blob===e.audit);
 check(label,"activation binds current reviewed repair with original source authority retained",a.review===e.review.git_blob&&a.prior_failure.source_review===e.review.git_blob&&a.prior_failure.repair_packet===peer.packet.git_blob&&peer.packet.git_blob==="da42fb9eb61c244f09ae6c365fac8a7198b20615");
 const packetRaw=getRaw(label,input.collection.current_source_packet),packet=JSON.parse(packetRaw);
 check(label,"restored current source packet exact activation bytes",eq(corePin(a.source_packet),pin(packetRaw))&&pin(packetRaw).git_blob==="179966402a71595a9cefadfb5705d118681f02b6");
 check(label,"current repack preserves repair provenance without relabeling its historical owner",packet.provenance.combined_repair_packet===peer.packet.git_blob&&packet.provenance.source_review===e.review.git_blob&&packet.module===e.module&&eq(packet.endpoint_argument_counts,[13])&&packet.full_endpoint_count===1);
 for(const [path,f] of Object.entries(packet.files))checkPin(label,"complete current source packet member "+path,f.content,f);
 check(label,"current repack exact original installed source audit and endpoint metadata",packet.files[packet.source_path].content===source&&packet.files[packet.audit_path].content===audit&&packet.files["ENDPOINTS.json"].content===read("ENDPOINTS.json")&&eq(corePin(packet.source),o.records.source)&&eq(corePin(packet.audit),o.records["ImportedAudit.lean"]));
 check(label,"activation and result bind the same source commit",a.source_commit===e.source_commit&&result.source_commit===e.source_commit&&result.activation_blob===e.activation&&a.module===e.module&&result.module===e.module);
 check(label,"original scope one new full1 and copied old closure",eq(a.scope,{new_modules:1,full_endpoints:1,max_native:3,old_modules:e.old_modules,old_native:0,closure:e.old_modules+1}));
 check(label,"genuine local outcome awaiting Root admission",a.status==="AUTHORIZED_SINGLE_LOCAL_ORIGINAL"&&result.status==="PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION"&&result.error===null&&result.github_run===null&&a.github_run===null&&result.acceptance_credit===0);
 check(label,"exact three new native stages and no old work",result.native_processes===3&&result.old_native===0&&result.full_endpoints===1&&result.stages.length===3);
 check(label,"activation exact driver/runtime/helper paths",eq(corePin(a.driver),corePin(runtime.driver.pin))&&a.stage_helper_sha256===runtime.stage_helper.pin.sha256&&a.runtime_receipt.endsWith("/runtime-provenance/export_receipt.json")&&a.runtime_control.endsWith("/r91-mirrored-boundary-six-prepare/packet/control.json"));
 check(label,"source audit and metadata activation bytes",eq(corePin(a.source),o.records.source)&&eq(corePin(a.audit),o.records["ImportedAudit.lean"])&&eq(corePin(a.endpoints),o.records["ENDPOINTS.json"]));
 check(label,"metadata exact source/audit public module",m.module===e.module&&m.full_endpoint_count===1&&m.endpoints.length===1&&eq(corePin(m.source),o.records.source)&&eq(corePin(m.audit),o.records["ImportedAudit.lean"]));
 const endpoint=m.endpoints[0],decls=declarations(source),decl=decls[endpoint.name],names=[endpoint.fully_qualified_name],peerEndpoint=peer.full_endpoint_table[0];
 check(label,"one original full public theorem",!!decl&&decl.kind==="theorem"&&!decl.private&&Object.values(decls).filter(x=>x.kind==="theorem"&&!x.private).length===1);
 const actualArgs=args(decl.header,endpoint.name),desiredArgs=["t","d","L","hd","hL","hp","hcU","hcT","hcR","hcQ","hcS","hcZ","hpal"];
 check(label,"all original thirteen public arguments",eq(actualArgs,desiredArgs)&&eq(endpoint.argument_names,desiredArgs)&&endpoint.argument_count===13&&peerEndpoint.argument_count===13&&eq(peerEndpoint.argument_names,desiredArgs));
 check(label,"complete header includes final conclusion before top-level proof",compact(decl.header)===compact(peerEndpoint.complete_public_header)&&compact(decl.header.slice(("theorem "+endpoint.name).length))===compact(endpoint.source_type));
 check(label,"public theorem name qualification",endpoint.fully_qualified_name===e.module+"."+endpoint.name&&eq(a.endpoint_names,names));
 check(label,"literal original imports retained",eq(imports(source),m.imports)&&audit.startsWith("import "+e.module+"\n"));
 const literalExample=endpointAudit(audit),metadataExample=endpoint.audit_example===undefined?endpoint.complete_audit_example:endpoint.audit_example;
 check(label,"complete expanded audit exact prior authority",eq(pin(literalExample),corePin(peerEndpoint.complete_literal_audit_pin))&&eq(pin(audit),corePin(peerEndpoint.full_audit_file_pin)));
 check(label,"metadata contains exact full example and expanded type",literalExample===metadataExample.trimEnd()+"\n"&&endpoint.full_expanded_type===metadataExample);
 check(label,"audit contains exactly one full example and endpoint query",audit.match(/^example\b/gm)?.length===1&&eq([...audit.matchAll(/^#print axioms\s+([^\n]+)$/gm)].map(x=>x[1]),names));
 check(label,"audit exact complete thirteen-argument application",literalExample.endsWith("  exact "+names[0]+" "+desiredArgs.join(" ")+"\n"));
 for(const [name,s]of [["source",source],["audit",audit]])check(label,name+" strict local elaboration options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>s.includes(x)));
 check(label,"source has no admitted placeholder or native decision shortcut",!/^\s*axiom\s|\bsorry\b|\badmit\b|\bnative_decide\b/gm.test(source));
 const binary=decodeBase64(o.object.base64),objectPin={...sha256Bytes(binary),git_blob:sha1Bytes(utf8("blob "+binary.length+"\0").concat(binary))};
 check(label,"whole actual original object bytes independently hashed",eq(objectPin,e.object)&&eq(objectPin,o.object.pin));
 check(label,"original object differs from every copied old module",!a.dependencies.some(d=>d.path===e.module.replaceAll(".","/")+".olean"));
 const depNames=a.dependencies.map(x=>x.path),receiptPaths=Object.keys(reuse.files),observationPaths=Object.keys(o.dependency_file_observations);
 check(label,"exact copied dependency membership",depNames.length===e.copied_files&&new Set(depNames).size===depNames.length&&eq([...depNames].sort(),receiptPaths.sort())&&eq([...depNames].sort(),observationPaths.sort())&&reuse.old_native===0&&reuse.scope===a.dependency_status);
 const oldSources={},oldObjects={},oldTraces={};
 for(const d of a.dependencies){
  const f=reuse.files[d.path],obs=o.dependency_file_observations[d.path],p=corePin(d);
  check(label,"copied original identity "+d.path,f.source===d.original_local_path&&f.destination===o.output+"/work/"+d.path&&f.bytes===d.bytes&&f.sha256===d.sha256&&obs.original_path===f.source&&obs.destination_path===f.destination&&eq(obs.actual_original,p)&&eq(obs.actual_destination,p));
  if(d.path.endsWith(".lean")){const raw=input.collection.old_source_texts[d.path];checkPin(label,"transitive supplier source "+d.path,raw,p);oldSources[d.path.slice(0,-5).replaceAll("/",".")]=raw;}
  else if(d.path.endsWith(".olean"))oldObjects[d.path.slice(0,-6).replaceAll("/",".")]=p;
  else if(d.path.endsWith(".trace"))oldTraces[d.path.slice(0,-6).replaceAll("/",".")]=p;
  else throw Error("Unexpected old file "+d.path);
 }
 check(label,"one exact source/object per old module",Object.keys(oldObjects).length===e.old_modules&&eq(Object.keys(oldObjects).sort(),Object.keys(oldSources).sort()));
 check(label,"only matching provider traces retained",Object.keys(oldTraces).every(x=>x in oldObjects));
 const seen=new Set(),pending=imports(source);
 while(pending.length){const n=pending.pop();if(seen.has(n))continue;check(label,"literal transitive import supplier "+n,n in oldSources&&n in oldObjects);seen.add(n);for(const v of imports(oldSources[n]))pending.push(v);}
 check(label,"minimal semantic closure matches copied original modules",eq([...seen].sort(),Object.keys(oldObjects).sort()),{old_modules:seen.size,old_files:depNames.length,traces:Object.keys(oldTraces).length});
 const actualExe=o.runtime_executable_observations;
 check(label,"actual restored compiler and checker readbacks",actualExe.compiler.sha256===receipt.lean_sha256&&actualExe.checker.sha256===receipt.checker_sha256);
 const stages=[];
 for(const stage of ["compile","replay","audit"]){
  const record=JSON.parse(read("evidence/"+stage+".json")),log=read("evidence/"+stage+".log"),index=["compile","replay","audit"].indexOf(stage);
  check(label,stage+" result is exact original receipt",eq(record,result.stages[index]));
  check(label,stage+" actual successful original",record.stage===stage&&record.status==="PASS"&&record.exit_code===0&&typeof record.seconds==="number"&&record.seconds>=0&&record.seconds<1200&&!record.launch_error&&!record.binding_error);
  check(label,stage+" source audit and copy receipt binding",record.source_sha256===o.records.source.sha256&&record.audit_source_sha256===o.records["ImportedAudit.lean"].sha256&&record.dependency_reuse_sha256===o.records["evidence/dependency-reuse.json"].sha256);
  check(label,stage+" immutable complete raw output",record.log_sha256===pin(log).sha256);
  check(label,stage+" actual object identity",record.object_sha256===objectPin.sha256&&record.object_bytes===objectPin.bytes);
  check(label,stage+" original resource and import path limits",eq(record.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&record.LEAN_NUM_THREADS==="1"&&record.cwd===o.output+"/work"&&record.LEAN_PATH===record.cwd);
  const objectPath=o.output+"/work/"+e.module.replaceAll(".","/")+".olean",sourcePath=objectPath.slice(0,-6)+".lean",auditPath=o.output+"/ImportedAudit.lean";
  const command=stage==="compile"?[a.compiler,"-DwarningAsError=true","-j1","-o",objectPath,sourcePath]:stage==="replay"?[a.checker,e.module]:[a.compiler,"-DwarningAsError=true","-j1",auditPath];
  check(label,stage+" exact authorized command",eq(record.command,command));
  if(stage!=="compile")check(label,stage+" same existing object input and output",record.input_object_sha256===objectPin.sha256);
  else check(label,"fresh compile has no input object",record.input_object_sha256===undefined);
  if(stage==="replay")check(label,"replay produced no warning/error output",log==="");
  else check(label,stage+" full endpoint standard axiom output only",eq(axiomParse(log,names),result.axioms)&&eq(result.axioms[names[0]],["propext","Classical.choice","Quot.sound"]));
  stages.push({record_pin:o.records["evidence/"+stage+".json"],log_pin:o.records["evidence/"+stage+".log"],record});
 }
 check(label,"all stage commands distinct compile/replay/full audit",new Set(stages.map(x=>JSON.stringify(x.record.command))).size===3);
 reports[label]={schema:"p196-independent-actual13-original-admission-review-v1",status:"PASS_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT",reviewer:"verification_route",source_author:"root",module:e.module,source_commit:e.source_commit,activation:o.records["ACTIVATION.json"],source:o.records.source,audit:o.records["ImportedAudit.lean"],metadata:o.records["ENDPOINTS.json"],original_result:o.records["RESULT.json"],object:objectPin,prior_source_authority:{pin:e.review,scope:"Previously completed independent R1 source/API/mathematics delta and full original source review reused without reproof",checks:peer.check_count,findings:peer.finding_count,baseline_full_review:peer.baseline_review,repair_packet:peer.packet,current_repack:pin(packetRaw)},scope:{new_original_modules:1,full_endpoints:1,argument_counts:[13],original_native_stages:3,old_modules:e.old_modules,old_files:e.copied_files,old_native:0,review_native:0},full_endpoint_table:[{name:endpoint.name,fully_qualified_name:names[0],argument_count:13,argument_names:desiredArgs,complete_public_header:decl.header,complete_literal_audit:literalExample,standard_axioms:result.axioms[names[0]]}],stages,dependencies:{receipt:o.records["evidence/dependency-reuse.json"],semantic_modules:[...seen].sort(),files:a.dependencies.map(d=>({path:d.path,pin:corePin(d),original_local_path:d.original_local_path})),whole_local_original_and_copy_reads:true,old_native:0},runtime:{helper:runtime.stage_helper.pin,driver:runtime.driver.pin,control:runtime.runtime_control.pin,export_receipt:runtime.runtime_receipt.pin,manifest:runtime.runtime_manifest.pin,compiler:actualExe.compiler,checker:actualExe.checker,toolchain:receipt.toolchain,checker_commit:receipt.checker_commit},native_and_admission:{review_native_processes:0,provider_original_acquisitions:0,acceptance_credit:0,final_admission_owner:"root"},check_count:checks.length-begin,checks:checks.slice(begin)};
}


const failure=input.collection.prior_failure,fr=(key)=>getRaw("history",failure.records[key]);
const fa=JSON.parse(fr("ACTIVATION.json")),fm=JSON.parse(fr("ENDPOINTS.json")),fres=JSON.parse(fr("RESULT.json")),fc=JSON.parse(fr("evidence/compile.json")),flog=fr("evidence/compile.log"),freuse=JSON.parse(fr("evidence/dependency-reuse.json")),fsrc=fr("source"),faudit=fr("ImportedAudit.lean");
const peer=JSON.parse(input.source_reviews.following),current=input.collection.originals.following,report=reports.following;
check("history","exact original failed result raw bytes",failure.records["RESULT.json"].bytes===2194&&failure.records["RESULT.json"].sha256==="d814c093c234188b3858fd5c6412849f042509f4e42da0b0b3caab619b2d6637");
check("history","exact actual failed compile raw log",eq(pin(flog),corePin(peer.original_failure.raw_log_pin))&&pin(flog).git_blob==="109a61a9266c41013740f0c38a3f451f3b888320");
check("history","prior source review binds complete actual failed result",eq(fres,peer.original_failure.result));
check("history","prior failure is one failed compile only",fres.status==="FAILED"&&fres.native_processes===1&&fres.old_native===0&&fres.acceptance_credit===0&&fres.axioms===null&&fres.stages.length===1&&fres.stages[0].stage==="compile"&&fres.stages[0].status==="FAIL"&&fres.stages[0].exit_code===1);
check("history","original result and receipt remain byte-consistent",eq(fc,fres.stages[0])&&fc.log_sha256===pin(flog).sha256&&fc.source_sha256===pin(fsrc).sha256&&fc.audit_source_sha256===pin(faudit).sha256&&fc.dependency_reuse_sha256===failure.records["evidence/dependency-reuse.json"].sha256);
check("history","exact failed native identity",fres.module===expected.following.module&&fres.source_commit==="40b505077ce9d853f6635181974812e5f8470a58"&&fres.activation_blob==="45ebec6f854526baec158b9b23b4ec8599f10e5a"&&failure.records["ACTIVATION.json"].git_blob===fres.activation_blob&&fres.source_sha256==="8fd5ebd4a9ddb903d297c85e771fb88462ed1979b2fba3c34e8c39993a48bafe"&&fa.review!==expected.following.review.git_blob);
const locations=[...flog.matchAll(/\.lean:(\d+):(\d+): error: omega could not prove the goal:/g)].map(m=>[Number(m[1]),Number(m[2])]);
check("history","all seven recorded original omega failures preserved",eq(locations,[[1070,29],[1071,29],[1072,28],[1073,28],[1095,27],[1098,28],[1099,28]])&&flog.match(/: error:/g).length===7);
check("history","old failed elaboration sorryAx is never credited",flog.includes("sorryAx")&&!fres.axioms&&!fres.stages.some(x=>x.stage==="replay"||x.stage==="audit"));
check("history","failed object replay and audit remain absent",Object.keys(failure.absent).length===5&&Object.values(failure.absent).every(x=>x===true));
check("history","original failed compile retains identical limits and no old native",eq(fc.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&fc.LEAN_NUM_THREADS==="1"&&fc.seconds===27.463374248000036&&freuse.old_native===0&&fa.scope.old_native===0);
check("history","original public full13 header remains unchanged",compact(declarations(fsrc)[report.full_endpoint_table[0].name].header)===compact(report.full_endpoint_table[0].complete_public_header));
check("history","whole original audit and full endpoint metadata remain unchanged",faudit===getRaw("history",current.records["ImportedAudit.lean"])&&eq(fm.endpoints,JSON.parse(getRaw("history",current.records["ENDPOINTS.json"])).endpoints));
check("history","no source result rewrites or authority confusion",JSON.parse(getRaw("history",input.collection.current_source_packet)).provenance.original_failed_result.status==="FAILED"&&eq(JSON.parse(getRaw("history",input.collection.current_source_packet)).provenance.original_failed_result,fres));
report.prior_failure={original_result:failure.records["RESULT.json"],activation:failure.records["ACTIVATION.json"],source:failure.records.source,audit:failure.records["ImportedAudit.lean"],compile_receipt:failure.records["evidence/compile.json"],compile_log:failure.records["evidence/compile.log"],dependency_receipt:failure.records["evidence/dependency-reuse.json"],result:fres,actual_diagnostics:locations,absent:failure.absent,failed_sorryAx:"Preserved failed elaboration output only; excluded from successful original audit and any admission"};
const notes=[
["Original stages","Exact Root-authorized R1 compile, same-object replay and full1/full13 imported audit all passed; this review launches no native process."],
["Whole new object","Complete 4,385,912-byte original object was read and independently SHA256/Git hashed. Binary Git identity is computed from actual bytes here; Root owns publication and final readback."],
["Full public type","The complete original thirteen-argument header and expanded 286,933-byte audit are bound to exact metadata and the prior source review; the top-level proof terminator preserves let-bound := expressions."],
["Source review reuse","The prior full mathematical source review and 66-check R1 delta are reused; there is no new arithmetic proof or duplicate compiler run."],
["Packet identity","The current restored source packet is a separately pinned repack of the reviewed da42 repair. Its historical provenance owner is retained; actual source execution binds owner 123ee3."],
["Same object","Replay and audit record the identical preexisting input/output object hash as compilation; the actual whole file matches all three receipts."],
["Actual dependency copies","All 185 copied files were read at both original and destination paths and matched their receipts: ninety sources, ninety objects and five traces."],
["Semantic closure","Literal imports resolve to exactly the ninety old modules with paired source/object identities; no accepted supplier is compiled or replayed."],
["Runtime","The actual restored compiler/checker hashes, retained export receipt and manifest, helper, driver and control are bound to the accepted Lean4.19 runtime."],
["Resource controls","All original stages retain one thread, warningAsError, 8GiB memory, 1200-second CPU/wall bounds and before/after snapshot validation."],
["Option distinction","autoImplicit false and four-million heartbeats are exact source/audit options; no extra autoImplicit argv flag is invented."],
["Axioms","Successful compile and full imported audit name the same exact endpoint with only propext, Classical.choice and Quot.sound; replay emits an empty log."],
["Failure history","The R0 compile failure, seven exact omega diagnostics, unchanged full type/audit and absent object/replay/audit are preserved. Its sorryAx belongs only to failed elaboration."],
["Custody and scope","Evidence comes from existing original files only. No provider-original acquisition, native execution or ref mutation occurs in collection or review; Root alone grants admission."]
];
for(const [topic,detail] of notes)findings.push({topic,detail});
report.custody={origin:"Surviving original filesystem; complete raw texts, whole new object and all copied provider paths independently read",complete_original_directory:current.output,object_git_id_status:"computed_from_actual_bytes_publication_owned_by_root",source_packet:input.collection.current_source_packet,collection_schema:input.collection.schema};
report.check_count=checks.length;report.checks=checks;report.finding_count=findings.length;report.findings=findings;report.shared_check_count=checks.filter(x=>x.scope!=="following").length;
report.execution={data_only:true,review_native_processes:0,provider_original_acquisitions:0,ref_mutations:0,original_native_stages:3,preserved_prior_failed_native_stages:1,acceptance_credit:0,final_admission_owner:"root"};
return report;
})
