(function reviewPairedTerminalRoomOriginals(input) {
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

function decodeBase64(text){const s=text.replace(/\s+/g,"");if(!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("Invalid base64");const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];for(let i=0;i<s.length;i+=4){const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]),c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);out.push((a<<2)|(b>>4));if(s[i+2]!=="=")out.push(((b&15)<<4)|(c>>2));if(s[i+3]!=="=")out.push(((c&3)<<6)|d);}return out;}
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
 terminal:{module:"P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedTerminal",source:"4a77b54e058a773a15766e856bd561ebaa03fafc",audit:"60bf086c1c40b57a90ccc757c0da9e64f4721c7f",activation:"afc39d463b0c85b7fe6bfc46e4ae24c09b9d0158",result:"5dd833c71542eb79f65932ae618bd16c3c759886",review:{bytes:363205,sha256:"4bfd82500ca48ec8f4f8029c52ee9f2446459830d55c35bdca4db10b20a1a7a8",git_blob:"d05fcef15d2fd479c8447dd2c24f678e8a716d93"},object:{bytes:2668696,sha256:"5fad2195fed85d6a88482179834851aaa6e61938f0b31b060658033a229869e8",git_blob:"160620b795c83b8252560b1ef8771de0c62a1fe2"},source_commit:"f22f88475fc3791651e3d83034880b5a985e092e",old_modules:84,copied_files:173,prior_checks:98},
 room:{module:"P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedRoomThree",source:"66d33c0b034cb46fdd2397d18faf42c4f0527938",audit:"22a43ff9e160fa7db16a1c5cb86432fd4c09fd79",activation:"2703d331a4f82eda6d53c3a30ca86b5121efa33e",result:"d0d86a939da2fd0f4af63a6fdcfa25fe49c88051",review:{bytes:463675,sha256:"b6bcd568b5e57578295a42e3ea6dbe77f0aec4ef97b099e3d14316b56d071723",git_blob:"fc7c5def5db1c5f417fadeb1d213bd22ab81df20"},object:{bytes:2925496,sha256:"bfb7c9dfd7c9671f69e9689d9a8b30e10c6497cabd743bbf572b0a56e1c4f428",git_blob:"28d47096f53b29be91da05cd0d859162f7113c83"},source_commit:"40b505077ce9d853f6635181974812e5f8470a58",old_modules:86,copied_files:177,prior_checks:177}
};
check("collection","read-only actual collection mode",input.collection.operation==="DATA_ONLY_READ_HASH_NO_IMPORT_NO_NATIVE"&&input.collection.native_processes===0&&input.collection.provider_original_acquisitions===0&&input.collection.ref_mutations===0);
check("collection","exact two originals",eq(Object.keys(input.collection.originals).sort(),["room","terminal"]));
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

for(const label of ["terminal","room"]){
 const e=expected[label],o=input.collection.originals[label],begin=checks.length,read=(key)=>getRaw(label,o.records[key]),source=read("source"),audit=read("ImportedAudit.lean"),a=JSON.parse(read("ACTIVATION.json")),m=JSON.parse(read("ENDPOINTS.json")),result=JSON.parse(read("RESULT.json")),reuse=JSON.parse(read("evidence/dependency-reuse.json"));
 check(label,"exact selected original identities",o.module===e.module&&o.records.source.git_blob===e.source&&o.records["ImportedAudit.lean"].git_blob===e.audit&&o.records["ACTIVATION.json"].git_blob===e.activation&&o.records["RESULT.json"].git_blob===e.result);
 const peerRaw=input.source_reviews[label];checkPin(label,"prior independent source review",peerRaw,e.review);const peer=JSON.parse(peerRaw);
 check(label,"prior source review is exact source-only authority",peer.status==="PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY"&&peer.check_count===e.prior_checks&&peer.module===e.module&&peer.full_endpoint_count===1&&peer.source.git_blob===e.source&&peer.audit.git_blob===e.audit);
 check(label,"activation binds exact source authority and original source packet",a.review===e.review.git_blob&&eq(corePin(a.source_packet),corePin(peer.packet)));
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
 check(label,"complete expanded audit exact prior authority",literalExample===peerEndpoint.complete_literal_audit.trimEnd()+"\n");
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
 reports[label]={schema:"p196-independent-actual13-original-admission-review-v1",status:"PASS_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT",reviewer:"verification_route",source_author:"root",module:e.module,source_commit:e.source_commit,activation:o.records["ACTIVATION.json"],source:o.records.source,audit:o.records["ImportedAudit.lean"],metadata:o.records["ENDPOINTS.json"],original_result:o.records["RESULT.json"],object:objectPin,prior_source_authority:{pin:e.review,scope:"Previously completed independent source/API/mathematics review reused without reproof",checks:peer.check_count,findings:peer.finding_count},scope:{new_original_modules:1,full_endpoints:1,argument_counts:[13],original_native_stages:3,old_modules:e.old_modules,old_files:e.copied_files,old_native:0,review_native:0},full_endpoint_table:[{name:endpoint.name,fully_qualified_name:names[0],argument_count:13,argument_names:desiredArgs,complete_public_header:decl.header,complete_literal_audit:literalExample,standard_axioms:result.axioms[names[0]]}],stages,dependencies:{receipt:o.records["evidence/dependency-reuse.json"],semantic_modules:[...seen].sort(),files:a.dependencies.map(d=>({path:d.path,pin:corePin(d),original_local_path:d.original_local_path})),whole_local_original_and_copy_reads:true,old_native:0},runtime:{helper:runtime.stage_helper.pin,driver:runtime.driver.pin,control:runtime.runtime_control.pin,export_receipt:runtime.runtime_receipt.pin,manifest:runtime.runtime_manifest.pin,compiler:actualExe.compiler,checker:actualExe.checker,toolchain:receipt.toolchain,checker_commit:receipt.checker_commit},native_and_admission:{review_native_processes:0,provider_original_acquisitions:0,acceptance_credit:0,final_admission_owner:"root"},check_count:checks.length-begin,checks:checks.slice(begin)};
}

const inventoryRaw=input.terminal_custody_inventory,inventory=JSON.parse(inventoryRaw);
checkPin("custody","genuine sealed original inventory",inventoryRaw,{bytes:182742,sha256:"953a6c5c725f69abd266014b69cfdf0b5173bd4f1d261a5d85d0e64492b5a730",git_blob:"e7cce192c370d36216ca8bd0ec814bb3fdc7a300"});
const terminalPrefix="reports/research/Direct196Nongrowth/Continuation235FifthOriginalArchive/originals/actual_paired_terminal_attempt1/";
for(const [rel,p]of Object.entries(input.collection.originals.terminal.records)){
 const path=rel==="source"?terminalPrefix+"work/"+expected.terminal.module.replaceAll(".","/")+".lean":terminalPrefix+rel;
 const entry=inventory.entries.find(x=>x.path===path);check("custody","committed exact original text "+rel,!!entry&&eq(entry.pin,p)&&entry.mode==="100644"&&entry.type==="blob");
}
const objectEntry=inventory.entries.find(x=>x.path===terminalPrefix+"work/"+expected.terminal.module.replaceAll(".","/")+".olean");
check("custody","actual terminal object committed and whole-read",!!objectEntry&&eq(objectEntry.pin,expected.terminal.object)&&eq(input.terminal_git_object_read.actual_pin,expected.terminal.object)&&input.terminal_git_object_read.returned_sha===expected.terminal.object.git_blob&&input.terminal_git_object_read.encoding==="base64"&&input.terminal_git_object_read.git_lfs_pointer!==true&&input.terminal_git_object_read.ref==="f4e05460d29348e718397c7eb21049395fd28b0d");
check("custody","earlier archive custody retains zero admission credit",inventory.acceptance_credit===0&&inventory.accepted_before===inventory.accepted_after);
const roomA=JSON.parse(input.collection.raw_texts[expected.room.activation]),terminalA=JSON.parse(input.collection.raw_texts[expected.terminal.activation]);
const terminalObjectPath=expected.terminal.module.replaceAll(".","/")+".olean",terminalSourcePath=expected.terminal.module.replaceAll(".","/")+".lean";
check("composition","RoomThree copies exactly reviewed Terminal original object",eq(corePin(roomA.dependencies.find(x=>x.path===terminalObjectPath)),expected.terminal.object));
check("composition","RoomThree copies exactly reviewed Terminal source",roomA.dependencies.find(x=>x.path===terminalSourcePath)?.git_blob===expected.terminal.source);
const terminalDeps=new Map(terminalA.dependencies.map(d=>[d.path,corePin(d)])),roomDeps=new Map(roomA.dependencies.map(d=>[d.path,corePin(d)]));
check("composition","all original Terminal old suppliers unchanged in RoomThree",[...terminalDeps].every(([p,v])=>roomDeps.has(p)&&eq(roomDeps.get(p),v)));
const extra=[...roomDeps.keys()].filter(x=>!terminalDeps.has(x));
check("composition","RoomThree adds only Terminal and small room source/object suppliers",eq(extra.sort(),[terminalObjectPath,terminalSourcePath,"P196/Direct196Nongrowth/ElevenFiveFourMirroredPairedStopThreeRoom.lean","P196/Direct196Nongrowth/ElevenFiveFourMirroredPairedStopThreeRoom.olean"].sort()));
const commonFindings=[
 {id:"F01",text:"This review validates two completed local originals. It executes no Lean compiler, kernel checker, or proof audit."},
 {id:"F02",text:"Each original has one strict source compilation, replay of the same existing object, and one complete literal imported type/axiom audit. Every original exit code is zero."},
 {id:"F03",text:"The whole original object bytes were read and hashed. Terminal additionally has an exact whole Git base64 readback; RoomThree was recovered from its surviving original filesystem and is not claimed already Git-published."},
 {id:"F04",text:"All 173 and 177 original copied-file identities were checked against activation, native dependency receipts, and actual surviving original and destination reads. No old proof stage was launched."},
 {id:"F05",text:"Literal transitive imports are resolved from every exact old source. Terminal has 84 old modules and RoomThree has 86; their closures include one new target each."},
 {id:"F06",text:"The unchanged accepted runtime helper and compiler/checker binaries bind the original resource limits, runtime manifest, export receipt, and toolchain."},
 {id:"F07",text:"Each process is bounded by 8 GiB address space, 1200 CPU seconds, 1200 wall seconds, and one Lean thread. The original commands include warningAsError; autoImplicit false is enforced inside the exact source and audit rather than by a separate argv flag."},
 {id:"F08",text:"The source-only reviews 98+20 and 177+12 are reused for the exact current source/audit pins; no mathematical reproof or replacement source review is claimed."},
 {id:"F09",text:"Complete public headers are extracted at the top-level := by delimiter, retaining every nested let assignment and all original thirteen premises."},
 {id:"F10",text:"The audit contains the complete expanded type, the exact thirteen-argument theorem application, and one fully qualified endpoint query. It is compared byte-for-byte with the prior reviewed literal example."},
 {id:"F11",text:"Compile and audit logs contain only the exact endpoint's standard propext, Classical.choice, and Quot.sound report; replay output is empty. No sorryAx or extra endpoint is accepted."},
 {id:"F12",text:"The original metadata and RESULT status remain immutable. Their prior SOURCE_ONLY and PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION labels are historical authority and outcome records, not silently rewritten acceptance."},
 {id:"F13",text:"RoomThree consumes the exact Terminal object verified here plus the separately reviewed small room supplier. Root must apply final admission in dependency order; this peer review itself grants no ledger credit."},
 {id:"F14",text:"The generic-six control is reused solely for its already pinned runtime projection. None of its source targets or original stage counts is inferred as part of these two originals."},
 {id:"F15",text:"The sealed Terminal archive and all prior failures remain unchanged. This review reads committed original files and surviving local evidence only, with no provider-original log or archive acquisition."},
 {id:"F16",text:"The recovered RoomThree evidence includes its full raw stage logs and actual object, resolving the earlier missing-custody qualification. A parsed RESULT alone was never treated as sufficient evidence."}
];
for(const f of commonFindings)findings.push(f);
for(const[label,r]of Object.entries(reports)){
 r.finding_count=findings.length;r.findings=findings;
 r.custody=label==="terminal"?{inventory:pin(inventoryRaw),canonical_commit:input.terminal_git_object_read.ref,complete_original_prefix:terminalPrefix,archive_library:inventory.archive_library,whole_git_object_readback:input.terminal_git_object_read}:{origin:"Surviving original filesystem, full bytes read after Root confirmed restoration",complete_original_directory:input.collection.originals.room.output,object_git_id_status:"computed_from_actual_bytes_not_claimed_created",publication_owner:"root"};
}
return {schema:"p196-independent-paired-terminal-room-original-batch-v1",status:"PASS_BOTH_ORIGINAL_FULL13_ENDPOINTS",reviewer:"verification_route",originals:reports,shared_check_count:checks.filter(x=>!["terminal","room"].includes(x.scope)).length,total_check_count:checks.length,checks,finding_count:findings.length,findings,original_native_processes:6,review_native_processes:0,provider_original_acquisitions:0,ref_mutations:0,acceptance_credit:0,final_admission_owner:"root"};
})
