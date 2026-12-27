(function reviewOlderAncestorOriginal(input) {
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
check("collection","read-only actual collection mode",input.collection.operation==="DATA_ONLY_READ_HASH_NO_IMPORT_NO_NATIVE"&&input.collection.native_processes===0&&input.collection.provider_original_acquisitions===0&&input.collection.ref_mutations===0);
check("collection","exact sole older-ancestor original",eq(Object.keys(input.collection.originals),["older"]));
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

const label="older",o=input.collection.originals.older,read=k=>getRaw(label,o.records[k]),a=JSON.parse(read("ACTIVATION.json")),result=JSON.parse(read("RESULT.json")),metadata=JSON.parse(read("ENDPOINTS.json")),reuse=JSON.parse(read("evidence/dependency-reuse.json")),source=read("source"),audit=read("ImportedAudit.lean");
const module="P196.Direct196Nongrowth.ElevenFiveFourGrowingAncestorZeroObstruction";
const peerPin={bytes:31229,sha256:"b52d4649cac7045bf7b9397becd3a94e80442ec05d86a76c6424b70c5dcf9b63",git_blob:"e672ba7ffe113f0f5e91b3671eee72cf78ae18e9"};
checkPin(label,"exact prior independent source review",input.source_review,peerPin);const peer=JSON.parse(input.source_review);
check(label,"reuse 123+14 exact source authority",peer.status==="PASS_SOURCE_API_MATHEMATICS_ONLY"&&peer.check_count===123&&peer.finding_count===14&&peer.module===module&&peer.full_endpoint_count===2);
check(label,"unchanged current source and complete audit",eq(peer.source,o.records.source)&&eq(peer.audit,o.records["ImportedAudit.lean"])&&peer.source.git_blob==="617567cc66b8f7c4d35fe20c1708258c326cd4f5"&&peer.audit.git_blob==="b157036bb93025e004d8e594817d2a732162872a");
check(label,"genuine activation and original source owner",o.records["ACTIVATION.json"].git_blob==="1f041b65768c803c5e15e4545a6a612cd243a5c0"&&a.source_commit==="1590c1af06d713774d57e52164fce79ed88a6739"&&result.source_commit===a.source_commit&&result.activation_blob===o.records["ACTIVATION.json"].git_blob);
check(label,"source peer and packet actually bound",a.review===peerPin.git_blob&&eq(corePin(a.source_packet),corePin(peer.packet))&&a.source_packet.git_blob==="20e79f8f0fbc975cb777cff604d04f6bf0b27cc7");
check(label,"actual original scope",eq(a.scope,{new_modules:1,full_endpoints:2,max_native:3,old_modules:1,old_native:0,closure:2})&&a.module===module&&o.module===module&&result.module===module);
check(label,"local successful result remains pending Root admission",a.status==="AUTHORIZED_SINGLE_LOCAL_ORIGINAL"&&result.status==="PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION"&&result.error===null&&result.github_run===null&&result.acceptance_credit===0&&result.native_processes===3&&result.old_native===0&&result.full_endpoints===2);
check(label,"actual driver and stage helper unchanged",eq(corePin(a.driver),runtime.driver.pin)&&a.stage_helper_sha256===runtime.stage_helper.pin.sha256);
check(label,"activation exact source audit metadata",eq(corePin(a.source),o.records.source)&&eq(corePin(a.audit),o.records["ImportedAudit.lean"])&&eq(corePin(a.endpoints),o.records["ENDPOINTS.json"]));
check(label,"full2 metadata and source pins",metadata.module===module&&metadata.full_endpoint_count===2&&metadata.endpoints.length===2&&eq(metadata.source,o.records.source)&&eq(metadata.audit,o.records["ImportedAudit.lean"]));
check(label,"sole accepted Foundation import",eq(imports(source),["P196.Foundations.LychrelDigitSums"])&&eq(imports(source),metadata.imports)&&audit.startsWith("import "+module+"\n"));
const decls=declarations(source),table=[],names=metadata.endpoints.map(x=>x.fully_qualified_name);
check(label,"exact two public theorem set",eq(Object.values(decls).filter(x=>!x.private&&x.kind==="theorem").map(x=>x.name),metadata.endpoints.map(x=>x.name)));
check(label,"exact endpoint name list and audit queries",eq(names,a.endpoint_names)&&eq([...audit.matchAll(/^#print axioms\s+([^\n]+)$/gm)].map(x=>x[1]),names)&&audit.match(/^example\b/gm)?.length===2);
for(let i=0;i<2;i++){
 const e=metadata.endpoints[i],d=decls[e.name],prior=peer.full_endpoint_table[i],count=[12,14][i];
 check(label,"complete public header "+e.name,compact(d.header)===compact(prior.complete_public_header)&&compact(d.header.slice(("theorem "+e.name).length))===compact(e.complete_type));
 check(label,"all exact public parameters "+e.name,eq(args(d.header,e.name),e.argument_names)&&e.argument_count===count&&prior.argument_count===count&&eq(prior.argument_names,e.argument_names));
 check(label,"complete literal imported audit "+e.name,audit.includes(e.complete_example)&&e.complete_example===prior.complete_literal_audit&&e.complete_example.endsWith("  exact "+e.fully_qualified_name+" "+e.argument_names.join(" ")+"\n"));
 table.push({name:e.name,fully_qualified_name:e.fully_qualified_name,argument_count:count,argument_names:e.argument_names,complete_public_header:d.header,complete_literal_audit:e.complete_example});
}
check(label,"source exact explicit strict options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
check(label,"audit actual reviewed autoImplicit setting and default elaboration budgets",audit.includes("set_option autoImplicit false")&&!/set_option (maxHeartbeats|maxRecDepth|Elab\.async)/.test(audit));
const bytes=decodeBase64(o.object.base64),obj={...sha256Bytes(bytes),git_blob:sha1Bytes(utf8("blob "+bytes.length+"\0").concat(bytes))};
check(label,"complete actual original object read and hashed",eq(obj,o.object.pin)&&obj.bytes===487632&&obj.sha256==="c84cb0b2734dbc17cdbf595874a8473d09107215aa41731e5562e58d7beee635");
check(label,"only original Foundation source object trace copied",eq(a.dependencies.map(x=>x.path),["P196/Foundations/LychrelDigitSums.lean","P196/Foundations/LychrelDigitSums.olean","P196/Foundations/LychrelDigitSums.trace"])&&Object.keys(reuse.files).length===3&&reuse.old_native===0);
for(const d of a.dependencies){const f=reuse.files[d.path],obs=o.dependency_file_observations[d.path];check(label,"actual whole copied original "+d.path,f.source===d.original_local_path&&f.destination===o.output+"/work/"+d.path&&f.bytes===d.bytes&&f.sha256===d.sha256&&eq(obs.actual_original,corePin(d))&&eq(obs.actual_destination,corePin(d)));if(d.path.endsWith(".lean"))checkPin(label,"exact Foundation source closure",input.collection.old_source_texts[d.path],d);}
check(label,"Foundation object is original accepted object",a.dependencies[1].sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
check(label,"actual unchanged runtime binary readbacks",o.runtime_executable_observations.compiler.sha256===receipt.lean_sha256&&o.runtime_executable_observations.checker.sha256===receipt.checker_sha256);
const stages=[];
for(const stage of ["compile","replay","audit"]){
 const index=["compile","replay","audit"].indexOf(stage),r=JSON.parse(read("evidence/"+stage+".json")),log=read("evidence/"+stage+".log");
 check(label,stage+" exact original stage in RESULT",eq(r,result.stages[index]));
 check(label,stage+" successful bounded actual process",r.stage===stage&&r.status==="PASS"&&r.exit_code===0&&r.seconds>=0&&r.seconds<1200&&!r.launch_error&&!r.binding_error);
 check(label,stage+" source audit old-copy binding",r.source_sha256===o.records.source.sha256&&r.audit_source_sha256===o.records["ImportedAudit.lean"].sha256&&r.dependency_reuse_sha256===o.records["evidence/dependency-reuse.json"].sha256);
 check(label,stage+" exact raw log",r.log_sha256===pin(log).sha256);
 check(label,stage+" exact original object",r.object_sha256===obj.sha256&&r.object_bytes===obj.bytes);
 check(label,stage+" standard resources and actual imports",eq(r.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&r.LEAN_NUM_THREADS==="1"&&r.cwd===o.output+"/work"&&r.LEAN_PATH===r.cwd);
 const target=o.output+"/work/"+module.replaceAll(".","/"),cmd=stage==="compile"?[a.compiler,"-DwarningAsError=true","-j1","-o",target+".olean",target+".lean"]:stage==="replay"?[a.checker,module]:[a.compiler,"-DwarningAsError=true","-j1",o.output+"/ImportedAudit.lean"];
 check(label,stage+" actual exact command",eq(r.command,cmd));
 if(stage==="compile")check(label,"fresh new compile no existing object",r.input_object_sha256===undefined);else check(label,stage+" same object replay and audit",r.input_object_sha256===obj.sha256);
 if(stage==="replay")check(label,"empty successful replay output",log==="");else check(label,stage+" all2 exact standard axiom reports",eq(axiomParse(log,names),result.axioms)&&names.every(n=>eq(result.axioms[n],["propext","Classical.choice","Quot.sound"])));
 stages.push({record_pin:o.records["evidence/"+stage+".json"],log_pin:o.records["evidence/"+stage+".log"],record:r});
}
const olderFindings=[
"Exact original strict compile, same-object kernel replay and full2 imported type/axiom audit all completed successfully. No native stage was executed by this review.",
"The exact prior independent 123+14 source review is reused; both complete 12- and 14-argument headers and literal type examples match.",
"Only the accepted Foundation source, object and trace were copied. Their original and destination bytes were actually read and hashed; old native count is zero.",
"The complete new original object was read from the surviving original output, not synthesized or reconstructed.",
"The unchanged runtime helper, driver, export receipt, manifest, compiler and checker retain their existing exact identities and resource bounds.",
"All three stage receipts bind the same source, audit and dependency-reuse receipt. Replay and audit consume and preserve the exact compile object.",
"Compile and audit logs contain only the two fully qualified endpoints and the standard three logical axioms; replay output is empty.",
"Source-local autoImplicit false is distinct from argv; the exact argv carries warningAsError and single-thread execution.",
"The original SOURCE_ONLY metadata and PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION result remain unchanged. Root alone grants final acceptance.",
"No provider-original acquisition, proof rerun, ref mutation or acceptance credit occurs in this review.",
"A reviewer-only initial assertion incorrectly expected the small literal audit to repeat all source budget options. The exact previously reviewed audit sets autoImplicit false and retains default elaboration budgets; its actual process limits and successful full-type check are independently bound. The initial checker and failure are preserved; no original file was changed."
].map((text,i)=>({id:"F"+String(i+1).padStart(2,"0"),text}));
return {schema:"p196-independent-older-ancestor-original-review-v1",status:"PASS_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT",reviewer:"verification_route",module,source_commit:a.source_commit,activation:o.records["ACTIVATION.json"],source:o.records.source,audit:o.records["ImportedAudit.lean"],metadata:o.records["ENDPOINTS.json"],original_result:o.records["RESULT.json"],object:obj,prior_source_review:peerPin,full_endpoint_count:2,argument_counts:[12,14],full_endpoint_table:table,stages,dependencies:{receipt:o.records["evidence/dependency-reuse.json"],files:a.dependencies,actual_whole_original_and_copy_reads:true,old_native:0},runtime:{helper:runtime.stage_helper.pin,driver:runtime.driver.pin,control:runtime.runtime_control.pin,export_receipt:runtime.runtime_receipt.pin,manifest:runtime.runtime_manifest.pin,executables:o.runtime_executable_observations},check_count:checks.length,checks,finding_count:olderFindings.length,findings:olderFindings,native_processes:0,original_native_processes:3,provider_original_acquisitions:0,ref_mutations:0,acceptance_credit:0,final_admission_owner:"root"};
})
