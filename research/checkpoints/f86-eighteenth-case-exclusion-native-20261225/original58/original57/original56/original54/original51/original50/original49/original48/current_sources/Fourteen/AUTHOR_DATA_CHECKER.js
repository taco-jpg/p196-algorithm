"use strict";
// Pure DATA checker. Supply complete immutable UTF8 packet bodies as an object.
// This file performs no network, filesystem, subprocess, Lean, model, or original-provider operation.

function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}

function canon(v){if(Array.isArray(v))return "["+v.map(canon).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";return JSON.stringify(v);}
function crc32(bytes){let c=0xffffffff;for(const b of bytes){c^=b;for(let i=0;i<8;i++)c=(c>>>1)^((c&1)?0xedb88320:0);}return((c^0xffffffff)>>>0).toString(16).padStart(8,"0");}
function from64(s){if(s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("noncanonical base64");const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];for(let i=0;i<s.length;i+=4){const n=(chars.indexOf(s[i])<<18)|(chars.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:chars.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:chars.indexOf(s[i+3]));a.push((n>>>16)&255);if(s[i+2]!=="=")a.push((n>>>8)&255);if(s[i+3]!=="=")a.push(n&255);}if(to64(a)!==s)throw Error("noncanonical base64 bits");return a;}
function to64(a){const c="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s="";for(let i=0;i<a.length;i+=3){const n=(a[i]<<16)|((a[i+1]??0)<<8)|(a[i+2]??0);s+=c[n>>>18]+c[(n>>>12)&63]+(i+1<a.length?c[(n>>>6)&63]:"=")+(i+2<a.length?c[n&63]:"=");}return s;}
function bytePin(a){return{bytes:a.length,sha256:sha256(a),git_blob_sha1:sha1(utf8("blob "+a.length+"\0").concat(a)),crc32:crc32(a)};}

function gitTreeHash(entries) {
 const sorted=[...entries].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const data=[];for(const e of sorted){data.push(...utf8(e.mode.replace(/^0(?=40000$)/,"")+" "+e.path+"\0"));for(let i=0;i<40;i+=2)data.push(parseInt(e.sha.slice(i,i+2),16));}
 return sha1([...utf8("tree "+data.length+"\0"),...data]);
}
function treeFromFiles(rows) {
 const node={};for(const r of rows){let p=node;const segs=r.path.split("/");for(const s of segs.slice(0,-1))p=p[s]??(p[s]={});p[segs.at(-1)]={_blob:r};}
 const trees={};function build(n,prefix){const entries=Object.entries(n).map(([path,x])=>x._blob?{path,mode:x._blob.mode,type:"blob",sha:x._blob.git_blob_sha1,size:x._blob.bytes}:{path,mode:"040000",type:"tree",sha:build(x,prefix?prefix+"/"+path:path)});const sha=gitTreeHash(entries);trees[prefix]={sha,tree:entries};return sha;}
 return {sha:build(node,""),trees};
}
function decodeCanonicalBase64(text){
 const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 if(text.length%4!==0)throw Error("Base64 length");
 const raw=[];
 for(let i=0;i<text.length;i+=4){
  const a=alpha.indexOf(text[i]),b=alpha.indexOf(text[i+1]),c=alpha.indexOf(text[i+2]),d=alpha.indexOf(text[i+3]);
  if(a<0||b<0)throw Error("Base64 leading alphabet");
  if(text[i+2]==="="){
   if(i+4!==text.length||text[i+3]!=="="||(b&15)!==0)throw Error("Base64 one-byte padding");
   raw.push((a<<2)|(b>>>4));
  }else if(text[i+3]==="="){
   if(i+4!==text.length||c<0||(c&3)!==0)throw Error("Base64 two-byte padding");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2));
  }else{
   if(c<0||d<0)throw Error("Base64 alphabet");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2),((c&3)<<6)|d);
  }
 }
 return raw;
}





function verifyFourteenPlateauSource({files}) {
  const checks=[]; const ck=(check,passed)=>checks.push({check,passed:!!passed});
  const J=p=>JSON.parse(files[p]); const eq=(a,b)=>canon(a)===canon(b);
  const t=J("PUBLIC_TYPES.json"), s=files[t.source.file], a=files[t.audit.file];
  const oldT=J("prior/Twelve/PUBLIC_TYPES.json"), i=J("INPUT_BINDINGS.json"), oldI=J("prior/Twelve/INPUT_BINDINGS.json");
  const c=J("EXACT_SOURCE_CLOSURE.json"), oldC=J("prior/Twelve/EXACT_SOURCE_CLOSURE.json");
  ck("source full bytes",eq(pins(s),{bytes:t.source.bytes,sha256:t.source.sha256,git_blob_sha1:t.source.git_blob_sha1}));
  ck("audit full bytes",eq(pins(a),{bytes:t.audit.bytes,sha256:t.audit.sha256,git_blob_sha1:t.audit.git_blob_sha1}));
  ck("exact original telescope",t.public_telescope===oldT.public_telescope);
  ck("original17/14/five",t.original_binders===17&&t.original_premises===14&&t.original_conclusion_implications===5);
  ck("original binder names",eq(Array.from(t.public_telescope.matchAll(/\((\w+)\s*:/g),m=>m[1]),["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  ck("source full declaration",s.includes(t.full_declaration+" := by"));
  ck("literal full imported audit",a.includes("example"+t.full_literal_type+" :=\n"));
  ck("audit direct application",a.includes(t.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  ck("one exact pending import",eq(s.match(/^import .+$/gm),["import "+oldT.module]));
  ck("original support retained",t.retained_Twelve_conclusion_exact===true&&t.retained_support_count===12&&t.tuple_deletions===0);
  ck("no new public premise",t.new_public_width_or_witness_premises===0&&t.new_conditional_antecedent==="columnSum d L 10 = 14");
  ck("no proof holes or evaluators",! /\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(s));
  ck("bounded elaborator settings",s.includes("set_option maxRecDepth 1024")&&s.includes("set_option maxHeartbeats 8000000"));
  ck("SAME actual predecessor joins",s.includes("hAP hPU hA8 hALow8 hP8 hPLow8\n          hP9 hPHigh10 hu14 hU11"));
  ck("conditional SAME second column",s.includes("have hLower12 := hIncomingNext hU11"));
  ck("current source uncompiled",t.status==="SOURCE_ONLY_UNCOMPILED"&&c.new_acceptance===null&&c.new_object===null);
  ck("exact46 accepted inputs",i.inputs.length===46&&eq(i.inputs,oldI.inputs)&&eq(i.inputs,J("authority/accepted_imports46.json").imports));
  for(const row of i.inputs) ck("accepted record "+row.module,eq(row,oldI.inputs.find(x=>x.module===row.module)));
  for(const key of ["providers","runtime","accepted_roots","project_prefixes","standard_imports"]) ck("accepted authority "+key,eq(i[key],oldI[key]));
  ck("pending count",i.pending_input_count===3&&i.pending_dependencies.length===3);
  for(const d of i.pending_dependencies){
    for(const key of ["source","audit"]){const x=d[key],raw=files[x.file];ck(d.module+" "+key,typeof raw==="string"&&pins(raw).sha256===x.sha256&&pins(raw).git_blob_sha1===x.git_blob_sha1&&pins(raw).bytes===x.bytes);}
    ck(d.module+" no native admission",d.native_acceptance===null&&d.object===null&&d.trace===null&&d.canonical_replay_key===null);
    if(d.genuine_source_review){const r=d.genuine_source_review,raw=files[r.file],o=J(r.file);ck(d.module+" genuine whole review",pins(raw).sha256===r.sha256&&pins(raw).bytes===r.bytes&&o.schema===1&&o.status==="PASS_UNCOMPILED"&&o.candidate.commit===d.source.commit);const b=d.genuine_source_review_bindings;ck(d.module+" exact review bindings",pins(files[b.file]).sha256===b.sha256&&pins(files[b.file]).git_blob_sha1===b.git_blob_sha1);}
    else ck(d.module+" review remains pending",d.independent_source_review===null);
  }
  ck("complete closure scope",c.accepted_inputs===46&&c.pending_inputs===3&&c.required_inputs===49&&c.total_nodes===50&&c.project_edges===86&&c.standard_edges===5&&c.new_modules===1&&c.endpoints===1);
  ck("exact extended graph",eq(c.graph,{...oldC.graph,[t.module]:[oldT.module]}));
  const seen=new Set();function walk(n){if(seen.has(n))return;seen.add(n);for(const x of c.graph[n]||[])if(c.graph[x])walk(x);}walk(t.module);
  ck("all50 reachable",seen.size===50&&c.all_nodes_reachable===true);
  const order=new Map(c.topological_order.map((x,j)=>[x,j]));
  for(const [n,ds] of Object.entries(c.graph))for(const d of ds)ck("topological "+n+" -> "+d,d==="Std"||order.get(d)<order.get(n));
  const api=J("API_BINDINGS.json");
  for(const r of api.rows){const b=files[r.provider_file],j=b.indexOf(r.header);ck("API "+r.name,j>=0&&utf8(b.slice(0,j)).length===r.utf8_offset&&pins(b).sha256===r.provider_identity.sha256&&pins(r.header).sha256===r.sha256);}
  for(const d of api.definition_shapes)ck("definition "+d.name,files[d.provider_file].includes(d.body)&&pins(d.body).sha256===d.sha256);
  const proof=J("PROOF_TYPE_BINDINGS.json");
  for(const h of proof.all_declaration_headers){const j=s.indexOf(h.header);ck("declaration "+h.name,j>=0&&utf8(s.slice(0,j)).length===h.utf8_offset&&pins(h.header).sha256===h.sha256);}
  ck("exact proof types",proof.complete_source_type===t.literal_type&&proof.complete_literal_audit_type===t.full_literal_type&&proof.public_telescope===t.public_telescope);
  const reuse=J("SOURCE_REUSE.json"),parent=files["pending/Twelve/Source.lean.txt"];
  function decl(text,name){const ms=Array.from(text.matchAll(/^(?:private\s+)?(?:theorem|def|abbrev|structure)\s+([^\s:(]+)/gm)),j=ms.findIndex(x=>x[1]===name);if(j<0)return "";return text.slice(ms[j].index,j+1<ms.length?ms[j+1].index:text.length).replace(/\n\/--[\s\S]*?-\s*\/\s*$/,"").trimEnd()+"\n\n";}
  for(const r of reuse.copied_declarations)ck("exact copied declaration "+r.name,decl(s,r.name)===decl(parent,r.name)&&pins(decl(s,r.name)).sha256===r.sha256);
  ck("new copied proof qualification",reuse.copied_count===15&&reuse.current_declarations===34&&reuse.current_theorems===33&&reuse.native_acceptance===null);
  const pb=J("PARENT_SOURCE_BINDINGS.json"),pm=J("prior/Twelve/SOURCE_MANIFEST.json");
  const expected=[...pm.files,{path:"SOURCE_MANIFEST.json",mode:"100644",...pins(files["prior/Twelve/SOURCE_MANIFEST.json"])}];
  ck("complete70 prior bindings",pb.files.length===70&&expected.length===70);
  for(const r of pb.files){const x=expected.find(x=>x.path===r.path);ck("prior binding "+r.path,!!x&&x.mode===r.mode&&x.bytes===r.bytes&&x.sha256===r.sha256&&x.git_blob_sha1===r.git_blob_sha1);}
  ck("actual prior packet tree",treeFromFiles(pb.files).sha===pb.parent.packet_tree);
  if(files["SOURCE_MANIFEST.json"]){for(const r of J("SOURCE_MANIFEST.json").files){if(r.path==="AUTHOR_DATA_CHECKS.json")continue;const raw=files[r.path];ck("current body "+r.path,typeof raw==="string"&&pins(raw).sha256===r.sha256&&pins(raw).git_blob_sha1===r.git_blob_sha1&&pins(raw).bytes===r.bytes);}}
  return {schema:1,status:checks.every(x=>x.passed)?"PASS_AUTHOR_DATA_ONLY_UNCOMPILED":"FAIL_AUTHOR_DATA_ONLY",check_count:checks.length,failed:checks.filter(x=>!x.passed),checks,executions:{Lean:0,checker:0,model:0,controller:0,helper:0,provider_original:0,ref:0}};
}
