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




function buildRetry1Controller(original, authorities, boundary) {
 let s=original; const groups=[];
 function edit(label,before,after){if(s.split(before).length!==2)throw Error("Controller span "+label);groups.push({label,before,after,before_sha256:pins(before).sha256,after_sha256:pins(after).sha256});s=s.replace(before,after);}
 edit("QFour repaired source hash",'"dc116818a0b6c3b8343ef240fc5919b58aa80b4380049a098c610e7fba33c9f2"','"9740a5aaa95be8cfa774a18c915f08df642ed81ae21d514c9ea56b64215aa852"');
 edit("QOneTwo preventive source hash",'"eb880effa10dfb6a6447a679f595329a400a026c66ce2e14302dd07e8e35ce95"','"6e1533617fdde45ab063b27a0307284f8fa0032adf0ddfa12b7e892c10d37e64"');
 edit("Fresh retry branch","BRANCH = 'research/f86-eight17-qfour-qonetwo-native-20261225'","BRANCH = 'research/f86-eight17-qfour-qonetwo-retry1-native-20261225'");
 const line=s.split("\n").find(x=>x.startsWith("EXACT_SOURCE_AUTHORITIES = "));
 edit("Genuine current source authorities and actual schemas",line,"EXACT_SOURCE_AUTHORITIES = "+JSON.stringify(authorities));
 edit("Current independent control status",'and review.get("status") == "PASS_EIGHT17_QFOUR_QONETWO46_SOURCE_CONTROL_REVIEW_INACTIVE"','and review.get("status") == "PASS_EIGHT17_QFOUR_QONETWO_RETRY1_46_SOURCE_CONTROL_REVIEW_INACTIVE"');
 edit("Required retry preservation and resolution",
 '        "TWENTY_NINETEEN_REUSE_RECORDS.json","TARGET_DEPENDENCY_RESOLUTION.json","ADMISSION_RESOLUTION.json",\n',
 '        "TWENTY_NINETEEN_REUSE_RECORDS.json","TARGET_DEPENDENCY_RESOLUTION.json","ADMISSION_RESOLUTION.json",\n'+
 '        "RETRY1_BASELINE_CONTRACT.json","RETRY1_BASELINE_PRESERVATION.json","CURRENT_REPAIR_RESOLUTION.json",\n'+
 '        "prior/failed_original46/gate_pins.json","prior/failed_original46/INDEPENDENT_CONTROL_REVIEW.json",\n'+
 '        "failed_original46/ORIGINAL_FAILURE_RECEIPT.json","failed_original46/ORIGINAL_JOB_LOG.txt",\n');
 edit("Derive declaration from actual endpoint and source type",
 '        fields = authority["actual_schema_fields"]\n        need(source_review_field(source_review,fields["source_type"]) == source_type\n',
 '        fields = authority["actual_schema_fields"]\n'+
 '        reviewed_declaration = ("theorem " + source_review["endpoint"].rsplit(".",1)[1]\n'+
 '                                + source_review_field(source_review,fields["source_type"]))\n'+
 '        need(source_review_field(source_review,fields["source_type"]) == source_type\n');
 edit("No invented genuine review full_declaration field",
 '             and source_review_field(source_review,fields["full_declaration"]) == full_declaration\n',
 '             and reviewed_declaration == full_declaration\n');
 edit("Current repaired public metadata",
 '    four_public = read_json(packet / "source_qone/prior/qfour/PUBLIC_TYPES.json")\n    one_public = read_json(packet / "source_qone/PUBLIC_TYPES.json")\n',
 '    four_public = read_json(packet / "repaired_sources/QFour/PUBLIC_TYPES.json")\n    one_public = read_json(packet / "repaired_sources/QOneTwo/PUBLIC_TYPES.json")\n');
 edit("Historical descriptor retains historical targets",
 '    resolution = read_json(packet / "TARGET_DEPENDENCY_RESOLUTION.json")\n',
 '    prior_targets = read_json(packet / "prior/failed_original46/gate_pins.json")["targets"]\n    resolution = read_json(packet / "TARGET_DEPENDENCY_RESOLUTION.json")\n');
 edit("Historical selected source is not relabeled as repaired",
 '         and one_pending[2]["source"]["sha256"] == targets[0]["source_sha256"]\n         and one_pending[2]["audit"]["sha256"] == targets[0]["audit_sha256"]\n',
 '         and one_pending[2]["source"]["sha256"] == prior_targets[0]["source_sha256"]\n         and one_pending[2]["audit"]["sha256"] == prior_targets[0]["audit_sha256"]\n');
 edit("Current retry DATA boundary before input/native admission",
 '    handoff,manifest,modules,graph = validate_original_authority(packet,pins,helper,restore)\n',
 '    validate_retry1_boundary(packet,pins,files,targets)\n    handoff,manifest,modules,graph = validate_original_authority(packet,pins,helper,restore)\n');
 edit("Complete preserved-original/source-inverse/closure guard","def preflight(packet, pins):\n",boundary+"def preflight(packet, pins):\n");
 let inv=s;for(const g of [...groups].reverse()){if(inv.split(g.after).length!==2)throw Error("Inverse "+g.label);inv=inv.replace(g.after,g.before);}
 if(inv!==original)throw Error("Whole controller inverse");
 const suffix=x=>x.slice(x.indexOf("\ndef bind_restored("));
 if(suffix(s)!==suffix(original))throw Error("Native/restoration changed");
 return {source:s,delta:{schema:1,status:"EXACT_RETRY1_CONTROLLER_FORWARD_INVERSE",baseline:{commit:"384bed214fde08dded41adaf85b59d9bdc1979ea",file:"prior/failed_original46/run_gate.py",...pins(original)},current:{file:"run_gate.py",...pins(s)},groups,exact_inverse:true,restoration_main_suffix:{...pins(suffix(s)),byte_identical:true},native_body_changes:0}};
}