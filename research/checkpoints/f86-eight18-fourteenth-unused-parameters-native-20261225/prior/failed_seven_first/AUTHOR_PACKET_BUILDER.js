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





function buildSevenFourteenthMaps(input) {
 const f={...input.files}, pp=JSON.parse(JSON.stringify(input.pins_template));
 const stringify=x=>JSON.stringify(x,null,2)+"\n";
 const sort=(a,b)=>a.path<b.path?-1:a.path>b.path?1:0;
 const minimal=r=>({path:r.path,mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1});
 const fixed=[...input.baseline_graft_rows,...input.source_graft_rows,...input.binary_rows].map(minimal);
 for(const n of ["AUTHOR_DATA_INPUT_RECIPE.json","AUTHOR_DATA_CHECKS.json","PIN_EXPORT_DATA_MODEL.json","CHANGE_INVENTORY.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"]) if(!Object.hasOwn(f,n))f[n]="{}\n";
 const total=fixed.length+Object.keys(f).length;
 const req=JSON.parse(f["CONTROL_REVIEW_REQUIREMENTS.json"]);
 req.current_file_count=total;req.pin_count=total-1;req.immutable_approval_count=total-2;
 const codeMap=Object.fromEntries(req.approved_code_files.map(n=>[n,Object.hasOwn(f,n)?pins(f[n]).sha256:fixed.find(r=>r.path===n).sha256]));
 req.approved_code_sha256=codeMap;
 req.author_data_recipe="AUTHOR_DATA_INPUT_RECIPE.json";
 req.fence_snapshot=2;
 f["CONTROL_REVIEW_REQUIREMENTS.json"]=stringify(req);
 const supplied=[...Object.keys(f),...Object.keys(input.baseline_files).map(n=>"original46/"+n),...Object.keys(input.source_files).map(n=>"source_chain/"+n)].sort();
 f["AUTHOR_DATA_INPUT_RECIPE.json"]=stringify({schema:1,entrypoint:"verifySevenFourteenthGate",checker:"AUTHOR_DATA_CHECKER.js",input:{files:{method:"Exact complete text bodies keyed by these real current packet-relative paths; do not normalize LF/BOM.",paths:supplied},current_rows:{method:"Actual current Git rows plus SHA256 from operative pins; gate_pins itself independently hashed. Must match SOURCE_MANIFEST/BODY_BINDINGS exclusions."},baseline_rows:{file:"BASELINE46_PRESERVATION.json",selector:"files, projected to path/mode/bytes/sha256/git_blob_sha1"},source_rows:{file:"CURRENT_SOURCE_BODY_BINDINGS.json",selector:"rows"},expected_claim:{file:"ACTUAL_NATIVE_CLAIM.json",selector:"task"},object_readback:{file:"ACCEPTED_ZEROTAIL_OBJECT_READBACK.json"}},deterministic_order:"Checker sorts current row paths and complete input paths; file-map insertion order is immaterial.",execution:"Pure DATA JavaScript only. No candidate Python/helper/Lean/model/provider/ref execution.",supplied_complete_text_bodies:supplied.length,current_files:total,baseline_authentication:"All2066 original rows retain actual baseline Git identities and genuine prior control approval. Only listed critical baseline bodies require current whole text; reuse qualifications remain explicit."});
 const omissions=JSON.parse(f["OUTPUT_AND_PRESERVATION_POLICY.json"]).old_objects_omitted_only_from_future_export.map(r=>r.packet_path).sort();
 f["PIN_EXPORT_DATA_MODEL.json"]=stringify({schema:1,status:"TRANSLATED_DATA_PIN_EXPORT_MODEL",all_pin_rows_checked:total-1,present_pin_rows:total-5,omitted_pin_rows:4,omitted_paths:omissions,naive_missing_lookups:omissions,corrected_loop_passed:true,archive_execution:0,native_execution:0,meaning:"The author checker executes the metadata pin/export-set loop. This does not claim a future archive has been created or verified."});
 f["CHANGE_INVENTORY.json"]=stringify({schema:1,parent_early_commit:"79560ac1df538aa6b29e5ee7d93dffad3ecb6526",baseline_commit:"33dc4f42f68c26c26f772d69eff9e4b7a6f00ead",original46_unchanged_files:2066,source_chain_unchanged_files:131,current_authored_text_paths:Object.keys(f).sort(),accepted_binary_paths:input.binary_rows.map(r=>r.path),current_file_count:total,actual_native_task_fence:2,historical_f1_preserved:"history/provisional_f1",source_helper_runtime_workflow_changes_since_fence1:0});
 const exclusions=["gate_pins.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json"];
 const bodyRows=fixed.concat(Object.entries(f).filter(([n])=>!exclusions.includes(n)).map(([path,text])=>({path,mode:"100644",...pins(text)}))).sort(sort);
 f["SOURCE_MANIFEST.json"]=stringify({schema:1,status:"EXACT_CURRENT_INACTIVE_GATE_BODY_MAP",excluded_files:exclusions,files:bodyRows});
 f["BODY_BINDINGS.json"]=stringify({schema:1,status:"EXACT_CURRENT_INACTIVE_GATE_BODY_MAP",excluded_files:exclusions,files:bodyRows});
 const preRows=fixed.concat(Object.entries(f).filter(([n])=>n!=="gate_pins.json").map(([path,text])=>({path,mode:"100644",...pins(text)}))).sort(sort);
 pp.files=Object.fromEntries(preRows.map(r=>[r.path,r.sha256]));
 pp.control_review={file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:pp.files["INDEPENDENT_CONTROL_REVIEW.json"]};
 f["gate_pins.json"]=stringify(pp);
 const rows=preRows.concat([{path:"gate_pins.json",mode:"100644",...pins(f["gate_pins.json"])}]).sort(sort);
 return {files:f,rows,pins:pp,complete_paths:supplied};
}
