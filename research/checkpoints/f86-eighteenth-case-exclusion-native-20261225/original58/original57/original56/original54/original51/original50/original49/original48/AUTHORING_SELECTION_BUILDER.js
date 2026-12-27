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



function buildSelection(common,sourceFiles,reviews,reviewBodies,targets,oldPins,oldImports,cached,qoneRows,baselineRows,claim,collectorState){

const H = new Function("s", common + "return pins(s);");
const j = x => JSON.stringify(x, null, 2) + "\n";
const assert = (v,m) => { if(!v) throw Error(m); };
assert(H("abc").sha256==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","hash vector");
const roots={
 current:"research/checkpoints/f86-eight17-qfour-qonetwo-native-20261225",
 baseline:"research/checkpoints/f86-eight17-twenty-nineteen-native-20261225",
 qone:"research/checkpoints/f86-eight17-q-one-two-symbolic-exclusion-source-20261225",
 qfour:"research/checkpoints/f86-eight17-qfour-twelfth-symbolic-support-source-20261225",
 projection:"research/checkpoints/f86-twenty-nineteen-original-projection-20261225/original/"
};
const branch="research/f86-eight17-qfour-qonetwo-native-20261225";
const data={roots,branch,workflow:".github/workflows/"+branch.replace("research/","research-")+".yml",
 scope:{accepted_inputs:46,new_modules:2,new_endpoints:2,native_stages:6},
 limits:oldPins.limits,targets,files:{},reused:[],source_authorities:{},endpoints:[]};
const fields={source_type:["complete_source_type"],literal_audit_type:["complete_literal_audit_type"],
 full_declaration:["full_declaration"],public_telescope:["public_telescope"],original_binders:["original_binders"],
 original_premises:["original_premises"],conclusion_implications:["conclusion_implications"]};
for(const [i,k] of ["qfour","qone"].entries()){
 const t=targets[i],p=JSON.parse(sourceFiles[k]["PUBLIC_TYPES.json"]),r=reviews[k];
 const label=t.label;
 const source=sourceFiles[k]["draft/"+t.module.split(".").at(-1)+".lean.txt"];
 const audit=sourceFiles[k]["draft/FullTypeAudit.lean.txt"];
 assert(H(source).sha256===t.source_sha256 && H(audit).sha256===t.audit_sha256,"selected exact bytes");
 const sourceType=source.split("theorem "+t.endpoints[0].split(".").at(-1))[1].split(" := by")[0];
 const auditType=audit.split("\nexample")[1].split(" :=")[0];
 assert(sourceType===r.complete_source_type && auditType===r.complete_literal_audit_type,"review full type");
 assert(p.literal_type===sourceType && p.full_literal_type===auditType,"actual public fields");
 assert(p.original_binders===17&&p.original_premises===14&&p.conclusion_implications===5,"original17/14/five");
 data.files[t.source_file]=source;data.files[t.audit_file]=audit;
 const path=k==="qfour"?"source_qone/authority/qfour_review":"source_reviews/QOneTwo";
 const packet=k==="qfour"?"source_qone/prior/qfour":"source_qone";
 const reviewBody=reviewBodies[k],bindings=sourceFiles[k]["INDEPENDENT_BINDINGS.json"];
 data.source_authorities[t.module]={
 file:path+"/INDEPENDENT_SOURCE_REVIEW.json",...H(reviewBody),
 review_commit:k==="qfour"?"ad208ad9f7dd66ae9403f5284fc75f4da9fbc916":"d88e5c510681f09a83ce58211508704fa5ffccdc",
 candidate_commit:k==="qfour"?"6c44fec9d1baad3df710c7dfd6630799070f1a36":"6cd6d9a06036fc21591122b53e6609562ee5ae8e",
 bindings_file:path+"/INDEPENDENT_BINDINGS.json",bindings_bytes:H(bindings).bytes,bindings_sha256:H(bindings).sha256,
 bindings_git_blob_sha1:H(bindings).git_blob_sha1,source_packet:packet,
 source_manifest_schema:k==="qfour"?"path-record-list":"path-keyed-map",
 actual_schema_fields:fields
 };
 if(k==="qone"){data.files[path+"/INDEPENDENT_SOURCE_REVIEW.json"]=reviewBody;data.files[path+"/INDEPENDENT_BINDINGS.json"]=bindings;}
 const rows=k==="qfour"?p.literal_support:p.literal_rows;
 data.endpoints.push({
 module:t.module,endpoint:t.endpoints[0],source_sha256:t.source_sha256,audit_sha256:t.audit_sha256,
 literal_type:sourceType,literal_type_sha256:H(sourceType).sha256,
 full_declaration:p.full_declaration,audit_literal_type:auditType,audit_literal_type_sha256:H(auditType).sha256,
 public_telescope:p.public_telescope,original_binders:17,original_premises:14,conclusion_implications:5,
 tuple_coordinates:p.tuple_coordinates,literal_support:rows,
 source_public_row_field:k==="qfour"?"literal_support":"literal_rows",
 source_public_type_field:"literal_type",
 retained_Nineteen_and_plateau:true,
 new_result:k==="qfour"?"Eight conditional six-coordinate Q9=4 rows on the SAME witness":"Q9=4 excluded; Q9 is 1 or 2; seventeen literal quadruples and incoming U10<=U11+9",
 native_acceptance:null
 });
}
assert(data.endpoints[0].literal_support.length===8&&data.endpoints[1].literal_support.length===17,"8/17 selected support");
assert(data.endpoints[0].public_telescope===data.endpoints[1].public_telescope,"same telescope");
const m=JSON.parse(sourceFiles.qone["SOURCE_MANIFEST.json"]);
for(const row of qoneRows){
 const p=row.path==="SOURCE_MANIFEST.json"?H(sourceFiles.qone["SOURCE_MANIFEST.json"]):m.files[row.path];
 assert(p && p.bytes===row.size&&p.git_blob_sha1===row.sha&&row.mode==="100644","source packet exact row "+row.path);
 data.reused.push({path:"source_qone/"+row.path,mode:row.mode,bytes:row.size,sha256:p.sha256,git_blob_sha1:row.sha,
 origin:{commit:"6cd6d9a06036fc21591122b53e6609562ee5ae8e",root:roots.qone,path:row.path},
 coverage:"Exact current Git row plus genuine complete source review; selected operative bodies independently read in preparation."});
}
for(const row of baselineRows){
 data.reused.push({...row,path:"original44/"+row.path,origin:{commit:"2313fcbe9a689b58ee7580116a5dfa9b03e7fe97",root:roots.baseline,path:row.path},
 coverage:"Exact successful bootstrap row retained; complete prior genuine controls and actual original projection authority reused."});
}
for(const name of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"]){
 data.files[name]=cached[name];
 assert(H(data.files[name]).sha256===oldPins.files[name],"unchanged helper/runtime "+name);
}
const oldGraph=Object.fromEntries(oldImports.imports.map(r=>[r.module,r.imports]));
const proposed=oldPins.targets.map(t=>({module:t.module,imports:t.source_imports}));
const acceptedGraph={...oldGraph,...Object.fromEntries(proposed.map(t=>[t.module,t.imports]))};
const targetGraph=Object.fromEntries(targets.map(t=>[t.module,t.source_imports]));
const graph={...acceptedGraph,...targetGraph};
const projectEdges=Object.values(graph).flat().filter(x=>x.startsWith("P196.")).length;
const standardEdges=Object.values(graph).flat().filter(x=>x==="Std").length;
assert(Object.keys(oldGraph).length===44&&Object.keys(acceptedGraph).length===46&&Object.keys(graph).length===48,"44+2+2 graph");
assert(projectEdges===84&&standardEdges===5,"84/5 edge census");
assert(JSON.stringify(graph)===JSON.stringify(JSON.parse(sourceFiles.qone["EXACT_SOURCE_CLOSURE.json"]).graph),"literal reviewed graph equality");
const seen=new Set(),stack=new Set(),topo=[];
function visit(n){if(n==="Std")return;assert(graph[n]&&!stack.has(n),"cycle/missing "+n);if(seen.has(n))return;stack.add(n);for(const c of graph[n])visit(c);stack.delete(n);seen.add(n);topo.push(n);}
targets.forEach(t=>visit(t.module));assert(seen.size===48,"full reachability");
data.closure={schema:1,status:"INACTIVE_46_INPUT_PROPOSAL_PENDING_ROOT_TWENTY_NINETEEN_ADMISSION",
 accepted_inputs:44,pending_admission_inputs:2,proposed_accepted_inputs:46,new_modules:2,endpoints:2,total_nodes:48,
 project_edges:84,standard_edges:5,accepted_graph:oldGraph,proposed_accepted_graph:acceptedGraph,target_graph:targetGraph,graph,topological_order:topo,
 source_history_unchanged:true,native_acceptance:null,new_object:null};
data.files["ENDPOINTS.json"]=j({schema:1,scope:data.scope,status:"SOURCE_REVIEWED_NATIVE_UNCOMPILED",endpoints:data.endpoints});
data.files["SOURCE_REVIEW_BINDINGS.json"]=j({schema:1,authorities:data.source_authorities,source_changes:0,review_relabeling:false});
data.files["ACTUAL_NATIVE_CLAIM.json"]=j(claim);
data.files["EXACT_SOURCE_CLOSURE.proposed.json"]=j(data.closure);
data.files["BASELINE_CONTRACT.json"]=j({schema:1,baseline:{commit:"2313fcbe9a689b58ee7580116a5dfa9b03e7fe97",root:roots.baseline,packet_tree:"9e6a8b8c78f0ea5375a0b5dedea347c0cbe22dcc",files:1448},
 current_preserved_prefix:"original44",all_original_bodies_retained:true,original_control_review:{commit:"ccc8be9f65bc14d01258e34ef2565218b27255b6",...H(cached["INDEPENDENT_CONTROL_REVIEW.json"])},
 original_scope:oldPins.new_scope,proposed_scope:data.scope,limits:data.limits,old_native_reexecutions:0});
data.files["PREPARATION_STATUS.json"]=j({schema:1,status:"INACTIVE_PREPARATION_PENDING_ROOT_20_19_ADMISSION_AND_CURRENT_CONTROL_REVIEW",
 enabled:false,selected_sources:targets.map(t=>({module:t.module,source_sha256:t.source_sha256,audit_sha256:t.audit_sha256})),
 native_scope:data.scope,admission:null,known_accepted_inputs:44,proposed_additional_inputs:2,
 original_artifact_collector:collectorState,new_native_processes:0,old_native_reexecutions:0,
 project_helpers_executed:0,provider_original_requests:0,ref_mutations:0,local_materialization:false,
 qualification:"This preparation does not promote console projections into accepted inputs. A separately frozen exact root-admission amendment is required before final control approval or activation."});
return data;

}
