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



function verifyQFourRepair(files) {
 const checks=[]; const check=(label,passed,detail)=>{checks.push({check:label,passed:!!passed,...(detail===undefined?{}:{detail})});if(!passed)throw Error(label);};
 const parse=p=>JSON.parse(files[p]);const eq=(a,b)=>canon(a)===canon(b);
 const source=files["draft/OuterElevenTenEightSeventeenQFourTwelfthSupport.lean.txt"];
 const audit=files["draft/FullTypeAudit.lean.txt"],old=files["original/Source.lean.txt"];
 const delta=parse("PROOF_DELTA.json"),types=parse("PUBLIC_TYPES.json"),oldTypes=parse("original/PUBLIC_TYPES.json");
 const inp=parse("INPUT_BINDINGS.json"),cl=parse("EXACT_SOURCE_CLOSURE.json"),manifest=parse("authority/accepted_imports46.json");
 const fail=parse("failure/ORIGINAL_FAILURE_RECEIPT.json"),scope=parse("ROOT_SCOPE.json"),reuse=parse("SOURCE_REUSE.json");
 check("Exact failed original source",eq(pins(old),delta.original)&&pins(old).sha256==="dc116818a0b6c3b8343ef240fc5919b58aa80b4380049a098c610e7fba33c9f2");
 check("Exact repaired source",eq(pins(source),delta.repaired));
 check("Exactly five private proof spans",delta.groups.length===5);
 let fwd=old;for(const [i,g] of delta.groups.entries()){check("Unique original span "+i,fwd.split(g.before).length===2);check("Span before hash "+i,pins(g.before).sha256===g.before_sha256);check("Span after hash "+i,pins(g.after).sha256===g.after_sha256);check("Original byte offset "+i,pins(old.slice(0,old.indexOf(g.before))).bytes===g.original_utf8_offset);check("Repaired byte offset "+i,pins(source.slice(0,source.indexOf(g.after))).bytes===g.repaired_utf8_offset);fwd=fwd.replace(g.before,g.after);}
 check("Exact whole forward transformation",fwd===source);
 let inv=source;for(const g of [...delta.groups].reverse()){check("Unique inverse span: "+g.label,inv.split(g.after).length===2);inv=inv.replace(g.after,g.before);}
 check("Exact whole inverse",inv===old);
 const headers=s=>[...s.matchAll(/^(?:private )?theorem\s[\s\S]*? := by/gm)].map(m=>m[0]);
 const hs=headers(source),ho=headers(old);
 check("All twenty-one theorem headers exact",hs.length===21&&eq(hs,ho));
 for(let i=0;i<hs.length;i++)check("Theorem header "+i,hs[i]===ho[i]);
 const marker="theorem actual196_0001000_ten_eight_seventeen_q_four_twelfth_support";
 check("Exact entire public suffix",source.slice(source.indexOf(marker))===old.slice(old.indexOf(marker))&&eq(pins(source.slice(source.indexOf(marker))),delta.public_suffix));
 check("Full source declaration literal present",source.includes(types.full_declaration+" := by"));
 check("Full expanded literal audit present",audit.includes(types.full_literal_type));
 check("Complete leading LF types preserved",types.literal_type.startsWith("\n")&&types.full_literal_type.startsWith("\n")&&types.literal_type===oldTypes.literal_type&&types.full_literal_type===oldTypes.full_literal_type);
 check("Original17/14/five shape unchanged",types.original_binders===17&&types.original_premises===14&&types.conclusion_implications===5&&types.public_telescope===oldTypes.public_telescope);
 check("Exact audit hash retained",pins(audit).sha256===oldTypes.audit_sha256&&types.audit_sha256===oldTypes.audit_sha256);
 const t=JSON.parse(JSON.stringify(types));t.source_sha256=oldTypes.source_sha256;t.source_status=oldTypes.source_status;
 check("Only current source hash/status changed in type metadata",eq(t,oldTypes));
 check("Current target source/audit hashes exact",eq(inp.current_target.source,{file:"draft/OuterElevenTenEightSeventeenQFourTwelfthSupport.lean.txt",...pins(source)})&&eq(inp.current_target.audit,{file:"draft/FullTypeAudit.lean.txt",...pins(audit)}));
 check("Exact eight support tuples unchanged",types.literal_support.length===8&&eq(types.literal_support,oldTypes.literal_support));
 check("No introduced proof escape",!/\b(native_decide|sorry|admit)\b/.test(delta.groups.map(g=>g.after).join("\n"))&&!/^\s*(axiom|constant)\s/m.test(delta.groups.map(g=>g.after).join("\n")));
 check("Original import and options exact",eq(source.match(/^(?:import|set_option).*$/gm),old.match(/^(?:import|set_option).*$/gm)));
 check("Observed original identity exact",fail.original.run===51949006588&&fail.original.job===160616452457&&fail.original.attempt===1&&fail.original.head==="384bed214fde08dded41adaf85b59d9bdc1979ea");
 check("Actual compile log exact",pins(files["failure/ACTUAL_COMPILE.log"]).bytes===8264&&pins(files["failure/ACTUAL_COMPILE.log"]).sha256==="49d406780f49ca3b0c26047912fabde272d7d200f61af24190440296692c7d2b");
 const errors=[...files["failure/ACTUAL_COMPILE.log"].matchAll(/\.lean:(\d+):\d+: error:/g)].map(m=>Number(m[1]));
 check("Observed twelve diagnostics at six source locations",errors.length===12&&eq([...new Set(errors)],[80,424,478,503,603,606]));
 check("Failed recovered sorryAx not accepted",files["failure/ACTUAL_COMPILE.log"].includes("sorryAx")&&fail.new_objects===0&&fail.official_replays===0&&fail.imported_audits===0&&fail.qone_two_stages===0);
 check("Original acquisition boundary exact",fail.original.job_log_calls_spent===1&&fail.original.artifact.calls_spent===0);
 check("Source-only gate remains disabled",inp.enabled===false&&scope.enabled===false&&scope.source_only===true&&scope.native_acceptance===null);
 check("All46 accepted records unchanged",manifest.imports.length===46&&eq(inp.inputs,manifest.imports)&&inp.accepted_input_count===46&&inp.pending_input_count===0&&inp.pending_dependencies.length===0);
 check("All original providers unchanged",eq(inp.providers,manifest.providers));
 for(const rec of manifest.imports){
  const got=inp.inputs.find(x=>x.module===rec.module);
  check("Complete accepted record "+rec.module,eq(got,rec));
  check("Accepted source authority "+rec.module,eq(got.source,rec.source));
  check("Accepted object authority "+rec.module,eq(got.object,rec.object));
  check("Accepted imports exact "+rec.module,eq(cl.accepted_graph[rec.module],rec.imports));
 }
 check("Root native admission exact",pins(files["authority/ROOT_NATIVE_ACCEPTANCE.json"]).sha256==="05b8d3b553e69ad632ef5778f69c2eb3fbefdd0a1e71a41ba5b9c06dbdeb8895");
 check("Source graph47/83/5",Object.keys(cl.graph).length===47&&cl.total_nodes===47&&cl.project_edges===83&&cl.standard_edges===5);
 check("Exact accepted graph keys",eq(Object.keys(cl.accepted_graph).sort(),manifest.imports.map(x=>x.module).sort()));
 let project=0,std=0;for(const [m,ds] of Object.entries(cl.graph)){check("Graph row matches declared imports "+m,m===types.module?eq(ds,inp.direct_imports):eq(ds,manifest.imports.find(x=>x.module===m).imports));for(const d of ds){if(d in cl.graph){project++;check("Topological dependency precedes consumer "+m+" / "+d,cl.topological_order.indexOf(d)<cl.topological_order.indexOf(m));}else{std++;check("Standard boundary is Std only",d==="Std");}}}
 check("Graph edge recount",project===83&&std===5);
 const seen=new Set();function visit(n){if(seen.has(n))return;seen.add(n);for(const d of cl.graph[n]??[])if(d in cl.graph)visit(d);}visit(types.module);
 check("Every exact dependency is reachable",seen.size===47&&cl.all_nodes_reachable===true);
 check("No pending dependency or object",cl.pending_inputs===0&&cl.pending_dependencies.length===0&&cl.new_object===null&&cl.new_acceptance===null&&inp.current_target.object===null);
 check("Historical42 source packet binding count",reuse.historical_full_42_body_bindings.length===42);
 check("Historical original source review retained",parse("original/INDEPENDENT_SOURCE_REVIEW.json").candidate.commit==="6c44fec9d1baad3df710c7dfd6630799070f1a36"&&pins(files["original/INDEPENDENT_SOURCE_REVIEW.json"]).sha256==="29b8937c788423a3da0f68569baf31217699f77d495024e70304ca2fb2e64926"&&reuse.current_review===null);
 const api=parse("API_BINDINGS.json");
 for(const row of api.APIs){check("Complete API body hash: "+row.name,eq(pins(files[row.provider.file]),{bytes:row.provider.bytes,sha256:row.provider.sha256,git_blob_sha1:row.provider.git_blob_sha1}));check("Exact primary API header: "+row.name,files[row.provider.file].includes(row.exact_header));}
 check("Explicit nil elimination present",source.includes("exact False.elim (List.not_mem_nil hNil)"));
 check("Exactly eight grounded scalar membership leaves, without arithmetic reevaluation",source.includes("all_goals unfold QFourTwelfthSupport\n  all_goals decide")&&delta.groups[1].after.startsWith("  rcases hcases with h | h | h | h | h\n")&&delta.groups[2].after.startsWith("  rcases hcases with h | h | h\n"));
 check("Both local C alias changes explicit",source.includes("  change C 9 = 9 at hC9\n  change C 10 = 9 at hC10\n"));
 check("B local carry normalization explicit",source.includes("  have hcBLocal : carry B (L + 1) = 0 := hcB\n"));
 return {schema:1,status:"PASS_SOURCE_REPAIR_DATA_CHECKS_UNCOMPILED",check_count:checks.length,failed_count:checks.filter(x=>!x.passed).length,checks,qualification:"Pure JavaScript text/hash/graph/inverse checks only. No Lean, checker, model, Python AST, project helper, controller, native or original provider execution. The actual failed source remains rejected; mathematical and elaboration correctness of the repair require independent review and first compilation."};
}
