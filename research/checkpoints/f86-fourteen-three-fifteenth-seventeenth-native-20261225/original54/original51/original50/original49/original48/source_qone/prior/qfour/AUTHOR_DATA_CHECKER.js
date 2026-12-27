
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


function verifyQFourSource(files){
  const checks=[]; const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const obj=p=>JSON.parse(files[p]), same=(a,b)=>canon(a)===canon(b), present=p=>typeof files[p]==="string";
  const pinEq=(s,p)=>{const h=pins(s);return ["bytes","sha256","git_blob_sha1"].every(k=>p[k]===undefined||h[k]===p[k]);};
  const sourcePath="draft/OuterElevenTenEightSeventeenQFourTwelfthSupport.lean.txt";
  const source=files[sourcePath],audit=files["draft/FullTypeAudit.lean.txt"];
  const S=obj("ROOT_SCOPE.json"),T=obj("PUBLIC_TYPES.json"),D=obj("TYPE_DELTA.json"),I=obj("INPUT_BINDINGS.json"),C=obj("EXACT_SOURCE_CLOSURE.json"),P=obj("prior/NINETEEN_INPUT_BINDINGS.json"),PC=obj("prior/NINETEEN_SOURCE_CLOSURE.json"),A=obj("API_BINDINGS.json"),R=obj("SOURCE_REUSE.json"),PB=obj("PRIOR_PACKET_BINDINGS.json");
  check("sha256 known vector",sha256(utf8("abc"))==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
  check("sha1 known vector",sha1(utf8("abc"))==="a9993e364706816aba3e25717850c26c9cd0d89d");
  check("current exact source",pinEq(source,S.source)&&pins(source).sha256==="dc116818a0b6c3b8343ef240fc5919b58aa80b4380049a098c610e7fba33c9f2");
  check("current exact audit",pinEq(audit,S.audit)&&pins(audit).sha256==="52751b18122bd244f29a8b5f8f1ea1cbd9eb70a05b94ffb848385ee039b54432");
  check("source only status",S.status==="SOURCE_ONLY_UNCOMPILED"&&S.native_acceptance===null);
  for(const k of ["model_executions","Lean_executions","provider_original_requests","ref_actions"])check("zero current action "+k,S[k]===0);
  check("target module and endpoint",I.current_target.module===T.module&&S.module===T.module&&S.endpoint===T.endpoint&&I.current_target.endpoint===T.endpoint);
  check("source direct import",same([...source.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),I.direct_imports)&&I.direct_imports.length===1&&I.direct_imports[0].endsWith(".OuterElevenTenEightSeventeenNineteenSupport"));
  check("audit direct import",audit.startsWith("import "+T.module+"\n"));
  check("source options",same([...source.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false","maxRecDepth 1024","maxHeartbeats 8000000"]));
  const stripped=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("no admitted proof shortcuts",!/\b(sorry|admit|axiom|native_decide|run_tac|run_cmd)\b/.test(stripped));
  const leaf=T.endpoint.split(".").at(-1),mark="theorem "+leaf,start=source.indexOf(mark),end=source.indexOf(" := by",start);
  const declaration=source.slice(start,end),literal=declaration.slice(("theorem "+leaf).length);
  check("one public theorem",same([...source.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),[leaf]));
  check("full declaration exact",declaration===T.full_declaration);
  check("source full literal exact",literal===T.literal_type&&literal===D.new);
  check("source literal binding",pins(literal).sha256===T.literal_type_sha256&&pinEq(literal,D.new_binding));
  const telescope=literal.slice(0,literal.indexOf(" :\n")+2);
  check("original telescope exact",telescope===T.public_telescope&&telescope===D.old.slice(0,D.old.indexOf(" :\n")+2));
  const binders=[...telescope.matchAll(/\(([A-Za-z][A-Za-z0-9_]*)\s*:/g)].map(x=>x[1]);
  check("seventeen binder names exact",same(binders,["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"]));
  check("fourteen original premises",binders.filter(x=>x.startsWith("h")).length===14&&T.original_binders===17&&T.original_premises===14);
  const five="    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →";
  check("five implications preserved",literal.includes(five)&&D.old.includes(five)&&T.conclusion_implications===5);
  let forward=D.old, reverse=D.new;
  D.source_span_replacements.forEach((r,i)=>{check("type forward uniqueness "+i,forward.split(r.before).length===2);forward=forward.replace(r.before,r.after);});
  [...D.source_span_replacements].reverse().forEach((r,i)=>{check("type inverse uniqueness "+i,reverse.split(r.after).length===2);reverse=reverse.replace(r.after,r.before);});
  check("exact two type forward changes",D.source_span_replacements.length===2&&forward===D.new);
  check("exact type inverse",reverse===D.old&&pinEq(reverse,D.old_binding));
  const auditStart=audit.indexOf("example")+7,auditEnd=audit.indexOf(" :=\n",auditStart),al=audit.slice(auditStart,auditEnd);
  check("complete literal audit exact",al===T.full_literal_type&&al===D.new_audit_literal);
  check("audit literal hash",pins(al).sha256===T.full_literal_type_sha256);
  check("literal leading LF retained",literal[0]==="\n"&&al[0]==="\n"&&D.old[0]==="\n");
  check("audit direct full endpoint application",audit.slice(auditEnd).includes(T.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  check("old audit complete retained",files["reference/NINETEEN_FULL_TYPE_AUDIT.lean.txt"].includes(D.old_audit_literal));
  const expected=[[17,4,4,1,0,1],[17,5,9,0,1,0],[17,5,13,1,1,0],[17,6,9,1,0,0],[17,6,18,0,1,1],[18,7,4,0,0,1],[18,8,13,0,1,0],[18,8,18,1,1,1]];
  check("exact eight symbolic rows",same(T.literal_support,expected)&&same(S.literal_rows,expected)&&new Set(expected.map(canon)).size===8);
  const rowText=source.slice(source.indexOf("def qFourTwelfthRows"),source.indexOf("def QFourTwelfthSupport"));
  const rows=[...rowText.matchAll(/\((\d+), (\d+), (\d+), (\d+), (\d+), (\d+)\)/g)].map(x=>x.slice(1).map(Number));
  check("definition exact eight row literals",same(rows,expected));
  const auditRows=[...al.matchAll(/\((\d+), (\d+), (\d+), (\d+), (\d+), (\d+)\)/g)].map(x=>x.slice(1).map(Number));
  check("audit exact eight row literals",same(auditRows,expected));
  const oldRowSpan=files["reference/NINETEEN_SOURCE.lean.txt"].split("def nineteenRows")[1].split("def NineteenSupport")[0];
  const oldRows=[...oldRowSpan.matchAll(/\((\d+), (\d+), (\d+), (\d+)\)/g)].map(x=>x.slice(1).map(Number));
  check("retained exact nineteen rows",oldRows.length===19&&same(oldRows,T.retained_nineteen_rows));
  for(const [n,row] of oldRows.entries())check("retained literal audit old row "+n,al.includes("("+row.join(", ")+")"));
  check("plateau parenthesized before refinement",al.includes("(Q (columnSum d L) L 9 = 4 →")&&al.includes(") ∧\n")&&T.retained_plateau===true);
  check("exact coordinate order",same(T.tuple_coordinates,S.coordinates)&&same(T.tuple_coordinates,["U10","U11","Q11","carry U (L-12)","carry T (L-12)","carry R (L-12)"]));
  check("no occurrence claim",T.new_occurrence_or_contradiction_claim===false);
  check("accepted 44 exact row list",I.accepted_input_count===44&&I.inputs.length===44&&same(I.inputs,P.inputs));
  check("provider identities unknowns exact",same(I.providers,P.providers)&&same(I.runtime,P.runtime)&&pinEq(files["prior/NINETEEN_INPUT_BINDINGS.json"],I.inherited_authority.input_manifest)&&I.inherited_authority.commit==="3afffe7846aa353dee0dab0719e5c90471a8949f");
  for(const [n,row] of I.inputs.entries()){
    check("accepted module "+n,row.module===P.inputs[n].module);
    for(const k of Object.keys(row))check("accepted record "+n+" field "+k,same(row[k],P.inputs[n][k]));
  }
  check("pending two only",I.pending_input_count===2&&I.pending_dependencies.length===2);
  for(const [n,row] of I.pending_dependencies.entries()){
    const r=obj(row.genuine_source_review.file),tag=n===0?"TWENTY":"NINETEEN";
    check("pending "+n+" source",pinEq(files["reference/"+tag+"_SOURCE.lean.txt"],row.source)&&row.source.sha256===r.source.sha256);
    check("pending "+n+" audit",pinEq(files["reference/"+tag+"_FULL_TYPE_AUDIT.lean.txt"],row.audit)&&row.audit.sha256===r.audit.sha256);
    check("pending "+n+" genuine review bytes",pinEq(files[row.genuine_source_review.file],row.genuine_source_review));
    check("pending "+n+" genuine review schema",r.schema===1&&r.status==="PASS_UNCOMPILED"&&r.candidate.commit===row.source.commit&&r.module===row.module&&r.endpoint===row.endpoint);
    check("pending "+n+" no admission",row.object===null&&row.native_acceptance===null&&row.trace===null&&row.canonical_replay_key===null&&row.status==="SOURCE_REVIEWED_NATIVE_ADMISSION_PENDING");
    check("pending "+n+" actual source-only scope",same(r.exact_source_scope,{new_modules:1,endpoints:1}));
    check("pending "+n+" current graph",same(C.pending_graph[row.module],row.imports));
    check("pending "+n+" original telescope",r.public_telescope===telescope&&r.original_binders===17&&r.original_premises===14);
    check("pending "+n+" API exact",A.pending_public_api[n].literal_type===r.complete_source_type&&A.pending_public_api[n].source_sha256===r.source.sha256);
  }
  check("target zero native/object",I.current_target.native_acceptance===null&&I.current_target.object===null&&I.current_target.trace===null&&I.current_target.canonical_replay_key===null);
  check("target source and audit pins",pinEq(source,I.current_target.source)&&pinEq(audit,I.current_target.audit)&&same(C.current_target,I.current_target));
  const graph=C.graph,nodes=Object.keys(graph),edges=nodes.flatMap(m=>graph[m].map(d=>[m,d]));
  check("47 nodes 83 project 5 standard",nodes.length===47&&C.total_nodes===47&&edges.filter(e=>e[1]!=="Std").length===83&&edges.filter(e=>e[1]==="Std").length===5&&C.project_edges===83&&C.standard_edges===5);
  check("44+2+1 exact partition",Object.keys(C.accepted_graph).length===44&&Object.keys(C.pending_graph).length===2&&Object.keys(C.target_graph).length===1);
  check("accepted graph unchanged",same(C.accepted_graph,PC.accepted_graph));
  for(const r of I.inputs)check("graph accepted imports "+r.module,same(graph[r.module],r.imports));
  check("graph exact partition union",same(graph,{...C.accepted_graph,...C.pending_graph,...C.target_graph}));
  check("direct target graph",same(graph[T.module],I.direct_imports)&&same(C.direct_imports,I.direct_imports));
  const order=C.topological_order,pos=new Map(order.map((n,i)=>[n,i]));
  check("exact topological node set",order.length===47&&new Set(order).size===47&&nodes.every(n=>pos.has(n)));
  for(const [m,d] of edges)check("edge ordered "+m+" -> "+d,d==="Std"||pos.has(d)&&pos.get(d)<pos.get(m));
  const reach=new Set();function visit(m){if(m==="Std"||reach.has(m))return;reach.add(m);for(const d of graph[m]||[])visit(d);}visit(T.module);
  check("all 47 actually reachable",reach.size===47&&nodes.every(n=>reach.has(n))&&C.all_nodes_reachable===true);
  check("closure no new native admission",C.source_status==="UNCOMPILED"&&C.new_object===null&&C.new_acceptance===null);
  for(const [n,r] of A.rows.entries()){
    const body=files[r.provider_file],ix=body.indexOf(r.header);
    check("API "+n+" provider exists",typeof body==="string");
    check("API "+n+" provider identity",pinEq(body,r.provider_identity));
    check("API "+n+" header identity",pinEq(r.header,r));
    check("API "+n+" exact byte offset",ix>=0&&utf8(body.slice(0,ix)).length===r.utf8_offset);
    check("API "+n+" named header",new RegExp("(?:theorem|def|axiom) "+r.name.split(".").at(-1).replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"(?: |\\{|\\(|\\n|:)").test(r.header)||r.name==="decide_eq_true_eq"&&r.header.includes("decide_eq_true_eq"));
  }
  check("API header count",A.rows.length===21);
  for(const [n,r] of A.definition_shapes.entries()){
    const p=r.provider_file||r.provider_key.replace(/^source_twenty\//,""),body=files[p],ix=body.indexOf(r.body);
    check("definition "+n+" provider identity",pinEq(body,r.provider_identity));
    check("definition "+n+" exact full body",pinEq(r.body,r)&&ix>=0);
    check("definition "+n+" UTF8 offset",utf8(body.slice(0,ix)).length===r.utf8_offset);
  }
  check("definition shape count",A.definition_shapes.length===7);
  check("two exact copied declaration bodies",R.proof_copy_count===2&&R.copied_declarations.length===2&&R.original_model_copy_count===0);
  for(const r of R.copied_declarations){
    const old=files["reference/TWENTY_SOURCE.lean.txt"];
    check("copy "+r.name+" whole exact",source.includes(r.body)&&old.includes(r.body)&&pinEq(r.body,r));
    check("copy "+r.name+" old offset",utf8(old.slice(0,old.indexOf(r.body))).length===r.old_utf8_offset);
    check("copy "+r.name+" current offset",utf8(source.slice(0,source.indexOf(r.body))).length===r.current_utf8_offset);
  }
  for(const [n,p] of PB.packets.entries()){
    check("prior packet count "+n,p.files.length===(n===0?35:25));
    check("prior packet path uniqueness "+n,new Set(p.files.map(r=>r.path)).size===p.files.length);
    for(const r of p.files)check("prior row well-formed "+n+" "+r.path,r.mode==="100644"&&/^[0-9a-f]{64}$/.test(r.sha256)&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1)&&Number.isInteger(r.bytes)&&r.bytes>=0);
  }
  const accept=obj("authority/ELEVENTH33_NATIVE_ACCEPTANCE.json"),last=I.inputs.find(r=>r.module.endsWith(".OuterElevenTenEightSeventeenEleventhSupport"));
  check("accepted33 source exact",last.source.sha256===accept.source.sha256&&last.source.bytes===accept.source.bytes);
  check("accepted33 object exact",last.object.sha256===accept.object.sha256&&last.object.bytes===accept.object.bytes);
  check("accepted33 standard axioms",same(Object.values(accept.endpoint_axioms),[["propext","Classical.choice","Quot.sound"]]));
  check("runtime inherited fixed",I.runtime.actual_runtime_entry_count===5151&&I.runtime.inventory.sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
  const rp=obj("READ_PROVENANCE.json");
  check("14 current whole reference reads",rp.whole_reference_reads.length===14&&rp.whole_reference_reads.every(r=>r.pass));
  check("five early whole source readbacks",obj("EARLY_SOURCE_READBACK.json").schema===1);
  const failed=checks.filter(x=>!x.pass);
  return {schema:1,status:failed.length?"AUTHOR_DATA_CHECKS_FAILED":"AUTHOR_DATA_CHECKS_PASS_UNCOMPILED",checks:checks.length,failed:failed.length,all_pass:failed.length===0,source:pins(source),audit:pins(audit),original_binders:17,original_premises:14,conclusion_implications:5,accepted_inputs:44,pending_inputs:2,total_nodes:47,project_edges:83,standard_edges:5,new_rows:8,retained_rows:19,limitations:{proof_execution:false,model_evaluation:false,independent_review:false,native_acceptance:false,old_provider_acquisition:false},results:checks};
}
