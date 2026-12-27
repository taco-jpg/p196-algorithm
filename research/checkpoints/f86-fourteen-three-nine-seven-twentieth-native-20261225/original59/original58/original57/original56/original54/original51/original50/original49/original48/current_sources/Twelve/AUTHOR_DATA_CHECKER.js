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






function verifyTwelveSourceMetadata(input) {
  const files=input.files, checks=[];
  const eq=(a,b)=>canon(a)===canon(b);
  const check=(name,ok)=>checks.push({check:name,passed:!!ok});
  const j=p=>JSON.parse(files[p]);
  const pin=p=>pins(files[p]);
  const specCheck=(label,file,spec)=>{
    check(label+" body exists",typeof files[file]==="string");
    if(typeof files[file]!=="string")return;
    const p=pin(file);
    for(const k of ["bytes","sha256","git_blob_sha1"])if(spec[k]!==undefined)
      check(label+" "+k,p[k]===spec[k]);
  };
  const sourcePath="draft/OuterElevenTenEightSeventeenTwelveSupport.lean.txt";
  const auditPath="draft/FullTypeAudit.lean.txt";
  const s=files[sourcePath],audit=files[auditPath],pub=j("PUBLIC_TYPES.json"),ib=j("INPUT_BINDINGS.json");
  const cl=j("EXACT_SOURCE_CLOSURE.json"),accepted=j("authority/accepted_imports46.json");
  const priorIB=j("pending/QOneTwo/INPUT_BINDINGS.json"),priorCL=j("pending/QOneTwo/EXACT_SOURCE_CLOSURE.json");
  const reuse=j("SOURCE_REUSE.json"),scope=j("ROOT_SCOPE.json"),api=j("API_BINDINGS.json"),type=j("PROOF_TYPE_BINDINGS.json");
  const delta=j("METADATA_COMPLETION_DELTA.json");
  check("exact current source50,437",pin(sourcePath).bytes===50437&&pin(sourcePath).sha256==="0c3798641468e081403c4ee43014211fd14f81030c6d79fbbeff0e8a62224dad");
  check("exact current audit4,594",pin(auditPath).bytes===4594&&pin(auditPath).sha256==="2c309d55501abb2c4d14d5605186ce442f634aa8a019296ad45ab00fcb120bca");
  specCheck("public source pin",sourcePath,pub.source);specCheck("public audit pin",auditPath,pub.audit);
  check("same original public telescope",pub.public_telescope===j("pending/QOneTwo/PUBLIC_TYPES.json").public_telescope);
  check("source declaration exact",s.includes(pub.full_declaration+" := by"));
  const apos=audit.indexOf("example")+7,aend=audit.indexOf(":=",apos);
  check("full literal audit exact with original leading LF",audit.slice(apos,aend).trimEnd()===pub.full_literal_type&&pub.full_literal_type.startsWith("\n"));
  check("audit direct endpoint application",audit.slice(aend).startsWith(":=\n  "+pub.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  check("source type leading LF",pub.literal_type.startsWith("\n"));
  check("type metadata source exact",type.complete_source_type===pub.literal_type&&type.complete_literal_audit_type===pub.full_literal_type);
  let depth=0,groups=[];let start=-1;
  for(let k=0;k<pub.public_telescope.length;k++){const c=pub.public_telescope[k];if(c==="("){if(depth===0)start=k;depth++;}else if(c===")"){depth--;if(depth===0)groups.push(pub.public_telescope.slice(start,k+1));}}
  check("all17 original binder groups",groups.length===17&&depth===0&&pub.original_binders===17);
  check("all14 original premise binders",groups.filter(x=>/^\(h/.test(x)).length===14&&pub.original_premises===14);
  check("five original implications retained",pub.conclusion_implications===5&&pub.literal_type.slice(pub.public_telescope.length).startsWith("\n    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →"));
  check("no new public assumptions",pub.new_public_width_or_witness_premises===0);
  check("one original pending direct import",s.match(/^import .+$/gm)?.join("\n")==="import "+priorIB.current_target.module);
  check("one exact target audit import",audit.match(/^import .+$/gm)?.join("\n")==="import "+pub.module);
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])
    check("unchanged source option "+option,s.includes(option));
  check("no proof escape syntax",!/\b(?:sorry|admit|native_decide)\b/.test(s)&&!/^axiom /m.test(s));
  check("scope is only one uncompiled source and endpoint",eq(scope.exact_source_scope,{new_modules:1,endpoints:1})&&scope.source_review===null&&scope.native_acceptance===null);
  check("historical root task snapshot unchanged",eq(scope.task_snapshot_observed,j("prior/nil9ef/ROOT_SCOPE.json").task_snapshot_observed));
  check("no invented historical task issuance",!("updatedAt" in scope.task_snapshot_observed));
  check("metadata completion no proof change",scope.metadata_completion_only===true&&scope.no_current_gate_or_native_authority===true);
  check("accepted inputs46 exact",ib.accepted_input_count===46&&ib.inputs.length===46&&eq(ib.inputs,priorIB.inputs)&&eq(ib.inputs,accepted.imports));
  check("all accepted provider fields exact",eq(ib.providers,priorIB.providers)&&eq(ib.providers,accepted.providers));
  check("all runtime fields exact",eq(ib.runtime,priorIB.runtime));
  check("all historical accepted roots and prefixes exact",eq(ib.accepted_roots,priorIB.accepted_roots)&&eq(ib.project_prefixes,priorIB.project_prefixes)&&eq(ib.standard_imports,priorIB.standard_imports));
  check("new no native input actions",ib.enabled===false&&ib.old_source_compilations===0&&ib.old_replays===0&&ib.canonical_key_updates===0);
  for(let i=0;i<46;i++){
    const row=ib.inputs[i],old=accepted.imports[i];
    check("accepted record exact "+row.module,eq(row,old));
    check("accepted graph imports exact "+row.module,eq(cl.accepted_graph[row.module],row.imports));
    check("accepted source identity retained "+row.module,eq(row.source,old.source));
    check("accepted object identity retained "+row.module,eq(row.object,old.object));
    check("accepted original authority retained "+row.module,eq(row.original_acceptance,old.original_acceptance));
  }
  const admission=j("authority/ROOT_NATIVE_ACCEPTANCE.json");
  check("genuine separate20/19 accepted components",admission.accepted_modules.length===2&&admission.accepted_modules.every(x=>ib.inputs.some(y=>y.module===x)));
  check("accepted manifest pin exact",pin("authority/accepted_imports46.json").sha256==="c036da0df64ae5d30d9863e6a1ae40cd6686b3b712ddda87b8045de2ad219c29");
  check("admission pin exact",pin("authority/ROOT_NATIVE_ACCEPTANCE.json").sha256==="05b8d3b553e69ad632ef5778f69c2eb3fbefdd0a1e71a41ba5b9c06dbdeb8895");
  const expected=[
    ["QFour","bd84a7669d1a5887a5b4640ffde40acb320b2538","8f20b9a3b347ec11d23d446c911ba4da080e8162","9740a5aaa95be8cfa774a18c915f08df642ed81ae21d514c9ea56b64215aa852",979],
    ["QOneTwo","020606ede52c6c8c00de9de31faad5ba5f5dce0e","300747341f34bad84dd87dff0c845c2bdc4dc192","6e1533617fdde45ab063b27a0307284f8fa0032adf0ddfa12b7e892c10d37e64",1187]
  ];
  check("two pending dependencies only",ib.pending_input_count===2&&ib.pending_dependencies.length===2);
  for(let i=0;i<2;i++){
    const [name,candidate,reviewCommit,sourceSHA,checkCount]=expected[i],d=ib.pending_dependencies[i],p="pending/"+name+"/",r=j(p+"INDEPENDENT_SOURCE_REVIEW.json");
    check("pending source-only status "+name,d.status==="GENUINELY_SOURCE_REVIEWED_UNCOMPILED"&&["native_acceptance","object","trace","canonical_replay_key"].every(k=>d[k]===null));
    check("pending current source origin "+name,d.source.commit===candidate&&d.source.sha256===sourceSHA);
    specCheck("pending source "+name,d.source.file,d.source);specCheck("pending audit "+name,d.audit.file,d.audit);
    specCheck("genuine review "+name,d.genuine_source_review.file,d.genuine_source_review);
    specCheck("genuine companion "+name,d.genuine_source_review_bindings.file,d.genuine_source_review_bindings);
    check("actual current source review candidate "+name,r.schema===1&&r.status==="PASS_UNCOMPILED"&&r.candidate.commit===candidate&&d.genuine_source_review.commit===reviewCommit);
    check("actual current source review shape "+name,eq(r.exact_source_scope,{new_modules:1,endpoints:1})&&r.original_binders===17&&r.original_premises===14);
    check("actual current source review body bindings "+name,r.source.sha256===d.source.sha256&&r.audit.sha256===d.audit.sha256&&r.endpoint===d.endpoint);
    check("actual independent count "+name,r.static_verification.check_count===checkCount&&(name==="QFour"?r.static_verification.failed===0:Array.isArray(r.static_verification.failed)&&r.static_verification.failed.length===0));
    check("pending actual import parsing "+name,files[d.source.file].match(/^import .+$/gm)?.map(x=>x.slice(7)).join("|")===d.imports.join("|"));
    check("pending graph exact "+name,eq(cl.pending_graph[d.module],d.imports));
    check("historical exact source metadata retained "+name,eq(j(p+"INPUT_BINDINGS.json"),name==="QOneTwo"?priorIB:j("pending/QFour/INPUT_BINDINGS.json")));
  }
  check("only QFour observed old failure",ib.pending_dependencies[0].observed_history.first_compile_returncode===1&&ib.pending_dependencies[0].observed_history.repaired_source_execution===false);
  check("QOneTwo static-only zero actual stages",ib.pending_dependencies[1].observed_history.classification==="STATIC_ONLY"&&ib.pending_dependencies[1].observed_history.observed_native_stages===0&&ib.pending_dependencies[1].observed_history.observed_Lean_failure===null);
  check("current closure pending resolution matches",eq(cl.pending_dependencies,ib.pending_dependencies));
  check("current target source and audit",eq(cl.current_target,ib.current_target));
  check("target null proof authority",["independent_source_review","native_acceptance","object","trace","canonical_replay_key"].every(k=>ib.current_target[k]===null));
  check("49nodes46accepted2pending1target",Object.keys(cl.graph).length===49&&cl.total_nodes===49&&cl.accepted_inputs===46&&cl.pending_inputs===2&&cl.required_inputs===48&&cl.new_modules===1&&cl.endpoints===1);
  const allEdges=Object.entries(cl.graph).flatMap(([from,to])=>to.map(dep=>({from,to:dep})));
  check("85 project edges and5 Std edges",allEdges.filter(x=>x.to!=="Std").length===85&&allEdges.filter(x=>x.to==="Std").length===5&&cl.project_edges===85&&cl.standard_edges===5);
  check("accepted graph exact immutable ancestry",eq(cl.accepted_graph,priorCL.accepted_graph));
  const reachable=new Set(),visiting=new Set();let noCycle=true,closed=true;
  function walk(m){if(m==="Std")return;if(visiting.has(m)){noCycle=false;return;}if(reachable.has(m))return;if(!cl.graph[m]){closed=false;return;}visiting.add(m);for(const x of cl.graph[m])walk(x);visiting.delete(m);reachable.add(m);}
  walk(pub.module);
  check("all49 nodes reachable on exact same graph",reachable.size===49&&noCycle&&closed&&cl.all_nodes_reachable===true);
  check("topological order exact inherited prefix",eq(cl.topological_order.slice(0,-1),priorCL.topological_order)&&cl.topological_order.at(-1)===pub.module);
  for(const [module,deps] of Object.entries(cl.graph))check("dependency-before-consumer "+module,deps.every(d=>d==="Std"||cl.topological_order.indexOf(d)<cl.topological_order.indexOf(module)));
  check("target graph exact one direct import",eq(cl.target_graph,{[pub.module]:[priorIB.current_target.module]}));
  check("only three metadata replacements",delta.modifications.length===3&&eq(delta.modifications.map(x=>x.path).sort(),["AUTHORING_HISTORY.json","CURRENT_PENDING_DEPENDENCIES.json","ROOT_SCOPE.json"]));
  for(const row of delta.modifications){specCheck("metadata inverse original "+row.path,row.prior_file,row.before);specCheck("metadata replacement "+row.path,row.path,row.after);}
  for(const row of reuse.unchanged_twelve_candidate.complete_original_bindings){
    const p=delta.modifications.some(x=>x.path===row.path)?"prior/nil9ef/"+row.path:row.path;
    specCheck("all16 original source bodies retained "+row.path,p,row);
  }
  function decs(body){
    const ms=[...body.matchAll(/^(?:(?:private|protected) )?(?:theorem|def|abbrev) ([A-Za-z0-9_'.]+)/gm)];
    return ms.map((m,i)=>{let v=body.slice(m.index,i+1<ms.length?ms[i+1].index:body.length);const k=v.indexOf("\n/--");if(k>=0)v=v.slice(0,k);v=v.replace(/\n#print axioms[\s\S]*$/,"").replace(/\nend [\s\S]*$/,"").trimEnd();return{name:m[1],index:m.index,text:v,header:v.slice(0,v.indexOf(":="))};});
  }
  const ds=decs(s),byName=Object.fromEntries(ds.map(x=>[x.name,x]));
  check("42 declarations39 theorems",ds.length===42&&ds.filter(x=>/^(private )?theorem /.test(x.text)).length===39);
  check("full declaration type binding count",type.all_declaration_headers.length===42);
  for(const row of type.all_declaration_headers){
    const d=byName[row.name];check("exact source declaration "+row.name,!!d&&eq(pins(d.text),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1})&&d.header===row.header&&utf8(s.slice(0,d.index)).length===row.offset);
  }
  check("exact15 copied declarations",reuse.exact_copied_declarations===15&&reuse.declarations.filter(x=>x.reuse).length===15);
  for(const row of reuse.declarations){
    const d=byName[row.name];check("declaration reuse source binding "+row.name,!!d&&pins(d.text).sha256===row.sha256);
    if(row.reuse){const p=row.reuse.provider_file,idx=files[p].indexOf(d.text);check("complete copied provider identity "+row.name,eq(pin(p),row.reuse.provider_identity));check("byte-exact copied proof span "+row.name,idx>=0&&utf8(files[p].slice(0,idx)).length===row.reuse.utf8_offset);}
  }
  const tupleRows=(body,name)=>{const start=body.indexOf("def "+name+" "),end=body.indexOf("\n\n",start);return [...body.slice(start,end).matchAll(/\((\d+), (\d+), (\d+), (\d+)\)/g)].map(m=>m.slice(1).map(Number));};
  const priorRows=tupleRows(files["pending/QOneTwo/Source.lean.txt"],"seventeenRows"),twelve=tupleRows(s,"twelveRows"),excluded=tupleRows(s,"excludedRows");
  check("literal17 prior rows",priorRows.length===17);
  check("literal12 current rows exact",twelve.length===12&&eq(twelve,pub.literal_rows));
  check("exact5 symbolic exclusions",excluded.length===5&&eq(excluded,pub.removed_rows));
  check("literal set partition no finite model",new Set(priorRows.map(canon)).size===17&&new Set(twelve.map(canon)).size===12&&new Set(excluded.map(canon)).size===5&&eq(priorRows.filter(x=>!excluded.some(y=>eq(x,y))),twelve));
  check("single nil-tail repair remains present",s.includes("simp only [excludedRows, List.mem_cons, List.mem_singleton,\n    List.not_mem_nil, or_false, Prod.mk.injEq] at h"));
  check("both SAME incoming bounds in public type",pub.new_bounds.length===2&&pub.literal_type.includes("columnSum d L 10 ≤ columnSum d L 11 + 9")&&pub.literal_type.includes("columnSum d L 11 ≤ columnSum d L 10 + 1"));
  check("actual SAME growing data is the copied approved QFour span",reuse.declarations.some(x=>x.name==="actual_growing_data"&&x.reuse?.provider_file==="pending/QFour/Source.lean.txt"));
  check("actual palindrome small-row API used",s.includes("have hsmall := canonical_three_nongrowth_small")&&s.includes("have hsmall11 := hFuture.2 11"));
  check("physical exclusion uses same actual columnSum row",s.includes("physical_not_excluded (columnSum d L) L hU hT hR hQA hL12")&&s.includes("hcU hcT hcR hg hFuture.1 h0 h1 hIncoming.2.1"));
  for(const row of api.rows){
    specCheck("complete API provider "+row.name,row.provider_file,row.provider_identity);
    const at=files[row.provider_file].indexOf(row.header);
    check("exact API header and offset "+row.name,at>=0&&utf8(files[row.provider_file].slice(0,at)).length===row.utf8_offset&&eq(pins(row.header),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1}));
  }
  for(const row of api.definition_shapes){
    specCheck("complete definition provider "+row.name,row.provider_file,row.provider_identity);
    const at=files[row.provider_file].indexOf(row.body);
    check("exact definition bytes and offset "+row.name,at>=0&&utf8(files[row.provider_file].slice(0,at)).length===row.utf8_offset&&eq(pins(row.body),{bytes:row.bytes,sha256:row.sha256,git_blob_sha1:row.git_blob_sha1}));
  }
  check("API no elaboration claimed",api.source_api_execution===false);
  for(const packet of reuse.current_pending_source_packets){
    check("complete original packet manifest count "+packet.name,packet.full_original_bindings.length===(packet.name==="QFour"?28:31));
    const manifest=j(packet.manifest.file);
    check("manifest rows are exact originals "+packet.name,eq(packet.full_original_bindings.slice(0,-1),manifest.files));
    specCheck("original packet manifest itself "+packet.name,packet.manifest.file,packet.manifest);
    check("no retrospective complete reads claimed "+packet.name,packet.read_qualification.includes("does not claim a new full read"));
  }
  const manifest=j("SOURCE_MANIFEST.json");
  const expectedPaths=Object.keys(files).filter(p=>p!=="SOURCE_MANIFEST.json").sort();
  check("complete source manifest exact pathset",eq(manifest.files.map(x=>x.path).sort(),expectedPaths)&&eq(manifest.exclusions,["SOURCE_MANIFEST.json"]));
  for(const row of manifest.files){check("safe immutable source packet path "+row.path,!row.path.split("/").some(x=>["","..","."].includes(x))&&!row.path.includes("TRANSFER_PRIVATE"));check("ordinary exact mode "+row.path,row.mode==="100644");specCheck("complete file binding "+row.path,row.path,row);}
  check("source review pending not author approval",manifest.independent_source_review===null&&manifest.native_acceptance===null);
  const failed=checks.filter(x=>!x.passed);
  return{schema:1,status:failed.length?"FAILED_DATA_CHECKS":"PASS_AUTHOR_DATA_CHECKS_UNCOMPILED",
    checks:checks.length,passed:checks.length-failed.length,failed,results:checks,
    exact_scope:{accepted_inputs:46,pending_inputs:2,new_modules:1,endpoints:1,total_nodes:49,project_edges:85,standard_edges:5},
    source:pin(sourcePath),audit:pin(auditPath),native_acceptance:null,independent_approval:false,
    execution:{Lean:0,checker:0,model:0,controller:0,project_helper:0,original_provider:0,ref_mutation:0},
    qualification:"DATA checks verify exact bodies, literal rows, API headers, types, closure, and provenance. They do not execute the symbolic proof, enumerate a history model, or constitute independent source review."};
}
