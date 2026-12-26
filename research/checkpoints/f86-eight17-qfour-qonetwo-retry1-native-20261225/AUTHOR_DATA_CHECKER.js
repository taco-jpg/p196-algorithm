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





function verifyQFourQOneTwoRetry1Gate(d) {
 const checks=[];
 function check(name,value,detail){const r={check:name,passed:!!value};if(detail!==undefined)r.detail=detail;checks.push(r);}
 const eq=(a,b)=>canon(a)===canon(b),J=x=>JSON.stringify(x,null,2)+"\n";
 const f=d.files, reuse=d.reused_rows, read=n=>{if(typeof f[n]!=="string")throw Error("Missing complete input "+n);return JSON.parse(f[n]);};
 const old=n=>f["prior/failed_original46/"+n]??f[n];
 const p=read("gate_pins.json"),prior=read("prior/failed_original46/gate_pins.json"),pr=read("prior/failed_original46/INDEPENDENT_CONTROL_REVIEW.json");
 const scope={accepted_inputs:46,new_modules:2,new_endpoints:2,native_stages:6};
 const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 const expectedStatus="PASS_EIGHT17_QFOUR_QONETWO_RETRY1_46_SOURCE_CONTROL_REVIEW_INACTIVE";
 check("disabled exact scope and limits",p.enabled===false&&eq(p.new_scope,scope)&&eq(p.limits,limits));
 check("original native schema retained",p.schema==="p196-r64-eight17-qfour-qonetwo-native-v1"&&p.schema===prior.schema);
 check("fresh exact branch and workflow",p.proposed_branch==="research/f86-eight17-qfour-qonetwo-retry1-native-20261225"&&p.proposed_workflow===".github/workflows/research-f86-eight17-qfour-qonetwo-retry1-native-20261225.yml");
 check("genuine current claim snapshot",eq(read("ACTUAL_NATIVE_CLAIM.json").task,{taskId:"p196-r64-eight17-qfour-qonetwo-native-46-2-2",agentNumber:64,owner:"bowen",fence:2,expiresAt:1798291125216,status:"active",resultEventId:null,updatedAt:1798290225216})&&p.native_task_fence===2);
 const allRows=Object.entries(f).map(([path,body])=>({path,mode:"100644",...pins(body)})).concat(reuse);
 const by=Object.fromEntries(allRows.map(r=>[r.path,r]));
 check("unique complete current file domain",allRows.length===Object.keys(by).length);
 check("all current row modes regular",allRows.every(r=>r.mode==="100644"));
 check("only declared unchanged bodies use identity reuse",eq(reuse,read("REUSED_BODY_BINDINGS.json").rows)&&reuse.every(r=>f[r.path]===undefined));
 check("pins include every current body except self",eq(Object.keys(p.files).sort(),Object.keys(by).filter(n=>n!=="gate_pins.json").sort()));
 for(const [i,r]of allRows.entries())if(r.path!=="gate_pins.json")check("current_pin_"+i,p.files[r.path]===r.sha256);
 check("descriptor has exactly two keys",eq(Object.keys(p.control_review).sort(),["file","sha256"])&&p.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&p.control_review.sha256===p.files["INDEPENDENT_CONTROL_REVIEW.json"]);
 check("control approval explicitly pending",read("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_RETRY1_CONTROL_REVIEW"&&read("INDEPENDENT_CONTROL_REVIEW.json").candidate_approval===null);
 const exclusions=["gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json"];
 const manifestRows=allRows.filter(r=>!exclusions.includes(r.path)).sort((a,b)=>a.path.localeCompare(b.path));
 for(const name of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){const x=read(name);check("complete map "+name,eq(x.files,manifestRows)&&eq(x.exclusions,exclusions)&&x.file_count===allRows.length);check("five-field row schema "+name,x.files.every(r=>eq(Object.keys(r).sort(),["bytes","git_blob_sha1","mode","path","sha256"])));}
 check("original activated pins exact",pins(f["prior/failed_original46/gate_pins.json"]).sha256==="9583ae55d9dfda46a90eea9a6b28e5dfaee0b5b7ef5de45fbf72bfa803627d65"&&prior.enabled===true);
 check("prior genuine review exact",pins(f["prior/failed_original46/INDEPENDENT_CONTROL_REVIEW.json"]).sha256==="b88e2b8fad6269da00c7c4d0b2bb7894cb4df5ecb02ec824445137726f6ded62"&&pr.schema===1&&pr.status==="PASS_EIGHT17_QFOUR_QONETWO46_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(pr.approved_scope,scope)&&eq(pr.approved_limits,limits));
 check("old approval map matches old activated input map",eq(pr.approved_immutable_input_sha256,Object.fromEntries(Object.entries(prior.files).filter(([n])=>n!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 const kept=read("RETRY1_BASELINE_PRESERVATION.json").rows;
 check("all1644 original paths preserved",kept.length===1644&&eq(kept.map(x=>x.original_path).sort(),Object.keys(prior.files).concat(["gate_pins.json"]).sort()));
 for(const [i,r]of kept.entries()){const b=by[r.preserved_path],wanted=r.original_path==="gate_pins.json"?pins(f["prior/failed_original46/gate_pins.json"]).sha256:prior.files[r.original_path];check("original_preservation_"+i,!!b&&b.mode===r.mode&&b.bytes===r.bytes&&b.sha256===r.sha256&&b.git_blob_sha1===r.git_blob_sha1&&r.sha256===wanted);}
 const originalRows=kept.map(r=>({path:r.original_path,mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1}));
 check("reconstructed original actual packet tree",treeFromFiles(originalRows).sha==="0f7001e4a6e65285fb9d6fc36987be6fd28bd02e");
 const contract=read("RETRY1_BASELINE_CONTRACT.json");
 check("actual failed baseline contract",contract.baseline.commit==="384bed214fde08dded41adaf85b59d9bdc1979ea"&&contract.baseline.files===1644&&contract.baseline.packet_tree==="0f7001e4a6e65285fb9d6fc36987be6fd28bd02e"&&eq(contract.scope,scope)&&eq(contract.limits,limits));
 const codeNames=["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"];
 const req=read("CONTROL_REVIEW_REQUIREMENTS.json");
 check("exact current required status and fields",req.required_status===expectedStatus&&req.required_review_fields.schema===1&&req.required_review_fields.status===expectedStatus&&eq(req.required_review_fields.approved_scope,scope)&&eq(req.required_review_fields.approved_limits,limits));
 check("four exact code approvals",eq(req.required_review_fields.approved_code_sha256,Object.fromEntries(codeNames.map(n=>[n,p.files[n]]))));
 check("actual file approval counts",req.expected_current_files===allRows.length&&req.expected_gate_pins_rows===allRows.length-1&&req.expected_immutable_approval_rows===allRows.length-2);
 check("review descriptor requirement",eq(req.control_review_descriptor_exact_fields,["file","sha256"]));
 check("workflow and input handoff approvals",req.required_review_fields.approved_workflow_sha256===p.files["WORKFLOW.yml"]&&req.required_review_fields.approved_input_handoff_sha256===p.files["ACCEPTED46_HANDOFF.json"]);
 for(const n of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json","accepted_imports.json","ACCEPTED46_HANDOFF.json","ADMISSION_RESOLUTION.json","TWENTY_NINETEEN_REUSE_RECORDS.json"])
  check("unchanged original operative body "+n,p.files[n]===prior.files[n]);
 check("all runtime metadata exact",eq(p.runtime,prior.runtime)&&p.runtime.actual_runtime_entry_count===5151);
 check("accepted46 manifest byte identity",p.files["accepted_imports.json"]==="c036da0df64ae5d30d9863e6a1ae40cd6686b3b712ddda87b8045de2ad219c29");
 const accepted=read("accepted_imports.json"),acceptedGraph=Object.fromEntries(accepted.imports.map(r=>[r.module,r.imports]));
 check("exact46 unique accepted modules",accepted.imports.length===46&&new Set(accepted.imports.map(r=>r.module)).size===46);
 const endpoints=read("ENDPOINTS.json").endpoints,expectedSources=[
 ["QFour","bd84a7669d1a5887a5b4640ffde40acb320b2538","8f20b9a3b347ec11d23d446c911ba4da080e8162","9740a5aaa95be8cfa774a18c915f08df642ed81ae21d514c9ea56b64215aa852",41004,5,"6e5ecc41cd0a9df139b06ff5d4395a88cbbcece32ef70b4f107e081497e04516","86690263c0d9317d3e69f0fd5294b7ea7ce3e3e59125f245721024ac010bdc74"],
 ["QOneTwo","020606ede52c6c8c00de9de31faad5ba5f5dce0e","300747341f34bad84dd87dff0c845c2bdc4dc192","6e1533617fdde45ab063b27a0307284f8fa0032adf0ddfa12b7e892c10d37e64",20455,2,"436c49de95654d3d7f59dde1c1d6ecb0cfbbd2e5cf1dab9ef4436bbce4528984","1dab4c7e62a220d50a7be269100f013469f783f5179df97110ee1f061f46f49d"]];
 const graph={...acceptedGraph};

 check("two ordered new targets",p.targets.length===2&&endpoints.length===2);
 const currentInputs=[];
 for(let i=0;i<2;i++){
  const [label,candidate,reviewCommit,sourceSHA,sourceBytes,groups,reviewSHA,bindingsSHA]=expectedSources[i],t=p.targets[i],ep=endpoints[i],a=p.source_authorities[t.module],rp="repaired_sources/"+label;
  check("target source "+label,t.label===label&&t.source_sha256===sourceSHA&&t.source_bytes===sourceBytes&&t.audit_sha256===prior.targets[i].audit_sha256&&t.audit_bytes===prior.targets[i].audit_bytes);
  const source=f[t.source_file],audit=f[t.audit_file],review=read(a.file),bindings=read(a.bindings_file),types=read(rp+"/PUBLIC_TYPES.json"),input=read(rp+"/INPUT_BINDINGS.json"),closure=read(rp+"/EXACT_SOURCE_CLOSURE.json");
  const short=t.endpoints[0].split(".").pop(),marker="theorem "+short;
  check("selected complete source and audit "+label,source===f[rp+"/draft/"+t.module.split(".").pop()+".lean.txt"]&&audit===f[rp+"/draft/FullTypeAudit.lean.txt"]&&pins(source).sha256===sourceSHA&&pins(audit).sha256===t.audit_sha256);
  check("exact source/audit imports "+label,eq([...source.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),t.source_imports)&&eq([...audit.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),t.audit_imports));
  check("actual genuine source review "+label,a.review_commit===reviewCommit&&a.candidate_commit===candidate&&pins(f[a.file]).sha256===reviewSHA&&pins(f[a.bindings_file]).sha256===bindingsSHA&&review.schema===1&&review.status==="PASS_UNCOMPILED"&&review.candidate.commit===candidate&&review.source.sha256===sourceSHA&&review.source.bytes===sourceBytes&&review.audit.sha256===t.audit_sha256&&review.module===t.module&&review.endpoint===t.endpoints[0]&&eq(review.exact_source_scope,{new_modules:1,endpoints:1}));
  check("actual schema adapter "+label,a.source_manifest_schema==="path-record-list"&&!Object.hasOwn(a.actual_schema_fields,"full_declaration")&&eq(a.actual_schema_fields.source_type,["complete_source_type"])&&eq(a.actual_schema_fields.literal_audit_type,["complete_literal_audit_type"]));
  check("unique full source/audit declaration "+label,source.split(marker).length===2&&audit.split("\nexample\n").length===2);
  const sourceType=source.split(marker)[1].split(" := by")[0],auditType=audit.split("\nexample")[1].split(" :=")[0];
  check("complete literal source/audit review "+label,review.complete_source_type===sourceType&&review.complete_literal_audit_type===auditType&&review.full_type===sourceType&&review.full_literal_type===auditType&&ep.full_declaration===marker+sourceType&&ep.literal_type===sourceType&&ep.audit_literal_type===auditType&&types.literal_type===sourceType&&types.full_literal_type===auditType);
  check("leading-LF exact type serialization "+label,sourceType.startsWith("\n")&&auditType.startsWith("\n"));
  check("full original17/14/five telescope "+label,ep.public_telescope===review.public_telescope&&sourceType.startsWith(ep.public_telescope)&&auditType.startsWith(ep.public_telescope)&&(ep.public_telescope.match(/\([A-Za-z][A-Za-z0-9_]* :/g)||[]).length===17&&(ep.public_telescope.match(/\(h[A-Za-z0-9_]* :/g)||[]).length===14&&review.original_binders===17&&review.original_premises===14&&review.conclusion_implications===5);
  check("exact source/audit axiom print targets "+label,eq([...source.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),[short])&&eq([...audit.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(x=>x[1]),t.endpoints));
  const manifest=read(rp+"/SOURCE_MANIFEST.json");check("current source manifest list "+label,Array.isArray(manifest.files)&&manifest.files.length===(i===0?27:30));
  for(const [j,row]of manifest.files.entries()){const name=rp+"/"+row.path,q=by[name];check("source_packet_"+label+"_"+j,!!q&&q.mode===row.mode&&q.bytes===row.bytes&&q.sha256===row.sha256&&q.git_blob_sha1===row.git_blob_sha1);}
  const delta=read(rp+"/PROOF_DELTA.json"),oldSource=f[rp+"/original/Source.lean.txt"];
  check("old selected source preserved "+label,oldSource===f["prior/failed_original46/"+prior.targets[i].source_file]&&pins(oldSource).sha256===prior.targets[i].source_sha256&&delta.original.sha256===prior.targets[i].source_sha256&&delta.repaired.sha256===sourceSHA&&delta.groups.length===groups);
  let fw=oldSource,iv=source;
  for(const [j,g]of delta.groups.entries()){check("source_span_"+label+"_"+j,fw.split(g.before).length===2&&pins(g.before).sha256===g.before_sha256&&pins(g.after).sha256===g.after_sha256);fw=fw.replace(g.before,g.after);}
  for(const g of [...delta.groups].reverse()){check("source_inverse_span_"+label+"_"+g.label,iv.split(g.after).length===2);iv=iv.replace(g.after,g.before);}
  check("whole source inverse "+label,fw===source&&iv===oldSource);
  const headers=x=>[...x.matchAll(/^(?:private\s+)?theorem\s+[^\n]+/gm)].map(x=>x[0]);
  check("all original theorem headers "+label,eq(headers(source),headers(oldSource)));
  check("complete original public suffix "+label,source.slice(source.indexOf(marker))===oldSource.slice(oldSource.indexOf(marker)));
  check("unchanged accepted46 input authority "+label,input.accepted_input_count===46&&eq(input.inputs,accepted.imports));
  graph[t.module]=t.source_imports;
  check("same exact sequential source graph "+label,eq(closure.graph,graph)&&closure.accepted_inputs===46&&closure.total_nodes===47+i&&closure.project_edges===83+i&&closure.standard_edges===5);
  currentInputs.push(input);
 }
 check("exact retained support row counts",endpoints[0].literal_support.length===8&&endpoints[1].literal_support.length===17&&eq(endpoints[0].public_telescope,endpoints[1].public_telescope));
 const resolution=read("CURRENT_REPAIR_RESOLUTION.json"),pending=currentInputs[1].pending_dependencies;
 check("honest current pending dependency",currentInputs[0].pending_dependencies.length===0&&currentInputs[0].pending_input_count===0&&pending.length===1&&currentInputs[1].pending_input_count===1&&pending[0].module===p.targets[0].module&&pending[0].source.commit===expectedSources[0][1]&&pending[0].source.sha256===p.targets[0].source_sha256&&pending[0].audit.sha256===p.targets[0].audit_sha256&&pending[0].object===null&&pending[0].native_acceptance===null&&pending[0].trace===null&&pending[0].canonical_replay_key===null);
 check("separate current resolution",eq(resolution.current_qfour_pending,currentInputs[0].pending_dependencies)&&eq(resolution.current_qone_pending,pending)&&eq(resolution.current_source_authorities,p.source_authorities)&&eq(resolution.selected_order,p.targets.map(t=>t.module))&&resolution.current_native_acceptance===null&&resolution.QOneTwo_observed_native_stages===0);
 check("combined48-node graph unchanged",eq(read("EXACT_SOURCE_CLOSURE.json").graph,graph)&&read("EXACT_SOURCE_CLOSURE.json").total_nodes===48);
 const failure=read("failed_original46/ORIGINAL_FAILURE_RECEIPT.json"),runName="failed_original46/projected_original/r64-eight17-qfour-qonetwo-native/evidence/run.json",run=read(runName);
 check("whole saved original failure authority",pins(f["failed_original46/ORIGINAL_FAILURE_RECEIPT.json"]).sha256==="6245bbff72269702ac9b1dc3835f48a2fbe62c72be957e47b580420e482a3f97"&&pins(f[runName]).sha256==="e0f03d142c06334f3e6a704771a48edbdf7710b3c758c2d60efc7b5ab70ae14d");
 check("saved already-spent original log exact",pins(f["failed_original46/ORIGINAL_JOB_LOG.txt"]).bytes===784485&&pins(f["failed_original46/ORIGINAL_JOB_LOG.txt"]).sha256==="1f44bd4b987c9c999960839f47932b9c52c0326197c1e430fc59b497b81ad452");
 check("observed failure remains only first QFour compile",failure.original.run===51949006588&&failure.original.job===160616452457&&failure.original.head==="384bed214fde08dded41adaf85b59d9bdc1979ea"&&failure.new_objects===0&&failure.qone_two_stages===0&&failure.original.artifact.calls_spent===0&&run.status==="failed"&&run.native_processes_started===1&&run.targets.length===0&&run.stages.length===1&&run.stages[0].module===p.targets[0].module&&run.stages[0].stage==="compile"&&run.stages[0].returncode===1);
 check("original compile error log exact and rejected",pins(f["failed_original46/projected_original/r64-eight17-qfour-qonetwo-native/evidence/OuterElevenTenEightSeventeenQFourTwelfthSupport.compile.log"]).sha256==="49d406780f49ca3b0c26047912fabde272d7d200f61af24190440296692c7d2b"&&failure.diagnosis.failed_elaboration_sorryAx===true&&failure.diagnosis.accepted_axiom_claim===false);

 for(const [name,deltaName,count]of [["run_gate.py","CONTROLLER_DELTA.json",13],["WORKFLOW.yml","WORKFLOW_DELTA.json",8]]){
  const x=read(deltaName),before=f["prior/failed_original46/"+name],after=f[name];let fw=before,iv=after;
  check("exact mutation group count "+name,x.groups.length===count&&x.baseline.sha256===pins(before).sha256&&x.current.sha256===pins(after).sha256);
  for(const [i,g]of x.groups.entries()){const n=g.occurrences??1;check("forward_span_"+name+"_"+i,fw.split(g.before).length-1===n&&pins(g.before).sha256===g.before_sha256&&pins(g.after).sha256===g.after_sha256);fw=fw.split(g.before).join(g.after);}
  for(const [i,g]of [...x.groups].reverse().entries()){check("inverse_span_"+name+"_"+i,iv.split(g.after).length-1===(g.occurrences??1));iv=iv.split(g.after).join(g.before);}
  check("whole executable inverse "+name,fw===after&&iv===before);
 }
 const ctl=f["run_gate.py"],oldctl=f["prior/failed_original46/run_gate.py"];
 const suffix=x=>x.slice(x.indexOf("\ndef bind_restored("));
 const stage=x=>x.slice(x.indexOf("        def stage(target, stage_name, command, new_object=None):"),x.indexOf('        need(len(record["targets"])'));
 check("whole restoration/main suffix exact",suffix(ctl)===suffix(oldctl)&&pins(suffix(ctl)).bytes===16133&&pins(suffix(ctl)).sha256==="2cc435c49796bc1495c47f42ad30e4f457c713c2925ef876e30aac4c6e504bd3");
 check("native3921 engine exact",stage(ctl)===stage(oldctl)&&pins(stage(ctl)).bytes===3921&&pins(stage(ctl)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 check("strict current fence remains exact",ctl.includes('claim["fence"] == 2')&&ctl.includes('pins["native_task_fence"] == 2')&&ctl.includes('claim["fence"] == pins["native_task_fence"]'));
 check("no missing review field is invented",ctl.includes('and reviewed_declaration == full_declaration')&&!ctl.includes('fields["full_declaration"]'));
 check("genuine exact current source authority constant",ctl.includes("EXACT_SOURCE_AUTHORITIES = "+JSON.stringify(p.source_authorities)));
 check("current retry guard precedes original restoration checks",ctl.indexOf("    validate_retry1_boundary(packet,pins,files,targets)")<ctl.indexOf("    handoff,manifest,modules,graph = validate_original_authority(packet,pins,helper,restore)"));
 check("explicit source/old-preservation/failure checks retained",ctl.includes("def validate_retry1_boundary(")&&ctl.includes('len(kept) == 1644')&&ctl.includes('failure["qone_two_stages"] == 0')&&ctl.includes('resolution["QOneTwo_observed_native_stages"] == 0')&&ctl.includes('forward == new_text and inverse == old_text'));
 check("all verification failures propagate",ctl.includes('if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"')&&ctl.includes('if result["mode_failures"]:\n            result["status"] = "failed"')&&ctl.includes('if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"')&&ctl.includes('need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")'));
 const wf=f["WORKFLOW.yml"],exportContract=read("EVIDENCE_EXPORT_CONTRACT.json");
 check("quoted step with colon remains valid original text",wf.includes('- name: "Verify QFour then QOneTwo: two new modules and two complete endpoints"'));
 check("outer150 stage resource allocation unchanged",wf.includes("timeout-minutes: 150")&&eq(read("NATIVE_BOUNDARY.json").limits,limits));
 check("native process flags remain exact",ctl.includes('flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]'));
 check("current branch workflow and packet paths",wf.includes(p.proposed_branch)&&wf.includes(p.proposed_workflow)&&wf.includes("research/checkpoints/f86-eight17-qfour-qonetwo-retry1-native-20261225"));
 check("bootstrap preflight before runtime",wf.indexOf("run_gate.py")>=0&&wf.indexOf("--check")>=0&&wf.indexOf("--check")<wf.indexOf("Restore the exact previously exported runtime"));
 for(const [i,t]of p.targets.entries())for(const role of ["source","audit"]){const marker=JSON.stringify({bytes:t[role+"_bytes"],sha256:t[role+"_sha256"]});check("current projection identity "+i+"_"+role,wf.includes(marker)&&exportContract.projected_source_audit_pins.some(r=>r.bytes===t[role+"_bytes"]&&r.sha256===t[role+"_sha256"]));}
 check("same sealed archive then projection contract",exportContract.archive_sealed_before_projection===true&&exportContract.projection_members===15&&exportContract.original_archive==="r64-eight17-qfour-qonetwo-native-evidence.zip"&&exportContract.partial_or_absent_new_objects_are_not_accepted===true);
 check("retained historical binary omission remains explicit",eq(exportContract.exact_historical_bootstrap_omissions,JSON.parse(old("EVIDENCE_EXPORT_CONTRACT.json")).exact_historical_bootstrap_omissions));
 const config=read("CONFIG_DELTA.json"),currentProjection={...p};delete currentProjection.files;
 const oldProjection={...prior};delete oldProjection.files;
 let cf=JSON.parse(JSON.stringify(oldProjection)),ci=JSON.parse(JSON.stringify(currentProjection));
 check("exact nine non-file config groups",config.groups.length===9);
 for(const [i,g]of config.groups.entries()){check("config_forward_"+i,g.path.length===1&&eq(cf[g.path[0]],g.before));cf[g.path[0]]=g.after;}
 for(const [i,g]of [...config.groups].reverse().entries()){check("config_inverse_"+i,eq(ci[g.path[0]],g.after));ci[g.path[0]]=g.before;}
 check("complete config forward/inverse",eq(cf,currentProjection)&&eq(ci,oldProjection));
 ci.files=prior.files;
 check("complete original pins exact serialization recovered",J(ci)===f["prior/failed_original46/gate_pins.json"]);
 const nb=read("NATIVE_BOUNDARY.json"),ready=read("CURRENT_NATIVE_READINESS.json");
 check("sequential stop and cumulative objects",eq(nb.selected_order,p.targets.map(t=>t.module))&&eq(nb.stage_order,p.targets.flatMap(t=>["compile","official_replay","imported_audit"].map(stage=>({module:t.module,stage}))))&&eq(nb.cumulative_new_object_counts,[1,1,1,2,2,2])&&nb.stop_first_failure===true&&nb.retries===0&&nb.old_source_compilations===0&&nb.old_replays===0);
 check("fresh admission/control gate still pending",ready.enabled===false&&ready.independent_current_control_review===null&&ready.live_claim_check===null&&ready.unused_branch_check===null&&ready.current_main_or_writer_check===null&&ready.local_python_ast_check===null&&ready.local_controller_preflight===null&&ready.new_native_processes_started===0&&ready.original_endpoint_requests===0&&ready.ref_mutations===0);
 check("current recipe has only actual whole-body paths",eq(read("AUTHOR_DATA_BODY_INPUTS.json").paths.slice().sort(),Object.keys(f).sort())&&read("AUTHOR_CHECK_INPUTS.json").entrypoint==="verifyQFourQOneTwoRetry1Gate({files, reused_rows})");
 check("original artifact not silently acquired",contract.full_archive_custody===false&&failure.original.artifact.calls_spent===0);
 const failed=checks.filter(x=>!x.passed);
 return {schema:1,status:failed.length?"FAIL_AUTHOR_DATA_CHECKS":"PASS_AUTHOR_DATA_CHECKS_INACTIVE",check_count:checks.length,passed:checks.length-failed.length,failed,current_body_count:allRows.length,complete_utf8_bodies:Object.keys(f).length,unchanged_authenticated_body_reuses:reuse.length,scope,limits,controller_delta_groups:13,workflow_delta_groups:8,configuration_non_file_groups:9,original1644_preserved:true,source_native_status:"BOTH_REPAIRED_SOURCES_UNCOMPILED",observed_QOneTwo_native_stages:0,independent_control_approval:false,actions:{Python_AST:0,controller:0,helpers:0,Lean:0,checker:0,model:0,original_provider:0,refs:0},checks};
}


// The preceding function is retained verbatim as the historical9665927/fence2 DATA checker.
// Current authority-only reproduction uses the deterministic entrypoint below.
function verifyQFourQOneTwoFence3Gate(d) {
 const f=d.files,reuse=d.reused_rows,checks=[],eq=(a,b)=>canon(a)===canon(b),J=x=>JSON.stringify(x,null,2)+"\n";
 const check=(name,value)=>checks.push({check:name,passed:!!value});
 const read=n=>{if(typeof f[n]!=="string")throw Error("Missing complete f3 input "+n);return JSON.parse(f[n]);};
 const p=read("gate_pins.json"),old=read("prior/unactivated_f2/gate_pins.json"),delta=read("FENCE3_AUTHORITY_DELTA.json");
 const mods=delta.modified_files,modNames=mods.map(x=>x.path);
 const before=n=>f[modNames.includes(n)?"prior/unactivated_f2/"+n:n];
 const claim={taskId:"p196-r64-eight17-qfour-qonetwo-native-46-2-2",agentNumber:64,owner:"bowen",fence:3,expiresAt:1798294464344,status:"active",resultEventId:null,updatedAt:1798293564344};
 const allRows=Object.entries(f).map(([path,body])=>({path,mode:"100644",...pins(body)})).concat(reuse).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const by=Object.fromEntries(allRows.map(r=>[r.path,r]));
 const excluded=["gate_pins.json","INDEPENDENT_CONTROL_REVIEW.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json"];
 const oldMan=read("prior/unactivated_f2/SOURCE_MANIFEST.json");
 const oldRows=oldMan.files.concat(excluded.map(path=>({path,mode:"100644",...pins(before(path))})));
 const oldBy=Object.fromEntries(oldRows.map(r=>[r.path,r]));
 check("exact current f3 claim",eq(read("ACTUAL_NATIVE_CLAIM.json").task,claim)&&p.native_task_fence===3);
 check("exact root-reported900000ms issuance",claim.expiresAt-claim.updatedAt===900000&&claim.updatedAt>read("prior/unactivated_f2/ACTUAL_NATIVE_CLAIM.json").task.expiresAt);
 check("all current gates disabled",p.enabled===false&&old.enabled===false&&read("INDEPENDENT_CONTROL_REVIEW.json").candidate_approval===null);
 check("same scope and limits",eq(p.new_scope,old.new_scope)&&eq(p.limits,old.limits)&&eq(delta.scope,p.new_scope)&&eq(delta.limits,p.limits));
 check("scope remains46/2/2/6",eq(p.new_scope,{accepted_inputs:46,new_modules:2,new_endpoints:2,native_stages:6}));
 check("same route and workflow",p.proposed_branch===old.proposed_branch&&p.proposed_workflow===old.proposed_workflow);
 check("only one non-file pin field changes",eq(delta.pins_nonfile_delta,[{path:["native_task_fence"],before:2,after:3}]));
 const curProj={...p},oldProj={...old};delete curProj.files;delete oldProj.files;curProj.native_task_fence=2;
 check("whole non-file pin inverse",eq(curProj,oldProj));
 check("baseline1757 exact source map",oldRows.length===1757&&Object.keys(oldBy).length===1757&&oldMan.file_count===1757);
 check("actual baseline packet tree reconstructs",treeFromFiles(oldRows).sha==="078612a0b2c66c6b513d4c0d449bd179ee81ebc4");
 check("exact original f2 pins whole binding",pins(before("gate_pins.json")).sha256==="29477c5730cdffb6055a789daf82d62d454ef7ecfe8bd809b43d37df24b806fc");
 check("same genuine source and accepted authorities",eq(p.targets,old.targets)&&eq(p.source_authorities,old.source_authorities)&&eq(p.current_source_commits,old.current_source_commits)&&eq(p.runtime,old.runtime)&&eq(p.closure,old.closure));
 check("exact16 modified originals retained",mods.length===16&&new Set(modNames).size===16);
 for(const x of mods){
   const q=pins(f[x.preserved_path]),r=oldBy[x.path];
   check("complete f2 preserved original "+x.path,eq(q,x.before)&&r&&q.sha256===r.sha256&&q.git_blob_sha1===r.git_blob_sha1&&q.bytes===r.bytes&&r.mode===x.mode);
 }
 for(const r of oldRows){
   const target=modNames.includes(r.path)?"prior/unactivated_f2/"+r.path:r.path,b=by[target];
   check("all1757 baseline bodies preserved "+r.path,!!b&&b.mode===r.mode&&b.bytes===r.bytes&&b.sha256===r.sha256&&b.git_blob_sha1===r.git_blob_sha1);
 }
 check("whole current1774 rows unique",allRows.length===1774&&Object.keys(by).length===1774);
 const adds=allRows.filter(r=>!oldBy[r.path]).map(r=>r.path).sort();
 check("exact17 additive paths",eq(adds,delta.new_files.slice().sort())&&adds.length===17);
 const actualMods=allRows.filter(r=>oldBy[r.path]&&r.git_blob_sha1!==oldBy[r.path].git_blob_sha1).map(r=>r.path).sort();
 check("exact16 modified paths",eq(actualMods,modNames.slice().sort()));
 check("unchanged workflow body",pins(f["WORKFLOW.yml"]).sha256==="db9543902a7e5590c9ba92d67b497e2f904302db5e04bdb5d949447d64576e54"&&pins(f["WORKFLOW.yml"]).sha256===old.files["WORKFLOW.yml"]);
 const ctl=f["run_gate.py"],priorCtl=f["prior/unactivated_f2/run_gate.py"],groups=delta.controller.groups;
 check("one exact controller span contains two strict literals",groups.length===1&&groups[0].before.split(" == 2").length===3&&groups[0].after.split(" == 3").length===3);
 let forward=priorCtl,inverse=ctl;
 for(const g of groups){check("new controller span identity",pins(g.before).sha256===g.before_sha256&&pins(g.after).sha256===g.after_sha256&&forward.split(g.before).length-1===1&&inverse.split(g.after).length-1===1);forward=forward.replace(g.before,g.after);inverse=inverse.replace(g.after,g.before);}
 check("complete authority-only controller inverse",forward===ctl&&inverse===priorCtl);
 check("strict current fence3 guards",ctl.includes('claim["fence"] == 3')&&ctl.includes('pins["native_task_fence"] == 3')&&ctl.includes('claim["fence"] == pins["native_task_fence"]')&&!ctl.includes('claim["fence"] == 2')&&!ctl.includes('pins["native_task_fence"] == 2'));
 const suffix=x=>x.slice(x.indexOf("\ndef bind_restored(")),stage=x=>x.slice(x.indexOf("        def stage(target, stage_name, command, new_object=None):"),x.indexOf('        need(len(record["targets"])'));
 check("full restoration/main16133 unchanged",suffix(ctl)===suffix(priorCtl)&&pins(suffix(ctl)).bytes===16133&&pins(suffix(ctl)).sha256==="2cc435c49796bc1495c47f42ad30e4f457c713c2925ef876e30aac4c6e504bd3");
 check("native3921 unchanged",stage(ctl)===stage(priorCtl)&&pins(stage(ctl)).bytes===3921&&pins(stage(ctl)).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
 const cd=read("CONTROLLER_DELTA.json"),oldCd=read("prior/unactivated_f2/CONTROLLER_DELTA.json");
 check("cumulative14 controller groups are prior13 plus exact amendment",cd.groups.length===14&&eq(cd.groups.slice(0,-1),oldCd.groups)&&eq(cd.groups.at(-1),groups[0])&&cd.current.sha256===pins(ctl).sha256&&eq(cd.baseline,oldCd.baseline));
 let fullInverse=ctl;for(const g of [...cd.groups].reverse()){check("cumulative controller inverse span "+g.label,fullInverse.split(g.after).length-1===(g.occurrences??1));fullInverse=fullInverse.split(g.after).join(g.before);}
 check("complete cumulative original controller identity",pins(fullInverse).sha256===cd.baseline.sha256&&pins(fullInverse).bytes===cd.baseline.bytes&&pins(fullInverse).git_blob_sha1===cd.baseline.git_blob_sha1);
 const cfg=read("CONFIG_DELTA.json"),oldCfg=read("prior/unactivated_f2/CONFIG_DELTA.json");
 check("cumulative10 configuration groups are prior9 plus fence",cfg.groups.length===10&&cfg.non_file_groups===10&&eq(cfg.groups.slice(0,-1),oldCfg.groups)&&eq(cfg.groups.at(-1),{path:["native_task_fence"],before:2,after:3})&&eq(cfg.baseline,oldCfg.baseline));
 check("all old engine/source/helper/runtime identities unchanged",["WORKFLOW.yml","WORKFLOW_DELTA.json","NATIVE_BOUNDARY.json","accepted_imports.json","runtime_manifest.json","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","ENDPOINTS.json","CURRENT_REPAIR_RESOLUTION.json","EXACT_SOURCE_CLOSURE.json"].every(n=>by[n].git_blob_sha1===oldBy[n].git_blob_sha1));
 check("accepted46 exact manifest retained",p.files["accepted_imports.json"]==="c036da0df64ae5d30d9863e6a1ae40cd6686b3b712ddda87b8045de2ad219c29");
 check("all5151 runtime authority retained",eq(p.runtime,old.runtime)&&p.runtime.actual_runtime_entry_count===5151);
 for(const target of p.targets)for(const role of ["source","audit"]){const n=target[role+"_file"];check("unchanged selected "+role+" "+target.label,p.files[n]===old.files[n]&&p.files[n]===target[role+"_sha256"]);}
 const req=read("CONTROL_REVIEW_REQUIREMENTS.json");
 check("current actual fence3 review requirement",req.actual_fence===3&&req.current_review_pending===true&&req.required_status==="PASS_EIGHT17_QFOUR_QONETWO_RETRY1_46_SOURCE_CONTROL_REVIEW_INACTIVE");
 check("current review counts1774/1773/1772",req.expected_current_files===1774&&req.expected_gate_pins_rows===1773&&req.expected_immutable_approval_rows===1772);
 check("current review exact four code hashes",eq(req.required_review_fields.approved_code_sha256,Object.fromEntries(["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"].map(n=>[n,by[n].sha256]))));
 check("current review same scope limits and workflow",eq(req.required_review_fields.approved_scope,p.new_scope)&&eq(req.required_review_fields.approved_limits,p.limits)&&req.required_review_fields.approved_workflow_sha256===old.files["WORKFLOW.yml"]);
 check("descriptor exactly file and sha256",eq(Object.keys(p.control_review).sort(),["file","sha256"])&&p.control_review.sha256===p.files["INDEPENDENT_CONTROL_REVIEW.json"]&&eq(req.control_review_descriptor_exact_fields,["file","sha256"]));
 check("pins bind complete domain except self",eq(Object.keys(p.files).sort(),Object.keys(by).filter(n=>n!=="gate_pins.json").sort()));
 for(const r of allRows)if(r.path!=="gate_pins.json")check("current pin "+r.path,p.files[r.path]===r.sha256&&r.mode==="100644");
 const mapRows=allRows.filter(r=>!excluded.includes(r.path)).sort((a,b)=>a.path.localeCompare(b.path));
 for(const name of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){const m=read(name);check("exact whole current map "+name,m.file_count===1774&&m.bound_row_count===1770&&eq(m.files,mapRows)&&eq(m.exclusions,excluded)&&m.files.every(r=>eq(Object.keys(r).sort(),["bytes","git_blob_sha1","mode","path","sha256"])));}
 check("unchanged body reuse is explicit",eq(reuse,read("REUSED_BODY_BINDINGS.json").rows)&&reuse.every(r=>f[r.path]===undefined&&oldBy[r.path]&&eq(r,oldBy[r.path])));
 const recipe=read("AUTHOR_DATA_BODY_INPUTS.json"),wanted=["gate_pins.json",...Object.keys(f).filter(n=>n!=="gate_pins.json").sort()];
 check("deterministic current insertion-order contract",eq(recipe.paths,wanted)&&eq(Object.keys(f),wanted)&&recipe.insertion_order_required===true);
 check("current DATA entrypoint is distinct from historical f2",read("AUTHOR_CHECK_INPUTS.json").entrypoint==="verifyQFourQOneTwoFence3Gate({files, reused_rows})");
 check("historical f2 checker prefix retained verbatim",f["AUTHOR_DATA_CHECKER.js"].startsWith(f["prior/unactivated_f2/AUTHOR_DATA_CHECKER.js"])&&read("AUTHOR_CHECK_INPUTS.json").historical_f2_function_is_not_current_entrypoint===true);
 const ready=read("CURRENT_NATIVE_READINESS.json"),oldReady=read("prior/unactivated_f2/CURRENT_NATIVE_READINESS.json"),readyInv={...ready,current_native_task:oldReady.current_native_task};
 check("readiness changes only exact current task",eq(ready.current_native_task,claim)&&eq(readyInv,oldReady)&&ready.enabled===false&&ready.independent_current_control_review===null&&ready.live_claim_check===null);
 check("historical f2 claim remains exact",read("NATIVE_CLAIM_HISTORY.json").prior.file==="prior/unactivated_f2/ACTUAL_NATIVE_CLAIM.json"&&read("NATIVE_CLAIM_HISTORY.json").current.task.fence===3);
 check("old failed original never relabeled",read("AUTHORING_HISTORY.json").original_failure.run===51949006588&&read("AUTHORING_HISTORY.json").original_failure.QOneTwo_stages===0&&delta.native_proof_execution===0&&delta.original_provider_calls===0&&delta.ref_mutations===0);
 const failed=checks.filter(x=>!x.passed);
 return {schema:1,status:failed.length?"FAIL_AUTHOR_FENCE3_DATA_CHECKS":"PASS_AUTHOR_FENCE3_DATA_CHECKS_INACTIVE",check_count:checks.length,passed:checks.length-failed.length,failed,checks,baseline_commit:delta.baseline.commit,current_fence:3,scope:p.new_scope,limits:p.limits,current_files:1774,immutable_approval_rows:1772,changed_files:16,added_files:17,operative_controller_literal_changes:2,workflow_changes:0,source_changes:0,native_stage_changes:0,baseline_f2_author_report:"Preserved whole prior/unactivated_f2/AUTHOR_DATA_CHECKS.json; root independently reproduced all3640 predicates. Current report is a bounded authority-only verification, not a new independent full controls review.",actions:{Python_AST:0,controller:0,helpers:0,Lean:0,official_checker:0,model:0,original_provider:0,refs:0},independent_current_approval:false};
}
