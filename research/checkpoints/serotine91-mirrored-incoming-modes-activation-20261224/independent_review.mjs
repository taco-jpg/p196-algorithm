
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function reviewModesController(input) {
 const checks=[],findings=[],pinsCache=new Map();
 const body=x=>typeof x==="string"?x:x.content;
 const J=x=>JSON.stringify(x),same=(a,b)=>J(a)===J(b);
 const P=s=>{if(pinsCache.has(s))return pinsCache.get(s);const b=utf8(s),p={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};pinsCache.set(s,p);return p;};
 const ck=(name,ok,evidence)=>{checks.push({name,passed:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);};
 const pin=(name,raw,expected)=>{const p=P(raw);ck(name,p.bytes===expected.bytes&&p.sha256===expected.sha256&&p.git_blob===expected.git_blob,{actual:p,expected:{bytes:expected.bytes,sha256:expected.sha256,git_blob:expected.git_blob}});return p;};
 const count=(s,t)=>s.split(t).length-1;
 const exactFields=(o,ks)=>same(Object.keys(o).sort(),ks.slice().sort());
 function treeOf(map) {
  const root={},trees={};
  for(const[path,p]of Object.entries(map)){
   ck("Ordinary safe payload path "+path,!path.startsWith("/")&&!path.includes("\\")&&path.split("/").every(x=>x&&x!=="."&&x!==".."));
   const a=path.split("/");let q=root;
   for(const k of a.slice(0,-1)){if(q[k]?.sha)throw Error("File/tree conflict");q[k]??={children:{}};q=q[k].children;}
   ck("Unique tree leaf "+path,!Object.hasOwn(q,a.at(-1)));q[a.at(-1)]={sha:p.git_blob};
  }
  function build(node,path){
   const entries=Object.entries(node).map(([name,v])=>({name,type:v.children?"tree":"blob",sha:v.children?build(v.children,path?path+"/"+name:name):v.sha}));
   entries.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
   const bytes=[];
   for(const e of entries){for(const v of utf8((e.type==="tree"?"40000":"100644")+" "+e.name+"\0"))bytes.push(v);for(let i=0;i<40;i+=2)bytes.push(parseInt(e.sha.slice(i,i+2),16));}
   const head=utf8("tree "+bytes.length+"\0"),all=new Uint8Array(head.length+bytes.length);all.set(head);all.set(bytes,head.length);
   const sha=sha1(all);trees[path]={sha,entries};return sha;
  }
  return {root:build(root,""),trees};
 }
 function topFunctions(s){
  const starts=[...s.matchAll(/^(def|class) ([A-Za-z_]\w*)[(:]/gm)],out={};
  for(let i=0;i<starts.length;i++){const from=starts[i].index,next=starts[i+1]?.index??s.indexOf("\nif __name__",from);out[starts[i][2]]=s.slice(from,next<0?s.length:next).replace(/\n+$/,"\n");}
  return out;
 }
 function cleanLean(s) {
  let o="",i=0,depth=0;
  while(i<s.length){
   if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;i+=2;}else{o+=s[i]==="\n"?"\n":"";i++;}continue;}
   if(s.slice(i,i+2)==="/-"){depth=1;i+=2;continue;}
   if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;continue;}
   if(s[i]==='"'){o+='""';i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]==='"')break;}continue;}
   o+=s[i++];
  }
  if(depth)throw Error("Unterminated Lean comment");return o;
 }
 function modelPrepared(F,spec,driver,schema,provenanceNames){
  const m={},stage=(path,x)=>{if(Object.hasOwn(m,path))throw Error("Duplicate staged member");const p=typeof x==="string"?P(x):x;m[path]={bytes:p.bytes,sha256:p.sha256};};
  [driver,"successor_gate.py","consumer_runtime_hydrate.py","lean_source.py"].forEach(p=>stage(p,F[p]));
  for(const r of spec.modules){
   const short=r.module.split(".").at(-1);stage("work/"+r.module.replaceAll(".","/")+".lean",F["sources/"+short+".lean.txt"]);stage(r.audit_path,F[r.audit_path]);
   for(const n of provenanceNames){const p="targets/"+short+"/"+n;stage("provenance/"+p,F[p]);}
  }
  const origin=JSON.parse(F["FOUNDATION_ORIGIN.json"]),copied=[];
  for(const suffix of [".lean",".olean",".trace"]){
   const p=origin.material[suffix];stage("work/P196/Foundations/LychrelDigitSums"+suffix,p);copied.push({suffix,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
  }
  for(const n of ["input.json","FOUNDATION_ORIGIN.json"])stage("provenance/"+n,F[n]);
  const receipt={status:"EXACT_ORIGINAL_FOUNDATION_GIT_BLOBS_COPIED_NO_NATIVE",carrier:origin.carrier,files:copied,native_processes:0,dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
  const receiptRaw=JSON.stringify(receipt,null,2)+"\n";stage("provenance/FOUNDATION_COPY_RECEIPT.json",receiptRaw);
  const files=Object.fromEntries(Object.keys(m).sort().map(k=>[k,m[k]]));
  const control={schema,status:spec.status,modules:spec.modules,dependencies:spec.dependencies,toolchain:spec.toolchain,checker_commit:spec.checker_commit,runtime:spec.runtime,source_origins:spec.source_origins,dependency_compilations:0,dependency_replays:0,files};
  return {raw:JSON.stringify(control,null,2)+"\n",control,files,receiptRaw,receipt};
 }
 const expected={
  proposal:{bytes:3771682,sha256:"322184bd78a32aeaf956e7985096048edfbd752bbe12bbce1b60e760169eabe8",git_blob:"e2c24723ced6fcd5836297df4d43b0883a7a7cf1"},
  inputs:{bytes:3516020,sha256:"0c947ee9d0d7d1bc0edafd0219ba4b986e377f57d622f76e5fcacf1bf6fe6984",git_blob:"c06b703b68123a7a2b5a646a6f7dca7780293caa"},
  transfer:{bytes:3972,sha256:"c0977c5af06609677c12dcdbe07417c675c68d61460cf65260ae207e7bb57311",git_blob:"732a28e725a0e51e132497071c6b82f288a73407"},
  baseline:{bytes:2375363,sha256:"64eddd93a5fd0c824b5c38a49cb5b9751bc99923a515215d7f32377ce52ab96b",git_blob:"8290e38cebe6e54a7140b825ba2176ddd35ad057"},
  sourcePacket:{bytes:219090,sha256:"802033d167bd7618a16a8441465a167b5206a54fc46d707940964cbd19f2db2b",git_blob:"05cf7cb287a752ba134a84b113a0b6e4687b1524"},
  sourceReview:{bytes:47317,sha256:"af7cfd697bfaa5de1ef459917cabe0b909a1db639045c6b8fc034290b780128e",git_blob:"e05b62ec00d0594752491f575ea24a1c4228a4a0"},
  baselineReview:{bytes:546313,sha256:"4041f11206f11b9d62d3499a56811bcb6b376591567eccee58e5a34a41708beb",git_blob:"e1463d4245d227f28755b10a9be505a894bc7334"},
  approval:{bytes:35123,sha256:"aba427e51cef4463a6e2c94080806f55b644b644c5f9a73bfd7b804f7d3de31e",git_blob:"5c19853d7c1ff4168ad00108dec18cb134d8eb36"},
  actualControl:{bytes:14507,sha256:"b205cacf2f65a911e70224408046cf5667209347469b78cba48a9a974ef20d32",git_blob:"7eee16bcfb657b847d96b02112a7eeedc41c3fdc"},
  actualReceipt:{bytes:893,sha256:"ebb7eb2d63778dde327894a322eab5d7daea7a1cf4ef1a38ec37f9a37e3c6b14",git_blob:"3ed43053bd1da4b9903b50079c32074d65c5f60b"},
  scope:{new_module_count:1,new_endpoint_count:1,new_native_processes:3,old_module_count:1,old_native_processes:0,project_import_closure_count:2},
  module:"P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineIncomingModes",
  endpoint:"P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineIncomingModes.physical_mirrored_four_nine_incoming_modes",
  directory:"research/checkpoints/serotine91-mirrored-four-nine-incoming-modes-verification-20261224",
  branch:"research/serotine91-mirrored-four-nine-incoming-modes-verify-20261224",
  workflow:".github/workflows/serotine91-mirrored-four-nine-incoming-modes.yml",
  primary:"9cf2a98cac68c4a928e8e89676c23720f4f231b4",
  root:"679049c896db40f807cfaff8f9d3af73767b7afa"
 };

 pin("Full proposal bytes",input.proposal_raw,expected.proposal);
 pin("Full reconstruction inputs",input.inputs_raw,expected.inputs);
 pin("Exact bounded transfer manifest",input.transfer_raw,expected.transfer);
 const p=JSON.parse(input.proposal_raw),I=JSON.parse(input.inputs_raw),transfer=JSON.parse(input.transfer_raw);
 for(const[key,e]of [["baseline",expected.baseline],["source_packet",expected.sourcePacket],["source_review",expected.sourceReview],["baseline_controller_review",expected.baselineReview],["baseline_root_approval",expected.approval],["baseline_original_control",expected.actualControl],["baseline_foundation_receipt",expected.actualReceipt]]){
  pin("Raw input "+key,I[key].raw,e);ck("Input descriptor "+key,same(I[key].pin,e));
 }
 for(const key of ["baseline_root_approval","baseline_original_control","baseline_foundation_receipt"]){
  ck("Independent immutable read "+key,input.direct_reads[key].raw===I[key].raw&&input.direct_reads[key].readback_exact===true);
 }
 ck("Held accepted baseline exact",input.held_baseline_raw===I.baseline.raw);
 ck("Held source packet exact",input.held_source_raw===I.source_packet.raw);
 ck("Held Root source review exact",input.held_source_review_raw===I.source_review.raw);
 ck("Held independent baseline control review exact",input.held_baseline_review_raw===I.baseline_controller_review.raw);
 const F=Object.fromEntries(Object.entries(p.files).map(([k,v])=>[k,body(v)]));
 const B=JSON.parse(I.baseline.raw),BF=Object.fromEntries(Object.entries(B.files).map(([k,v])=>[k,body(v)]));
 const SP=JSON.parse(I.source_packet.raw),SF=Object.fromEntries(Object.entries(SP.files).map(([k,v])=>[k,body(v)]));
 const SR=JSON.parse(I.source_review.raw),BR=JSON.parse(I.baseline_controller_review.raw),RA=JSON.parse(I.baseline_root_approval.raw);
 const spec=JSON.parse(F["input.json"]),bspec=JSON.parse(BF["input.json"]),D=JSON.parse(F["CONTROLLER_DERIVATION.json"]);
 const row=spec.modules[0],short=expected.module.split(".").at(-1),target="targets/"+short+"/";
 ck("Exact proposal schema",p.schema==="p196-mirrored-four-nine-incoming-modes-full1-controller-proposal-v1");
 ck("Inactive proposal status",p.status==="READY_FOR_INDEPENDENT_CONTROLLER_REVIEW_INACTIVE_NO_NATIVE");
 ck("Repository",p.repository==="taco-jpg/p196-algorithm");
 ck("Dedicated directory",p.directory===expected.directory);
 ck("Dedicated branch",p.branch===expected.branch);
 ck("External workflow path",p.workflow_path===expected.workflow);
 ck("Current driver and preparer",p.driver==="mirrored_incoming_modes_gate.py"&&p.preparer==="prepare_incoming_modes.py");
 ck("Exact new1 full1 old1 scope",same(p.scope,expected.scope)&&same(spec.scope,expected.scope));
 ck("No unpublished candidate inferred",p.candidate===null&&p.branch_created===false&&p.workflow_installed===false&&p.activated===false);
 ck("Independent control verdict remains external",p.independent_controller_review===null&&p.independent_controller_review_required===true);
 ck("Root owns activation and intake",p.activation_and_original_custody_owner==="Root"&&p.controller_author==="verification_route");
 ck("Named source authorship retained",p.source_author==="direct196_frontier"&&p.source_independent_reviewer==="Root / Serotine129");
 ck("Exact proposed accepted custody parent",p.proposed_primary_parent===expected.primary&&p.proposed_additional_commit_parents.length===0);
 ck("No author native provider or host execution",p.native_executions===0&&p.old_native_executions===0&&p.provider_proof_archives_acquired===0&&p.provider_log_acquisitions===0&&p.host_executed===false&&p.python_ast_executed===false&&p.generated_controller_executed===false);
 ck("Full126 leaf inventory",Object.keys(F).length===126&&p.payload_file_count===126);
 const filePins={};
 for(const[path,raw]of Object.entries(F)){ck("Raw text leaf "+path,typeof raw==="string");filePins[path]=pin("Complete payload bytes "+path,raw,p.files[path]);}
 const M=JSON.parse(F["payload_manifest.json"]);
 ck("Manifest schema",M.schema==="p196-mirrored-four-nine-incoming-modes-payload-v1");
 ck("Strict exact manifest membership",same(Object.keys(M.files).sort(),Object.keys(F).filter(k=>k!=="payload_manifest.json").sort()));
 for(const[path,v]of Object.entries(M.files))ck("Manifest exact size and hash "+path,exactFields(v,["bytes","sha256"])&&v.bytes===filePins[path].bytes&&v.sha256===filePins[path].sha256);
 pin("Whole manifest pin",F["payload_manifest.json"],p.manifest);
 const trees=treeOf(filePins);
 ck("Full126 tree identity",trees.root===expected.root&&p.computed_payload_tree===expected.root);
 ck("Every nested Git tree",same(trees.trees,p.computed_trees));
 const ret=JSON.parse(F["BASELINE_RETENTION.json"]);
 ck("Baseline98 retained",ret.original_files===98&&ret.entries.length===98&&Object.keys(BF).length===98);
 ck("All original paths retained once",same(ret.entries.map(x=>x.original_path).sort(),Object.keys(BF).sort())&&new Set(ret.entries.map(x=>x.original_path)).size===98);
 for(const e of ret.entries){ck("Exact baseline body "+e.original_path,F[e.preserved_path]===BF[e.original_path],{original:e.original_path,preserved:e.preserved_path});pin("Original retention identity "+e.original_path,BF[e.original_path],e);}
 ck("All prior failure files retained",Object.keys(BF).filter(k=>k.startsWith("history/original-failure/")).every(k=>ret.entries.some(e=>e.original_path===k&&F[e.preserved_path]===BF[k])));

 const mapping={
  "prepare_incoming_modes.py":"prepare_four_small.py",
  "mirrored_incoming_modes_gate.py":"mirrored_four_small_gate.py",
  "workflow.template.yml":"workflow.template.yml",
  "export_console_evidence.py":"export_console_evidence.py",
  "save_job_outcomes.py":"save_job_outcomes.py",
  "reproduce_preparation.js":"reproduce_preparation.js"
 };
 ck("Exactly44 documented control recipes",D.recipes.length===44);
 ck("Only six intended control files change",same([...new Set(D.recipes.map(r=>r.file))].sort(),Object.keys(mapping).sort()));
 const recipeCounts=Object.fromEntries(Object.keys(mapping).map(f=>[f,D.recipes.filter(r=>r.file===f).length]));
 ck("Exact16/15/6/4/1/2 recipe partition",same(recipeCounts,{"prepare_incoming_modes.py":16,"mirrored_incoming_modes_gate.py":15,"workflow.template.yml":6,"export_console_evidence.py":4,"save_job_outcomes.py":1,"reproduce_preparation.js":2}));
 const reversed={},forwarded={};
 for(const[file,old]of Object.entries(mapping)){
  let fwd=BF[old];
  for(const r of D.recipes.filter(r=>r.file===file)){
   ck("Forward exact occurrence "+file+" :: "+r.label,count(fwd,r.before)===r.count,{count:r.count,before:P(r.before),after:P(r.after)});
   fwd=fwd.split(r.before).join(r.after);
  }
  ck("Complete forward reconstruction "+file,fwd===F[file]);forwarded[file]=P(fwd);
  let rev=F[file];
  for(const r of D.recipes.filter(r=>r.file===file).reverse()){
   ck("Reverse exact occurrence "+file+" :: "+r.label,count(rev,r.after)===r.count);
   rev=rev.split(r.after).join(r.before);
  }
  ck("Complete inverse to accepted baseline "+file,rev===BF[old]);reversed[file]=P(rev);
 }
 const protectedFiles=["successor_gate.py","consumer_runtime_hydrate.py","lean_source.py","FOUNDATION_ORIGIN.json"];
 for(const f of protectedFiles)ck("Whole protected body unchanged "+f,F[f]===BF[f]);
 const wholeProtectedKeys={"successor_gate.py":"whole_successor","consumer_runtime_hydrate.py":"whole_runtime_hydrator","lean_source.py":"whole_source_policy"};
 for(const[f,k]of Object.entries(wholeProtectedKeys))pin("Protected declared pin "+f,F[f],p.preserved_native[k]);
 const functions={};
 for(const[f,old]of Object.entries(mapping).filter(([f])=>f.endsWith(".py"))){
  const current=topFunctions(F[f]),prior=topFunctions(BF[old]);
  ck("Same top-level definitions "+f,same(Object.keys(current),Object.keys(prior)));
  functions[f]={};
  for(const[n,raw]of Object.entries(current))if(n!=="main"){
   ck("Unchanged inherited function "+f+"."+n,raw===prior[n]);functions[f][n]=P(raw);
  }
 }
 const helperFunctions=topFunctions(F["successor_gate.py"]),stage=helperFunctions.run_stage;
 pin("Unchanged2118 run_stage",stage,p.preserved_native.run_stage_function);
 const nativeStart=F[p.driver].indexOf('            records.append(h.run_stage("compile",');
 const nativeEnd=F[p.driver].indexOf('            axioms = ',nativeStart),native=F[p.driver].slice(nativeStart,nativeEnd);
 pin("Unchanged686-byte native stage sequence",native,p.preserved_native.driver_compile_replay_audit_span);
 ck("Exactly3 driver stage calls",count(F[p.driver],"h.run_stage(")===3);
 ck("No driver subprocess launch or old recheck",!/\bsubprocess\b|\bos\.system\b|\beval\(/.test(F[p.driver]));
 ck("Unchanged engine function count",Object.keys(helperFunctions).length===22);
 const E=JSON.parse(SF["ENDPOINTS.json"]),source=F["sources/"+short+".lean.txt"],audit=F[row.audit_path];
 ck("Exactly one new source row",spec.modules.length===1&&row.module===expected.module);
 ck("Literal current source from05cf",source===SF[short+".lean.txt"]);
 ck("Literal complete audit from05cf",audit===SF["ImportedAudit.lean.txt"]);
 ck("Exact raw source packet copy",F[target+"SOURCE_PACKET.json"]===I.source_packet.raw);
 ck("Exact raw independent187 review copy",F[target+"support_source_review.json"]===I.source_review.raw);
 ck("Exact raw source metadata copy",F[target+"ENDPOINTS.json"]===SF["ENDPOINTS.json"]);
 ck("Current source authority tuple",same(p.source_authorities.packet,expected.sourcePacket)&&same(p.source_authorities.review,expected.sourceReview));
 ck("Independent source review schema",SR.schema==="p196-independent-incoming-modes-source-review-v1"&&SR.status==="PASS_SOURCE_API_NATIVE_PENDING");
 ck("Independent source author and reviewer",SR.reviewer==="Root / Serotine129"&&SR.source_author==="Direct196 frontier");
 ck("All187 completed source checks",SR.check_count===187&&SR.checks.length===187&&SR.checks.every(x=>x.pass===true));
 ck("All19 source findings",SR.semantic_check_count===19&&SR.semantic_findings.length===19);
 ck("No source correction or native acceptance",SR.corrections.length===0&&SR.native_executions===0&&SR.proof_acceptance===false);
 ck("Exact reviewed module and endpoint",SR.module===expected.module&&same(SR.endpoints,[expected.endpoint])&&same(row.endpoints,SR.endpoints));
 pin("Exact independently reviewed source",source,SR.source);
 pin("Exact independently reviewed audit",audit,SR.audit);
 ck("Reviewed source-packet identity",same(SR.packet,expected.sourcePacket));
 for(const k of ["module","endpoints","audit_header","type_examples","audit_layout"])ck("Current full type metadata "+k,same(row[k],E[k]));
 ck("Full1 type examples and fully-qualified axiom query",row.type_examples.length===1&&same(row.audit_print_names,[expected.endpoint])&&row.audit_layout==="batched");
 const auditFromRow=row.audit_header+row.type_examples.join("\n")+"\n"+row.audit_print_names.map(n=>"#print axioms "+n+"\n").join("");
 const auditFromMeta=E.audit_header+E.type_examples.join("\n")+"\n"+E.endpoints.map(n=>"#print axioms "+n+"\n").join("");
 ck("Both full1 audit renderers exact",audit===auditFromRow&&audit===auditFromMeta);
 ck("Source row exact bytes/hash",row.source_bytes===P(source).bytes&&row.source_sha256===P(source).sha256&&row.audit_bytes===P(audit).bytes&&row.audit_sha256===P(audit).sha256);
 ck("Source origins map exact",same(spec.source_origins[row.module],row.source_origin));
 const origin=row.source_origin;
 ck("No invented source-owner commit",row.original_source_commit===null&&origin.source_owner_commit===null);
 ck("Exact immutable source/review origin",origin.packet_blob===expected.sourcePacket.git_blob&&origin.packet_bytes===expected.sourcePacket.bytes&&origin.packet_sha256===expected.sourcePacket.sha256&&origin.review_blob===expected.sourceReview.git_blob&&origin.review_bytes===expected.sourceReview.bytes&&origin.review_sha256===expected.sourceReview.sha256&&origin.source_blob===P(source).git_blob&&origin.audit_blob===P(audit).git_blob);
 ck("Foundation-only literal imports",same(row.imports,["P196.Foundations.LychrelDigitSums"])&&same(E.imports,row.imports));
 const cleanSource=cleanLean(source),cleanAudit=cleanLean(audit);
 const imports=s=>[...s.matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 ck("Exact source import closure",same(imports(cleanSource),row.imports));
 ck("Audit imports only current module",same(imports(cleanAudit),[expected.module]));
 const forbidden=/(^|[^\w.'])(sorry|admit|native_decide|run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)(?![\w'])|^\s*(?:private\s+|protected\s+)?axiom\s|set_option\s+debug\.|@\[\s*extern/m;
 ck("Current source passes preserved lexical restriction",!forbidden.test(cleanSource));
 ck("Current full audit passes preserved lexical restriction",!forbidden.test(cleanAudit));
 ck("Full1 literal example",cleanAudit.split("\n").filter(x=>x==="example"||/^example[ :]/.test(x)).length===1);
 ck("Complete fixed source heartbeats",cleanSource.includes("set_option maxHeartbeats 4000000")&&cleanAudit.includes("set_option maxHeartbeats 4000000"));

 const foundation="P196.Foundations.LychrelDigitSums",FO=JSON.parse(F["FOUNDATION_ORIGIN.json"]);
 for(const k of ["status","dependencies","toolchain","checker_commit","runtime"])ck("Accepted input section unchanged "+k,same(spec[k],bspec[k]));
 ck("Current input schemas and branch",spec.schema==="p196-r91-mirrored-four-nine-incoming-modes-input-v1"&&spec.expected_branch===expected.branch&&spec.status==="READY_WITH_EXACT_ACCEPTED_FOUNDATION");
 ck("Only Foundation dependency",same(Object.keys(spec.dependencies),[foundation]));
 ck("Foundation identity from same origin",same(spec.dependencies[foundation],FO.accepted_identity)&&F["FOUNDATION_ORIGIN.json"]===BF["FOUNDATION_ORIGIN.json"]);
 ck("Foundation original carrier fixed",FO.carrier==="17b2cf7b36f12dc5536cda75ca7510ac842755c3");
 for(const[suffix,key]of [[".lean","source_sha256"],[".olean","object_sha256"],[".trace","trace_sha256"]]){
  const d=FO.material[suffix];
  ck("Original accepted Foundation "+suffix,d.commit===FO.carrier&&d.path.endsWith("P196/Foundations/LychrelDigitSums"+suffix)&&d.sha256===spec.dependencies[foundation][key]);
 }
 ck("Baseline independent1712 review retained",BR.status==="PASS_INDEPENDENT_CONTROLLER_READY_FOR_ROOT_BINDING_NO_NATIVE"&&BR.checks_passed===1712&&BR.checks.length===1712&&BR.checks.every(x=>x.passed===true)&&BR.findings_count===20&&BR.correction_requests.length===0);
 ck("Baseline report bound to8290",same(BR.packet,expected.baseline));
 ck("Original Root acceptance status",RA.schema==="p196-mirrored-four-r1-original-acceptance-v1"&&RA.status==="ORIGINAL_STRICT_COMPILE_SAME_OBJECT_REPLAY_FULL3_AUDIT_PASS");
 ck("Genuine accepted d38 original",RA.candidate==="55b45a34b8ddf178328fbb9f316181b1a425a328"&&RA.run===51928076186&&RA.job===160550568231&&RA.attempt===1&&RA.accepted_increment===1&&RA.accepted_total===171);
 ck("Root129 exact checks retained",RA.root_check_count===129&&RA.root_checks.length===129&&RA.root_checks.every(x=>x.pass===true)&&RA.decoder_checks===501);
 ck("Original compile replay audit all pass",same(RA.records.map(x=>x.stage),["compile","replay","audit"])&&RA.records.every(x=>x.status==="PASS"&&x.exit_code===0));
 ck("Original same-object replay and audit",RA.records.every(x=>x.object_sha256===RA.object.sha256)&&RA.records.slice(1).every(x=>x.input_object_sha256===RA.object.sha256));
 ck("Root original acquisition accounting retained",RA.original_log_acquisitions===1&&RA.original_archive_acquisitions===0);
 ck("Root acceptance names actual baseline controller review",RA.controller_review===expected.baselineReview.git_blob);
 ck("Root acceptance binds exact original prepared control",RA.module_result.control_sha256===expected.actualControl.sha256);
 ck("Root source and audit match original baseline row",RA.source.sha256===bspec.modules[0].source_sha256&&RA.audit.sha256===bspec.modules[0].audit_sha256);
 ck("Baseline source not scheduled or imported",RA.module!==row.module&&!row.imports.includes(RA.module)&&!Object.hasOwn(spec.dependencies,RA.module));
 const bm=modelPrepared(BF,bspec,B.driver,"p196-r91-mirrored-four-small-r1-control-v1",["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json","original_full_source_review.json"]);
 ck("Independent baseline prepared control model equals actual original raw",bm.raw===I.baseline_original_control.raw&&bm.raw===B.expected_prepared_control.content);
 pin("Independent baseline actual control hash",bm.raw,expected.actualControl);
 ck("Independent baseline Foundation receipt equals actual original raw",bm.receiptRaw===I.baseline_foundation_receipt.raw);
 pin("Actual copied receipt pin",bm.receiptRaw,expected.actualReceipt);
 ck("History stores actual control exactly",F["history/D38_R1_ACTUAL_PREPARED_CONTROL.json"]===I.baseline_original_control.raw);
 ck("History stores actual copy receipt exactly",F["history/D38_R1_FOUNDATION_COPY_RECEIPT.json"]===I.baseline_foundation_receipt.raw);
 ck("History stores acceptance and independent review exactly",F["history/D38_R1_ROOT_ACCEPTANCE.json"]===I.baseline_root_approval.raw&&F["history/D38_R1_CONTROLLER_REVIEW.json"]===I.baseline_controller_review.raw);
 const prepared=modelPrepared(F,spec,p.driver,"p196-r91-mirrored-four-nine-incoming-modes-control-v1",["SOURCE_PACKET.json","ENDPOINTS.json","support_source_review.json"]);
 ck("Exactly15 new prepared members",Object.keys(prepared.files).length===15);
 ck("Independent prepared control exact raw",prepared.raw===p.expected_prepared_control.content);
 pin("Independent prepared control9272",prepared.raw,{bytes:9272,sha256:"d79f9ca1749328814e27919470a875aadc00282feccc365721fd7d4752134a28",git_blob:"2128349fee8bcbe506b4392357bbc98de4b07597"});
 pin("Prepared descriptor exact",prepared.raw,p.expected_prepared_control);
 ck("Same accepted Foundation receipt reused",prepared.receiptRaw===bm.receiptRaw&&prepared.receiptRaw===I.baseline_foundation_receipt.raw);
 ck("Prepared closure contains only new source and original Foundation",same(Object.keys(prepared.files).filter(x=>x.startsWith("work/")).sort(),["work/"+row.module.replaceAll(".","/")+".lean","work/P196/Foundations/LychrelDigitSums.lean","work/P196/Foundations/LychrelDigitSums.olean","work/P196/Foundations/LychrelDigitSums.trace"].sort()));
 ck("No new target object before proof",!Object.keys(prepared.files).some(x=>x===("work/"+row.module.replaceAll(".","/")+".olean")));
 ck("No baseline native target staging",!Object.keys(prepared.files).some(x=>x.includes("MirroredFourSmallFollowing")));
 ck("Only exact current3 source authority files",Object.keys(prepared.files).filter(x=>x.startsWith("provenance/targets/")).length===3);
 const prep=F[p.preparer],driver=F[p.driver],engine=F["successor_gate.py"];
 const guards=[
  ["Exact hosted repository and branch","os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_REF_NAME')==BRANCH and os.environ.get('GITHUB_REPOSITORY')==REPOSITORY"],
  ["Strict payload equality","==set(manifest['files'])|{'payload_manifest.json'},'Payload membership differs'"],
  ["Exact source/review Git tuple","==AUTHORITIES[row['module']],'Exact source/review authority differs'"],
  ["Root187 full review","review['check_count']==187 and len(review['checks'])==187 and all(item['pass'] is True for item in review['checks'])"],
  ["Root19 semantic findings","review['semantic_check_count']==19 and len(review['semantic_findings'])==19"],
  ["No corrections or acceptance relabel","review['corrections']==[] and review['native_executions']==0 and review['proof_acceptance'] is False"],
  ["Source packet metadata binding","metadata==json.loads(file_body(packet['files']['ENDPOINTS.json']))"],
  ["Full1 imported audit","len(row['endpoints'])==len(row['type_examples'])==1 and row['audit_layout']=='batched'"],
  ["Explicit same reviewed source policy","engine.validate_source(source,policy,row['imports']); engine.validate_source(audit,policy,[row['module']])"],
  ["No native during preparation","engine.NATIVE_PROCESSES==0"],
  ["Exact original Git response bytes","pin(raw)=={k:descriptor[k] for k in ('bytes','sha256','git_blob')}"],
  ["Prepared control final hash","pin(raw)['sha256']==args.expected_control"],
  ["Fresh output","not output.exists(),'Fresh output required'"]
 ];
 for(const[name,s]of guards)ck("Active preparer guard "+name,prep.includes(s));
 ck("No direct native launch in preparer",!/\bsubprocess\b|\bos\.system\b|\brun_stage\(/.test(prep));
 ck("Readonly bounded Git fetch and no redirect",prep.includes("class NoRedirect")&&prep.includes("timeout=120")&&prep.includes("32*1024*1024")&&prep.includes("base64.b64decode")&&prep.includes("/git/blobs/"));
 ck("Only three Foundation fetches in fixed loop",count(prep,"raw=fetch(descriptor)")===1&&prep.includes("[('.lean','source_sha256'),('.olean','object_sha256'),('.trace','trace_sha256')]"));

 const driverGuards=[
  ["Strict prepared membership",'actual != set(control["files"]) | {"control.json"}'],
  ["Exact driver self-pin",'control["files"]["mirrored_incoming_modes_gate.py"]["sha256"]'],
  ["Only original Foundation",'set(control["dependencies"]) == {FOUNDATION}'],
  ["No old native",'control["dependency_compilations"] == control["dependency_replays"] == 0'],
  ["Complete endpoint cardinality",'len(endpoints) == len(set(endpoints)) == 1'],
  ["Actual source metadata",'row["source_origin"] == control["source_origins"][name]'],
  ["No invented commit",'row["original_source_commit"] is None'],
  ["Audit literal renderer",'audit.read_text() == expected_audit(row)'],
  ["Exact closure2",'and len(closure) == 2'],
  ["Prepare-only exits before native",'if args.prepare_only:'],
  ["Hosted native branch",'os.environ.get("GITHUB_REF_NAME") == BRANCH'],
  ["Exact runtime validation",'h.validate_runtime(args, control)'],
  ["One thread",'LEAN_NUM_THREADS="1"'],
  ["Single affinity CPU",'os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})'],
  ["Strict compile",'"-DwarningAsError=true", "-j1", "-o"'],
  ["Exact checker replay",'[checker, "-v", current]'],
  ["Strict full audit",'[compiler, "-DwarningAsError=true", "-j1", str(audit)]'],
  ["Object equality across stages",'digest(obj) == object_hash'],
  ["Exact three stages per target",'result["native_processes"] == 3'],
  ["Exact aggregate three stages",'h.NATIVE_PROCESSES == 3'],
  ["No native at import validation",'h.NATIVE_PROCESSES == 0'],
  ["Axiom parser",'h.parse_axioms((module_output / "evidence/audit.log").read_text(), row["endpoints"])'],
  ["Retained failure records",'"completed_records": records'],
  ["Retained original partial outcomes",'"accepted_modules": accepted, "native_processes": h.NATIVE_PROCESSES']
 ];
 for(const[n,s]of driverGuards)ck("Active driver "+n,driver.includes(s));
 ck("Prepare-only return precedes runtime launch",driver.indexOf("if args.prepare_only:")<driver.indexOf("h.validate_runtime(args, control)")&&driver.indexOf('return 0',driver.indexOf("if args.prepare_only:"))<driver.indexOf("h.validate_runtime(args, control)"));
 ck("All original native limits",engine.includes("MEMORY = 8 * 1024**3")&&engine.includes("SECONDS = 1200")&&engine.includes("'wall_seconds': SECONDS")&&engine.includes("RLIMIT_AS")&&engine.includes("RLIMIT_CPU"));
 ck("Standard exact axiom allowlist",engine.includes("ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}")&&engine.includes("Missing, duplicate, or unexpected imported endpoint audit")&&engine.includes("Unexpected imported audit output"));
 ck("Runtime hydration remains data only",F["consumer_runtime_hydrate.py"]===BF["consumer_runtime_hydrate.py"]&&!/\bsubprocess\b|\bos\.system\b/.test(F["consumer_runtime_hydrate.py"]));
 const template=F["workflow.template.yml"];
 const rendered=template.replaceAll("__PAYLOAD_MANIFEST_SHA256__",P(F["payload_manifest.json"]).sha256).replaceAll("__PREPARED_CONTROL_SHA256__",P(prepared.raw).sha256);
 ck("Complete independently rendered workflow",rendered===p.workflow.content);
 pin("Rendered workflow exact5433",rendered,{bytes:5433,sha256:"24549016206fdd66a8c3bce3b361c1c8b643a3e5d046faf2c9e47996f8aeb1b1",git_blob:"3416d7e8154a5134918dff003611493a231ad9d3"});
 ck("External workflow is outside strict payload",p.workflow.path===expected.workflow&&!Object.hasOwn(F,p.workflow.path));
 ck("No unresolved manifest or control token",!rendered.includes("__PAYLOAD_MANIFEST_SHA256__")&&!rendered.includes("__PREPARED_CONTROL_SHA256__"));
 ck("One actual manifest and three actual control guards",count(rendered,"--expected-manifest "+P(F["payload_manifest.json"]).sha256)===1&&count(rendered,"--expected-control "+P(prepared.raw).sha256)===3);
 ck("Exact branch-only push trigger",rendered.includes("branches: ["+expected.branch+"]")&&count(rendered,"  push:")===1&&!rendered.includes("workflow_dispatch:")&&!rendered.includes("schedule:")&&!rendered.includes("pull_request:"));
 ck("Payload and external workflow paths scoped",rendered.includes("'"+expected.directory+"/**'")&&rendered.includes("'"+expected.workflow+"'"));
 ck("Workflow has readonly contents and actions",rendered.includes("permissions:\n  contents: read\n  actions: read")&&!/contents:\s*write|actions:\s*write|id-token:/.test(rendered));
 ck("Explicit bash pipeline semantics",rendered.includes("defaults:\n  run:\n    shell: bash"));
 ck("No cancellation or matrix/retry proof scheduling",rendered.includes("cancel-in-progress: false")&&!/strategy:|matrix:|continue-on-error:/.test(rendered));
 ck("Immutable checkout and artifact upload revisions",rendered.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&rendered.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 ck("Checkout credentials not persisted",rendered.includes("persist-credentials: false")&&rendered.includes("fetch-depth: 1")&&rendered.includes("filter: blob:none"));
 ck("Only accepted runtime artifact download",rendered.includes("/actions/artifacts/17786433755/zip")&&count(rendered,"/actions/artifacts/")===1);
 ck("Single preflight and single new native command",count(rendered,"--prepare-only")===1&&count(rendered,'/packet/mirrored_incoming_modes_gate.py"')===2);
 ck("Explicit always outcome export upload stages",count(rendered,"if: always()")===3);
 ck("No repository write or native retry action in workflow",!/\bgit (push|commit)\b|\bgh (api|workflow|run)\b/.test(rendered));
 ck("All failure logs and original results uploaded",["prepare","preflight","runtime-receipt.json","run","prepare.log","preflight.log","runtime.log","gate.log","job-outcomes.json"].every(x=>rendered.includes("/r91-mirrored-four-nine-incoming-modes-"+x)));
 const exporter=F["export_console_evidence.py"],outcome=F["save_job_outcomes.py"];
 const allow=[...exporter.matchAll(/^\s*\("([^"]+)", (\d+)\),$/gm)].map(m=>({path:m[1],limit:Number(m[2])}));
 ck("Exactly31 current original evidence members",allow.length===31&&new Set(allow.map(x=>x.path)).size===31);
 ck("Every exporter path belongs to this run lane",allow.every(x=>x.path.startsWith("r91-mirrored-four-nine-incoming-modes-")));
 ck("No Foundation binary or credential path exported",allow.every(x=>!x.path.includes("/Foundations/")&&!/token|credential|secret|\.env/i.test(x.path)));
 ck("All6 stage receipt/log names exported",["compile.json","compile.log","replay.json","replay.log","audit.json","audit.log"].every(x=>allow.some(a=>a.path.endsWith("/evidence/"+x))));
 ck("Source object trace and audit export retained",[".lean",".olean",".trace"].every(ext=>allow.some(x=>x.path.endsWith(short+ext)))&&allow.some(x=>x.path.endsWith("/ImportedAudit.lean")));
 ck("Bounded readonly exporter",exporter.includes("CHUNK_BYTES = 32768")&&exporter.includes("MAX_TOTAL_RAW_BYTES = 24 * 1024 * 1024")&&exporter.includes("MAX_CONSOLE_BYTES = 36 * 1024 * 1024")&&exporter.includes("os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK"));
 ck("Exporter preserves omissions honestly",exporter.includes('"OMITTED"')&&exporter.includes('"ABSENT"')&&exporter.includes('"omitted_or_absent_files_are_not_claimed_as_exported": True')&&exporter.includes('"acceptance_claimed": False'));
 ck("Exporter no network native or write implementation",!/\burllib\b|\brequests\b|\bsubprocess\b|\bos\.system\b|\.write_bytes\(|\.write_text\(/.test(exporter));
 ck("Outcome recorder cannot publish acceptance",outcome.includes('"canonical_acceptance_claimed": False')&&outcome.includes('"publisher_executed": False')&&outcome.includes('"native_processes_launched_by_this_recorder": 0'));
 ck("Original outcomes cannot be overwritten",outcome.includes('output.open("x"')&&outcome.includes("Original job outcome must not be overwritten"));
 ck("Strict metadata placement documented",p.strict_payload_note.includes("outside")&&p.strict_payload_note.includes("126")&&p.strict_payload_note.includes("workflow"));

 ck("Current controller source role remains distinct",p.source_authorities.review_checks===187&&p.source_authorities.review_findings===19&&p.source_authorities.review_status===SR.status);
 ck("Current baseline model and source raw authorities exact",same(p.baseline,expected.baseline)&&same(p.baseline_controller_independent_review,expected.baselineReview)&&same(p.baseline_root_acceptance,expected.approval));
 ck("Current actual baseline receipt descriptors exact",same(p.baseline_original_prepared_control,expected.actualControl)&&same(p.baseline_foundation_copy_receipt,expected.actualReceipt));
 ck("All original32 failure files still historical",p.preserved_original_baseline_failure.full_files===32&&p.preserved_original_baseline_failure.accepted_increment===0&&p.preserved_original_baseline_failure.carrier==="362b41db38326f9011aa86871f7c6d77d09f7e6e");
 ck("Original OOM source location not invented",p.preserved_original_baseline_failure.source_location==="NOT_REPORTED"&&p.preserved_original_baseline_failure.relationship.includes("not a failure or native run of the new Modes source"));
 ck("Frozen author harness failure disclosed",p.author_harness_history.error==="Retained baseline98 membership"&&p.author_harness_history.classification.includes("harness")&&p.author_harness_history.correction.includes("entries"));
 pin("Preserved failed author harness raw",p.author_harness_history.raw_program,p.author_harness_history.pin);
 const author=JSON.parse(F["AUTHOR_CHECKS.json"]),repro=JSON.parse(F["REPRODUCTION.json"]);
 ck("Author check count and successes recorded honestly",author.checks_passed===747&&author.checks.length===747&&author.checks.every(x=>x.passed===true)&&author.findings_count===18);
 ck("Final author freeze checks retained",p.final_freeze_checks.check_count===520&&p.final_freeze_checks.checks.length===520&&p.final_freeze_checks.checks.every(x=>x.passed===true));
 for(const[f,d]of [["build_controls.js",p.reproducible_builder],["AUTHOR_CHECKS.js",p.author_program],["reproduce_author_checks.js",p.reproducible_review],["verify_final_freeze.js",p.final_freeze_program]])pin("Included reproducibility source "+f,F[f],d);
 ck("Current reproducer input descriptor bound",same(p.reproducible_inputs,expected.inputs));
 ck("Transfer scope and root match actual complete proposal",same(transfer.scope,expected.scope)&&transfer.payload_files===126&&transfer.computed_payload_tree===trees.root);
 for(const[group,e]of [["proposal",expected.proposal],["reproduction_inputs",expected.inputs]]){
  ck("Transfer whole descriptor "+group,transfer[group].bytes===e.bytes&&transfer[group].sha256===e.sha256&&transfer[group].git_blob===e.git_blob);
  const rows=input.part_readbacks.filter(x=>x.group===group).sort((a,b)=>a.index-b.index);
  ck("Three exact bounded readbacks "+group,rows.length===3&&same(rows.map(x=>x.index),[0,1,2])&&rows.every((x,j)=>x.exact===true&&x.bytes===transfer[group].parts[j].bytes&&x.sha256===transfer[group].parts[j].sha256&&x.git_blob===transfer[group].parts[j].git_blob&&x.bytes<=1400000));
 }
 const finding=(name,evidence)=>findings.push({name,evidence});
 finding("Exact complete proposal","The three UTF-8 parts reproduce the exact3771682-byte proposal; all126 raw payload members,125 manifest entries and every Git subtree are checked. Review metadata is not part of this strict payload.");
 finding("Control history custody","All98 bodies of accepted8290 remain byte-identical in current or explicit historical paths, including the complete prior32-file original failure. Historical failure status is not assigned to Modes.");
 finding("Actual baseline acceptance","The original d38 R1 Root acceptance fixes candidate55b45a34/run51928076186/job160550568231/attempt1, all three PASS stages on the same object,129 Root checks and501 decoder checks. The theorem is a control baseline, not a semantic dependency.");
 finding("Independent baseline authority","The existing independent1712+20 baseline review is retained exactly. This new review reverses every changed control body to that reviewed baseline, then checks the changed authority, scope and preparation behavior.");
 finding("Source-review authority","The exact05cf source and full1 audit bind to Root187+19 reporte05b62ec, including its module, sole endpoint, no corrections and source-only status. No new proof or local-model enumeration is performed by this controller review.");
 finding("Complete mathematical audit","Both metadata and controller renderers reproduce the complete2853-byte full1 audit. The fixed source and full intended type keep all three predecessor modes, every exceptional carry alias and the actual row growth hypothesis.");
 finding("Narrow executable delta","The44 forward/inverse replacements are16 preparer,15 driver,6 workflow,4 exporter,1 outcomes and2 data-model changes. Every resulting file is reproduced exactly and reverses to its accepted predecessor.");
 finding("Foundation-only semantic closure","Only the accepted Foundation source/object/trace is staged. The d38 source and its R1 object remain control history only; the new Modes proof has no imported uncompiled helper module.");
 finding("Original copy context","The fixed Foundation carrier17b2cf7b, original source/object/trace pins and accepted key are unchanged. The actual accepted Foundation copy receipt was read independently and equals the current model's copy receipt byte-for-byte.");
 finding("Prepared model anchored to an original","An independent staging model first reproduces the actual14507-byte accepted baseline control and actual893-byte copy receipt. Applied to the current three provenance files, it produces the exact9272-byte current control with15 members.");
 finding("Immutable authority rather than invented owner","The current source origin names exact packet/review/source/audit blobs and leaves original_source_commit/source_owner_commit null. Driver and preparer agree on that authority.");

 finding("Preparation guards","The hosted repository/branch guard, fresh-output rule, exact manifest membership, source-review pins, complete source/audit bytes and final prepared-control hash remain mandatory before native execution. Generated Python was inspected, not executed here.");
 finding("Native implementation preserved","The whole29007-byte helper,10813-byte runtime hydrator,2359-byte lexical policy,2118-byte run_stage and686-byte compile/replay/audit block remain exact. Unaffected inherited functions are checked separately.");
 finding("Resource and trust boundaries","The8GiB/1200s/thread1 limits, warningAsError,4000000 heartbeats, exact runtime/compiler/checker identities and standard axiom allowlist are unchanged. No claimed performance improvement follows from this review.");
 finding("Same-object three-stage sequence","Only the new source gets strict compilation, checker replay of that same object and the complete imported type/axiom audit. Snapshots and object hashes are rechecked; aggregate native count must be exactly3 with old compilation/replay counts0.");
 finding("Preflight separation","Prepare-only validates sources, imports, files and exact closure before returning without any native stage. It precedes runtime hydration and the separately invoked new-target proof step.");
 finding("Workflow installation","The external rendered5433-byte workflow uses the exact22508-byte manifest hash and9272-byte control hash. The proposal's inactive flags are historical preparation facts; Root must bind the installed candidate workflow separately before activation.");
 finding("Execution ownership","The dedicated push branch, readonly repository/actions permissions, immutable action revisions, explicit bash, noncancelling concurrency and one proof command are preserved. This review does not mutate any ref or activate the candidate.");
 finding("Original evidence preservation","The31-member readonly exporter preserves new source/object/trace, each native receipt/log and workflow outcomes with fixed byte budgets. Absence/omission remains explicit; it cannot publish acceptance or export old Foundation bodies.");
 finding("Prior author harness defect","The recorded final-author harness failure was an envelope/entries interpretation error. The corrected check is disclosed; neither the source nor executable controls were changed to resolve it. The failed author program remains retained.");
 finding("Current mathematical status","The review authorizes an inactive, exactly bound canonical gate proposal only. Root still owns candidate binding, fresh guards, activation and sole original intake. Native success and canonical acceptance are not claimed here.");
 finding("Review scope","Support executed only independent pure-JavaScript data/byte checks. There are zero host commands, generated Python or author program executions, compiler/checker invocations, old native work, provider-original acquisitions, refs or assignment searches.");
 return {
  schema:"p196-independent-mirrored-four-nine-incoming-modes-controller-review-v1",
  status:"PASS_INDEPENDENT_CONTROLLER_READY_FOR_ROOT_BINDING_NO_NATIVE",
  reviewer:"/root/support_witness_lean",controller_author:"verification_route",
  source_author:"direct196_frontier",source_independent_reviewer:"Root / Serotine129",
  packet:expected.proposal,reconstruction_inputs:expected.inputs,transfer:expected.transfer,scope:expected.scope,
  module:expected.module,endpoints:[expected.endpoint],source:P(source),audit:P(audit),full_type_examples:row.type_examples,
  source_packet:expected.sourcePacket,source_independent_review:expected.sourceReview,
  baseline:expected.baseline,baseline_independent_review:expected.baselineReview,baseline_root_acceptance:expected.approval,
  baseline_actual_control:expected.actualControl,baseline_actual_foundation_receipt:expected.actualReceipt,
  source_authorities:p.source_authorities,payload_file_count:126,payload_pins:filePins,payload_tree:trees.root,
  computed_trees:trees.trees,tree_count:Object.keys(trees.trees).length,retained_baseline_files:98,
  directory:expected.directory,branch:expected.branch,workflow_path:expected.workflow,
  rendered_workflow:{...P(rendered),content:rendered},manifest:P(F["payload_manifest.json"]),
  prepared_control:{...P(prepared.raw),content:prepared.raw},staged_file_count:15,staged_files:prepared.files,
  foundation_origin:FO,foundation_copy_receipt:{...P(prepared.receiptRaw),content:prepared.receiptRaw},
  recipes:D.recipes,forwarded_controls:forwarded,reversed_controls:reversed,preserved_functions:functions,
  protected_bodies:Object.fromEntries(protectedFiles.map(k=>[k,P(F[k])])),native_stage_block:P(native),run_stage:P(stage),
  export_allowlist:allow,original_failure:p.preserved_original_baseline_failure,
  independent_immutable_reads:Object.fromEntries(Object.entries(input.direct_reads).map(([k,v])=>[k,{...P(v.raw),readback_exact:v.readback_exact}])),
  part_readbacks:input.part_readbacks,proposed_primary_parent:expected.primary,proposed_additional_commit_parents:[],
  candidate:null,actual_candidate_binding_performed:false,checks_passed:checks.length,checks,findings_count:findings.length,findings,
  correction_requests:[],source_reproof_performed:false,author_program_executed:0,generated_python_executed:0,python_ast_executed:0,
  host_executed:0,native_executions:0,old_native_executions:0,provider_original_acquisitions:0,ref_mutations:0,
  binary_Foundation_reacquired:false,assignment_searches:0,
  artifact_placement:"Keep this review, Root bindings and publication metadata outside the exact126-file payload; install only the exact rendered workflow at its external path.",
  limitations:["Static source/data controller review only; hosted Python prepare/preflight and genuine new-target native stages remain mandatory.","Existing original receipts were read from immutable Git custody; no provider-original reacquisition or old proof execution occurred.","Source mathematics reuses the complete independent Root187+19 review; no duplicate source classification or orbit search."]
 };
}
