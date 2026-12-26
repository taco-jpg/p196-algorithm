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





function verifySevenFourteenthGate(input) {
 const checks=[],files=input.files,rows=input.current_rows;
 const check=(name,v,detail)=>{const r={check:name,passed:!!v};if(!v&&detail!==undefined)r.detail=detail;checks.push(r);};
 const pinCache={};
 const same=(a,b)=>canon(a)===canon(b),json=n=>JSON.parse(files[n]),pin=n=>(pinCache[n]??=pins(files[n]));
 const pick=r=>({path:r.path,mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1});
 const imports=t=>[...t.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
 const scope={accepted_inputs:47,new_modules:5,new_endpoints:5,native_stages:15};
 const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
 const baseCommit="33dc4f42f68c26c26f772d69eff9e4b7a6f00ead",rootAdmission="737e1e0ed6a7d3c3aa5d3bbeed31aba769ee442d",custodyCommit="31ca7aa4a07e5df06f3e674306e46502982086a2";
 const zero="P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveNineZeroTail";
 const zeroEndpoint=zero+".actual196_0001000_ten_eight_eighteen_qfive_nine_zero_tail";
 const stageNames=["compile","official_replay","imported_audit"],axioms=["propext","Classical.choice","Quot.sound"];
 const labels=["Seven","TwelfthZero","Thirteenth","FourteenthExclusion","FourteenthJoint"];
 check("exact DATA input fields",same(Object.keys(input).sort(),["baseline_rows","current_rows","expected_claim","files","object_readback","source_rows"].sort()));
 const p=json("gate_pins.json"),b=json("original46/gate_pins.json"),req=json("CONTROL_REVIEW_REQUIREMENTS.json");
 check("inactive exact scope and toolchain",p.enabled===false&&p.schema==="p196-r64-eight18-seven-fourteenth-native-v1"&&p.toolchain==="leanprover/lean4:v4.19.0"&&same(p.new_scope,scope));
 check("unchanged process limits",same(p.limits,limits)&&same(p.limits,b.limits));
 check("complete runtime authority unchanged",same(p.runtime,b.runtime)&&p.runtime.actual_runtime_entry_count===5151&&p.runtime.inventory_entry_count===5145&&p.runtime.inventory_regular_file_count===4672);
 check("exact current route",p.proposed_branch==="research/f86-eight18-seven-fourteenth-native-20261225"&&p.proposed_workflow===".github/workflows/research-f86-eight18-seven-fourteenth-native-20261225.yml");
 const claim=json("ACTUAL_NATIVE_CLAIM.json").task;
 check("genuine fence2 snapshot",same(claim,input.expected_claim)&&same(claim,{taskId:"p196-r64-eight18-seven-fourteenth-native-47-5-5",agentNumber:64,owner:"bowen",fence:2,expiresAt:1798305963258,status:"active",resultEventId:null,updatedAt:1798305063258}));
 check("snapshot is not live renewal",p.native_task_fence===2&&claim.expiresAt-claim.updatedAt===900000&&p.activation_blockers.includes("root_fresh_live_task_fence_and_unused_route_check"));
 check("pending current control descriptor",same(Object.keys(p.control_review).sort(),["file","sha256"])&&p.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&p.control_review.sha256===pin(p.control_review.file).sha256&&json(p.control_review.file).status==="PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW");
 check("current approval contract",req.required_approval_status==="PASS_EIGHT18_SEVEN_FOURTEENTH47_SOURCE_CONTROL_REVIEW_INACTIVE"&&same(req.scope,scope)&&same(req.limits,limits)&&same(req.operative_review_descriptor_exact_keys,["file","sha256"])&&req.immutable_rule==="gate_pins.files excluding only INDEPENDENT_CONTROL_REVIEW.json");
 check("immutable approval counts",req.current_file_count===rows.length&&req.pin_count===rows.length-1&&req.immutable_approval_count===rows.length-2);
 const rowBy={};for(const r of rows){check("unique current row "+r.path,!rowBy[r.path]);rowBy[r.path]=r;}
 check("complete pin/path census",same(Object.keys(p.files).sort(),rows.map(r=>r.path).filter(n=>n!=="gate_pins.json").sort()));
 for(const r of [...rows].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0)){
  check("current row identity "+r.path,r.mode==="100644"&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1)&&/^[0-9a-f]{64}$/.test(r.sha256)&&(r.path==="gate_pins.json"?pin(r.path).sha256===r.sha256:p.files[r.path]===r.sha256));
 }
 for(const n of Object.keys(files).sort()){
  const r=rowBy[n],a=pin(n);check("whole retained body "+n,!!r&&a.bytes===r.bytes&&a.sha256===r.sha256&&a.git_blob_sha1===r.git_blob_sha1);
 }
 check("no active workflow or private transfer",!rows.some(r=>r.path.startsWith(".github/"))&&!Object.keys(files).some(n=>/TRANSFER_PRIVATE\.JSON/i.test(n)));
 for(const n of ["SOURCE_MANIFEST.json","BODY_BINDINGS.json"]){
  const m=json(n),ex=["gate_pins.json","SOURCE_MANIFEST.json","BODY_BINDINGS.json"];
  check(n+" explicit exclusions",same(m.excluded_files,ex));
  check(n+" complete nonrecursive rows",same(m.files,rows.filter(r=>!ex.includes(r.path)).map(pick).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0)));
 }
 check("17 exact approved code paths",req.approved_code_files.length===17&&new Set(req.approved_code_files).size===17&&same(req.approved_code_sha256,Object.fromEntries(req.approved_code_files.map(n=>[n,p.files[n]]))));

 const baseline=json("BASELINE46_PRESERVATION.json");
 check("2066 exact baseline rows",baseline.baseline_commit===baseCommit&&baseline.baseline_packet_tree==="3e686f8413b9955b0a7f67470e96a72e4af831c5"&&baseline.files.length===2066&&input.baseline_rows.length===2066&&same(input.baseline_rows,baseline.files.map(pick)));
 check("original actual Git subtree",treeFromFiles(input.baseline_rows).sha===baseline.baseline_packet_tree);
 for(const r of baseline.files){
  const c=rowBy[r.current_path];check("original46 unchanged "+r.original_path,r.current_path==="original46/"+r.original_path&&r.path===r.original_path&&!!c&&same(pick(c),{...pick(r),path:r.current_path})&&(r.original_path==="gate_pins.json"?r.sha256===pin("original46/gate_pins.json").sha256:b.files[r.original_path]===r.sha256));
 }
 const br=json("original46/INDEPENDENT_CONTROL_REVIEW.json");
 check("genuine baseline control approval",pin("original46/INDEPENDENT_CONTROL_REVIEW.json").sha256==="29ef6dc5b28afd67aaaca0a82f7bd763a04f6662d4768fe34e742be4f30026dc"&&br.schema===1&&br.status==="PASS_EIGHT18_ZEROTAIL46_SOURCE_CONTROL_REVIEW_INACTIVE"&&br.candidate.commit==="531206148a075e436bf081faf5ef797c441fb0fd"&&same(br.approved_scope,b.new_scope)&&same(br.approved_limits,limits)&&same(br.approved_immutable_input_sha256,Object.fromEntries(Object.entries(b.files).filter(([n])=>n!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 check("actual baseline activation",b.enabled===true&&pin("original46/gate_pins.json").sha256==="226d24f98859e0b05c6a0903a9c61f15544d8f12f6d4b5027257025bfbecd1a6"&&pin("original46/run_gate.py").sha256==="21a292e6707d769c1210ef61235d1065a05ebd23dc78d05ac8b64e12ebba757a");
 check("13 archived executable authorities unchanged",Object.keys(br.approved_code_sha256).length===13&&same(req.approved_code_files.slice(4).sort(),Object.keys(br.approved_code_sha256).map(n=>"original46/"+n).sort())&&Object.entries(br.approved_code_sha256).every(([n,h])=>p.files["original46/"+n]===h));
 for(const n of ["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json"])check("unchanged helper/runtime "+n,files[n]===files["original46/"+n]&&pin(n).sha256===b.files[n]);
 check("full runtime manifest identity",pin("runtime_manifest.json").sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9");
 for(const [name,file,count] of [["CONTROLLER_DELTA.json","run_gate.py",17],["WORKFLOW_DELTA.json","WORKFLOW.yml",13]]){
  const d=json(name);check(name+" group count",d.groups.length===count);
  let forward=files["original46/"+file];
  for(let i=0;i<d.groups.length;i++){const g=d.groups[i];check(name+" forward multiplicity "+i,g.before.length>0&&forward.split(g.before).length-1===g.occurrences);forward=forward.split(g.before).join(g.after);}
  check(name+" whole forward",forward===files[file]&&same(pins(forward),{bytes:d.current.bytes,sha256:d.current.sha256,git_blob_sha1:d.current.git_blob_sha1}));
  let inverse=files[file];
  for(let i=d.groups.length-1;i>=0;i--){const g=d.groups[i];check(name+" inverse multiplicity "+i,g.after.length>0&&inverse.split(g.after).length-1===g.occurrences);inverse=inverse.split(g.after).join(g.before);}
  check(name+" whole inverse",inverse===files["original46/"+file]&&same(pins(inverse),{bytes:d.baseline.bytes,sha256:d.baseline.sha256,git_blob_sha1:d.baseline.git_blob_sha1}));
 }
 const cd=json("CONFIG_DELTA.json"),config0={...b},config1={...p};delete config0.files;delete config1.files;
 check("19 config groups",cd.groups.length===19);
 let forward=JSON.parse(JSON.stringify(config0));
 for(const g of cd.groups){check("config before "+g.key,Object.hasOwn(forward,g.key)===g.before_present&&(!g.before_present||same(forward[g.key],g.before)));if(g.after_present)forward[g.key]=g.after;else delete forward[g.key];}
 check("whole config forward",same(forward,config1));
 let inverse=JSON.parse(JSON.stringify(config1));
 for(const g of [...cd.groups].reverse()){check("config after "+g.key,Object.hasOwn(inverse,g.key)===g.after_present&&(!g.after_present||same(inverse[g.key],g.after)));if(g.before_present)inverse[g.key]=g.before;else delete inverse[g.key];}
 check("whole config inverse",same(inverse,config0));
 const fd=json("FENCE_RECOVERY_DELTA.json"),fg=fd.controller.groups[0],f1=files["history/provisional_f1/run_gate.py"];
 check("f1 preserved and exact f2 single-token inverse",fd.controller.groups.length===1&&same(fd.after_claim,claim)&&same(fd.before_claim,json("history/provisional_f1/ACTUAL_NATIVE_CLAIM.json").task)&&f1.split(fg.before).length===2&&f1.replace(fg.before,fg.after)===files["run_gate.py"]&&files["run_gate.py"].replace(fg.after,fg.before)===f1);
 const bind=json("NATIVE_BODY_BINDING.json"),native=t=>t.slice(t.indexOf(bind.begin_marker),t.indexOf(bind.end_marker));
 check("exact unchanged 3921-byte native stage unit",native(files["run_gate.py"])===native(files["original46/run_gate.py"])&&same(pins(native(files["run_gate.py"])),{bytes:3921,sha256:"cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4",git_blob_sha1:"d360d103c9ef569e6400ca7ed617f8c46566187d"}));

 const acceptance=json("accepted_zero_tail/ROOT_NATIVE_ACCEPTANCE.json"),run=json("accepted_zero_tail/run.json"),component=json("ZEROTAIL_ACCEPTED_COMPONENT.json");
 check("genuine current ZeroTail admission",pin("accepted_zero_tail/ROOT_NATIVE_ACCEPTANCE.json").sha256==="cd14973922b0f89bf481a73502e0e8cc7daab8ebfc10dca4582d43777eac6f61"&&acceptance.schema===1&&acceptance.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT"&&same(acceptance.accepted_modules,[zero])&&same(acceptance.accepted_endpoints,[zeroEndpoint])&&acceptance.accepted_inputs_before===46&&acceptance.branch_closure_count_after===47&&acceptance.global_union_count_claimed===false);
 check("original ZeroTail run and selected-only custody",acceptance.original_run.head===baseCommit&&acceptance.original_run.run===51975975701&&acceptance.original_run.job===160701300326&&acceptance.original_run.attempt===1&&acceptance.original_run.status==="success"&&acceptance.original_run.log_attempts===1&&acceptance.original_run.artifact_attempts===0&&acceptance.original_selected_custody.commit===custodyCommit&&acceptance.original_selected_custody.full_archive_custody===false&&acceptance.original_selected_custody.selected_members===9);
 check("complete original run body",pin("accepted_zero_tail/run.json").sha256==="5094412e0e0ff9f54d9f83b01dca7bea2bc57db7d12dee4c179ce8c359bb99ca"&&run.status==="passed"&&run.source_commit===baseCommit&&run.pins_sha256===pin("original46/gate_pins.json").sha256&&same(run.scope,b.new_scope)&&run.native_processes_started===3&&run.native_launch_attempts===3&&run.targets.length===1&&run.stages.length===3);
 check("original unknown runtime fields remain null",run.original_compiler_binary_sha256===null&&run.original_full_std_inventory===null&&run.original_unknown_runtime_fields_preserved===true&&acceptance.original_compiler_binary_sha256===null&&acceptance.original_full_std_inventory===null);
 check("original no accepted-proof reruns",["old_source_compilations","old_replays","canonical_key_updates","version_probes"].every(k=>run[k]===0)&&run.canonical_activation===false&&same(run.runtime,p.runtime)&&same(acceptance.runtime,p.runtime));
 const admitted=acceptance.targets[0],target=run.targets[0],saved=json("accepted_zero_tail/ORIGINAL_PROJECTION_BINDINGS.json");
 check("original admitted target and same object",admitted.module===zero&&target.module===zero&&target.status==="passed"&&target.source_sha256===admitted.source_sha256&&target.audit_sha256===admitted.audit_sha256&&target.object_sha256===admitted.object.sha256&&target.trace_sha256===null&&target.canonical_replay_key===null&&same(target.endpoint_axioms,{[zeroEndpoint]:axioms})&&same(target.endpoint_axioms,admitted.endpoint_axioms));
 for(let i=0;i<run.stages.length;i++){
  const s=run.stages[i],pc=s.postcheck,w=acceptance.exact_native_commands[i],log=files["accepted_zero_tail/"+s.stage+".log"];
  check("original exact stage command "+i,s.module===zero&&s.stage===stageNames[i]&&s.status==="passed"&&s.returncode===0&&s.seconds>0&&same(Object.fromEntries(Object.keys(w).map(k=>[k,s[k]])),w));
  check("original stage log "+i,pins(log).sha256===s.log_sha256&&(s.stage==="official_replay"?log==="":new RegExp("^'"+zeroEndpoint.replace(/[.*+?^$()|[\]\\]/g,"\\$&")+"' depends on axioms:\\s*\\[propext,\\s*Classical.choice,\\s*Quot.sound\\]\\s*$").test(log)));
  check("original full accepted46 and runtime postcheck "+i,pc.status==="passed"&&pc.accepted_import_count===46&&pc.actual_link_count===46&&same(pc.failures,[])&&same(pc.mode_failures,[])&&same(pc.restored_objects,{status:"passed",count:46})&&same(pc.new_object_hashes,{[zero.replace(/\./g,"/")+".olean"]:target.object_sha256})&&pc.runtime.status==="passed"&&pc.runtime.actual_entries===5151&&pc.runtime.declared_records===5145&&pc.runtime.manifest_sha256===p.runtime.inventory.sha256&&pc.runtime.expected_records_sha256===pc.runtime.actual_records_sha256&&pc.runtime.expected_records_sha256==="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"&&["missing","extra","changed"].every(k=>same(pc.runtime[k],[])));
 }
 check("original final postcheck retained",same(run.latest_postcheck,run.stages[2].postcheck));
 const savedPrefix="r64-eight18-zero-tail-native/",rel=zero.replace(/\./g,"/");
 const products={source:["accepted_zero_tail/Source.lean.txt",savedPrefix+"lean/"+rel+".lean"],audit:["accepted_zero_tail/FullTypeAudit.lean.txt",savedPrefix+"lean/Audits/"+zero.split(".").at(-1)+".lean"],object:["accepted_zero_tail/"+zero.split(".").at(-1)+".olean",savedPrefix+"objects/"+rel+".olean"]};
 for(const [role,[path,originalPath]] of Object.entries(products)){
  const spec=saved[originalPath],r=rowBy[path];
  check("original product identity "+role,!!r&&r.bytes===spec.bytes&&r.sha256===spec.sha256&&r.git_blob_sha1===spec.git_blob_sha1&&r.mode==="100644"&&spec.original_zip_mode===420&&spec.mode==="100644");
  if(role==="object")check("completed original object saved-Git readback",input.object_readback.passed===true&&input.object_readback.method==="complete_saved_Git_file_base64_decode"&&input.object_readback.provider_original_requests===0&&input.object_readback.bytes===spec.bytes&&input.object_readback.sha256===spec.sha256&&input.object_readback.git_blob_sha1===spec.git_blob_sha1&&input.object_readback.crc32===spec.crc32);
  if(role!=="audit")check("saved provider adapter preserves original identity "+role,same(component.row[role],{kind:"repository_file",repository:"taco-jpg/p196-algorithm",commit:custodyCommit,path:acceptance.original_selected_custody.root+"/selected_originals/"+originalPath,bytes:spec.bytes,sha256:spec.sha256,git_blob:spec.git_blob_sha1,original_mode:420}));
 }
 check("exact accepted component receipt",same(component.root_acceptance,acceptance)&&component.root_acceptance_commit===rootAdmission&&component.status==="GENUINE_ACCEPTED_ZEROTAIL_ORIGINAL_REUSE_ONLY"&&same(component.row.original_acceptance.stages,run.stages)&&same(component.row.original_acceptance.qualifications,acceptance.qualifications));
 const source=files[products.source[0]],audit=files[products.audit[0]],marker="theorem "+zeroEndpoint.split(".").at(-1);
 check("admitted ZeroTail original full types",source.split(marker).length===2&&source.split(marker)[1].split(" := by")[0]===admitted.full_public_type&&audit.split("\nexample").length===2&&audit.split("\nexample")[1].split(" :=")[0]===admitted.full_audit_type&&same(imports(source),component.row.imports)&&same(imports(audit),[zero])&&source===files["source_chain/reference/zero_tail/Source.lean.txt"]);

 const oldManifest=json("original46/accepted_imports.json"),manifest=json("accepted_imports.json");
 check("47 accepted records with original46 exact",manifest.imports.length===47&&same(manifest.imports,oldManifest.imports.concat([component.row]))&&same(manifest.providers,oldManifest.providers));
 const allowedManifestChanges=["purpose","accepted_roots","imports","authority","zero_tail_extension_authority"];
 check("all other manifest fields exact",same(Object.fromEntries(Object.entries(manifest).filter(([k])=>!allowedManifestChanges.includes(k))),Object.fromEntries(Object.entries(oldManifest).filter(([k])=>!allowedManifestChanges.includes(k))))&&manifest.schema==="p196-r71-global-accepted-provider-manifest-v1"&&manifest.enabled===true&&same(manifest.accepted_roots,[zero])&&["pending_roots","pending_producers","context_conflicts"].every(k=>same(manifest[k],[])));
 check("explicit original authority extension",same(manifest.authority,{...oldManifest.authority,historical46_authority_unchanged:true,current_extension:"zero_tail_extension_authority"})&&same(manifest.zero_tail_extension_authority,component.authority));
 const accepted=Object.fromEntries(manifest.imports.map(r=>[r.module,r.imports])),targetGraph=Object.fromEntries(p.targets.map(t=>[t.module,t.source_imports])),graph={...accepted,...targetGraph},closure=json("EXACT_SOURCE_CLOSURE.json");
 check("closed exact52-node88-project5-Std graph",Object.keys(accepted).length===47&&Object.keys(graph).length===52&&same(closure.graph,graph)&&same(closure.accepted_graph,accepted)&&same(closure.target_graph,targetGraph)&&closure.total_nodes===52&&closure.project_edges===88&&closure.standard_edges===5&&Object.values(graph).flat().filter(d=>d.startsWith("P196.")).length===88&&Object.values(graph).flat().filter(d=>d==="Std").length===5);
 check("exact operative closure handoff",same(p.closure,{file:"accepted_imports.json",sha256:pin("accepted_imports.json").sha256,expected_import_count:47})&&closure.pending_inputs===0&&closure.new_modules===5&&closure.native_stages===15&&closure.current_new_modules_accepted===false);
 const visiting=new Set(),visited=new Set();let graphOK=true;
 function visit(n){if(n==="Std")return;if(!Object.hasOwn(graph,n)||visiting.has(n)){graphOK=false;return;}if(visited.has(n))return;visiting.add(n);for(const c of graph[n])visit(c);visiting.delete(n);visited.add(n);}
 const available=new Set(Object.keys(accepted));
 for(const t of p.targets){check("new target order "+t.module,t.source_imports.every(d=>d==="Std"||available.has(d)));visit(t.module);available.add(t.module);}
 check("all project inputs reached with no cycles",graphOK&&visited.size===52&&Object.keys(graph).every(n=>visited.has(n)));
 const handoff=json("ACCEPTED47_HANDOFF.json"),resolution=json("DEPENDENCY_ADMISSION_RESOLUTION.json");
 check("current admission separated from historical pending labels",handoff.status==="GENUINE_ACCEPTED47_INPUT_BINDING"&&handoff.original46_records_and_providers_unchanged===true&&handoff.new_consumers_accepted===false&&handoff.root_zero_tail_acceptance_commit===rootAdmission&&handoff.original46_manifest_sha256===pin("original46/accepted_imports.json").sha256&&handoff.accepted47_manifest_sha256===pin("accepted_imports.json").sha256&&resolution.status==="EXPLICIT_ZEROTAIL_ORIGINAL_ADMISSION_FIVE_TARGETS_STILL_UNCOMPILED"&&resolution.historical_source_freeze_labels_unchanged===true&&resolution.native_acceptance_of_new_targets===null&&same(resolution.current_accepted_row,component.row));
 const endpoints=json("ENDPOINTS.json").endpoints;
 check("exact five endpoint count/order",p.targets.length===5&&endpoints.length===5&&new Set(endpoints.map(e=>e.endpoint)).size===5&&same(endpoints.map(e=>e.module),p.targets.map(t=>t.module)));
 for(let i=0;i<5;i++){
  const t=p.targets[i],ep=endpoints[i],auth=p.source_authorities[t.module],sr=json(auth.file),pub=json(auth.public_file),s=files[t.source_file],a=files[t.audit_file],mark="theorem "+t.endpoints[0].split(".").at(-1);
  check("genuine selected source review "+labels[i],auth.file==="source_authorities/"+labels[i]+"/INDEPENDENT_SOURCE_REVIEW.json"&&pin(auth.file).sha256===auth.sha256&&pin(auth.file).bytes===auth.bytes&&sr.schema===1&&sr.status==="PASS_UNCOMPILED"&&sr.candidate.commit===auth.candidate_commit&&sr.static_verification.check_count===auth.check_count&&sr.native_acceptance===null);
  check("actual heterogeneous source scope "+labels[i],same(sr.exact_source_scope,auth.exact_source_scope)&&same(sr.exact_source_scope,i===2?{modules:1,endpoints:1}:{new_modules:1,endpoints:1}));
  check("selected source/audit bytes/imports "+labels[i],pin(t.source_file).bytes===t.source_bytes&&pin(t.source_file).sha256===t.source_sha256&&pin(t.audit_file).bytes===t.audit_bytes&&pin(t.audit_file).sha256===t.audit_sha256&&same(imports(s),t.source_imports)&&same(imports(a),[t.module])&&same(t.audit_imports,[t.module]));
  check("complete declared source endpoint "+labels[i],s.split(mark).length===2&&a.split("\nexample").length===2&&t.endpoints.length===1&&t.endpoints[0]===ep.endpoint&&sr.endpoint===ep.endpoint&&sr.module===t.module&&pub.endpoint===ep.endpoint&&pub.module===t.module);
  const type=s.split(mark)[1].split(" := by")[0],literal=a.split("\nexample")[1].split(" :=")[0],tel=type.split(" :\n")[0];
  check("full original17/14/five types "+labels[i],type.startsWith("\n")&&!type.startsWith("\n\n")&&literal.startsWith("\n")&&!literal.startsWith("\n\n")&&type===sr.complete_source_type&&type===pub.complete_source_type&&type===ep.literal_type&&literal===sr.complete_literal_audit_type&&literal===pub.complete_literal_audit_type&&literal===ep.audit_literal_type&&tel===sr.public_telescope&&tel===pub.public_telescope&&tel===ep.public_telescope&&literal.split(" :\n")[0]===tel&&[sr,pub,ep].every(v=>v.original_binders===17&&v.original_premises===14&&v.conclusion_implications===5));
  check("exact full type and public body hashes "+labels[i],pins(type).sha256===ep.literal_type_sha256&&pins(literal).sha256===ep.audit_literal_type_sha256&&pin(auth.public_file).sha256===auth.public_sha256);
  check("review source/audit pins "+labels[i],[sr,pub].every(v=>v.source.sha256===t.source_sha256&&v.source.bytes===t.source_bytes&&v.audit.sha256===t.audit_sha256&&v.audit.bytes===t.audit_bytes));
  check("one literal audit axiom report "+labels[i],same([...a.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1]),[ep.endpoint])&&same(t.audit_print_names,{[ep.endpoint]:ep.endpoint}));
  check("no added forbidden proof construct "+labels[i],!/(^|\n)\s*(sorry|admit|axiom|unsafe)\b/.test(s)&&!/\bnative_decide\b/.test(s));
 }
 const graft=json("SOURCE_CHAIN_GRAFT.json"),body=json("CURRENT_SOURCE_BODY_BINDINGS.json");
 check("131 exact source/history graft rows",graft.files===131&&graft.all_original_source_freeze_statuses_unchanged===true&&body.rows.length===131&&same(input.source_rows,body.rows)&&treeFromFiles(body.rows).sha===graft.packet_tree&&graft.packet_tree==="9d6b51a77b776c5bb2f1d29f9cc00d2e5fac5b7b");
 for(const r of body.rows)check("unchanged historical source-chain "+r.path,same(pick(rowBy["source_chain/"+r.path]),{...pick(r),path:"source_chain/"+r.path})&&same(pin("source_chain/"+r.path),{bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1}));
 check("genuine five source authority table",same(json("SOURCE_REVIEW_BINDING.json").source_authorities,p.source_authorities)&&same(json("SOURCE_REVIEW_BINDING.json").ordered_targets,p.targets.map(t=>t.module))&&json("SOURCE_REVIEW_BINDING.json").current_new_target_native_acceptance===null);

 const ctrl=files["run_gate.py"],w=files["WORKFLOW.yml"],policy=json("OUTPUT_AND_PRESERVATION_POLICY.json");
 const has=(s,parts)=>parts.every(x=>s.includes(x));
 check("strict current fence and complete immutable-file guard",has(ctrl,['claim["fence"] == pins.get("native_task_fence") == 2','actual_files == set(files) | {"gate_pins.json"}','review.get("approved_immutable_input_sha256") == immutable','return baseline.validate_original_authority(prior, prior_pins, helper, restore)']));
 check("whole-root mode runtime failures propagate before save",has(ctrl,['if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"','if result["mode_failures"]:\n            result["status"] = "failed"','if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"','need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")']));
 check("unchanged same-object and stop-first-failure boundaries",has(ctrl,['if row["returncode"] != 0:\n                raise RuntimeError("Actual stage failure: " + label)','need(digest(obj) == same_hash, "Same-object replay identity changed")','need(digest(obj) == same_hash, "Same-object imported audit identity changed")','len(record["stages"]) == 15','len(objects) == 5','"canonical_activation": False','LEAN_NUM_THREADS="1"']));
 check("strict prior compiled acceptance boundary",has(ctrl,['acceptance["status"] == "ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT"','custody["full_archive_custody"] is False','source_review["native_acceptance"] is None','source_review["exact_source_scope"] == authority["exact_source_scope"]']));
 check("quoted colon step and exact workflow scope",w.includes('- name: "Verify Seven through FourteenthJoint: five new modules and five complete endpoints"')&&w.includes("timeout-minutes: 360")&&w.includes("branches: [research/f86-eight18-seven-fourteenth-native-20261225]")&&!/^      - name: [^"'\n].*: /m.test(w));
 check("mandatory bootstrap check before cache/runtime/proof",w.indexOf(' --check\n')>0&&w.indexOf(' --check\n')<w.indexOf('mkdir "$RUNNER_TEMP/r64-eight18-seven-fourteenth-native-cache"')&&w.indexOf(' --check\n')<w.indexOf("- name: Restore the exact previously exported runtime")&&w.indexOf("- name: Restore the exact previously exported runtime")<w.indexOf('- name: "Verify Seven through FourteenthJoint:'));
 check("workflow actual schema guard",w.includes("pins.get('schema')!='p196-r64-eight18-seven-fourteenth-native-v1'")&&w.includes("permissions:\n  contents: read\n  actions: read")&&w.includes("persist-credentials: false"));
 check("preservation always after any outcome",w.includes("- name: Preserve every actual input and diagnostic\n        if: always()")&&w.includes("- uses: actions/upload-artifact@v4\n        if: always()")&&w.indexOf("with zipfile.ZipFile(out,'w'")<w.indexOf("text_targets={"));
 check("bounded projection remains after sealed archive",w.includes("meta['bytes']<=16*1024*1024")&&w.includes("if total>16*1024*1024")&&w.includes("'kind':'projection_error'")&&w.includes("'native_acceptance_claimed':False")&&w.includes("'projected_partial_objects_are_not_accepted':True")&&policy.per_file_projection_limit===16777216&&policy.aggregate_projection_limit===16777216);
 const nativePrefix="r64-eight18-seven-fourteenth-native/";
 const expectedProjection={"r64-eight18-seven-fourteenth-bootstrap.log":null,[nativePrefix+"evidence/run.json"]:null,"r64-eight18-seven-fourteenth-native-export-manifest.json":null};
 const objects=[];
 for(const t of p.targets){
  const label=t.module.split(".").at(-1),rel=t.module.replace(/\./g,"/");
  expectedProjection[nativePrefix+"lean/"+rel+".lean"]={bytes:t.source_bytes,sha256:t.source_sha256};
  expectedProjection[nativePrefix+"lean/Audits/"+label+".lean"]={bytes:t.audit_bytes,sha256:t.audit_sha256};
  expectedProjection[nativePrefix+"objects/"+rel+".olean"]=null;objects.push(nativePrefix+"objects/"+rel+".olean");
  for(const stage of stageNames)expectedProjection[nativePrefix+"evidence/"+label+"."+stage+".log"]=null;
 }
 const projectionBlock=w.slice(w.indexOf("          text_targets={")+"          text_targets=".length,w.indexOf("\n          try:\n              texts={}"));
 const parsedProjection=JSON.parse(projectionBlock.replace(/\bNone\b/g,"null").replace(/,\s*}/g,"}"));
 check("33 exact original projected paths and source/audit identities",Object.keys(parsedProjection).length===33&&same(parsedProjection,expectedProjection)&&policy.expected_projected_members===33);
 const objectBlock=w.match(/^          allowed_objects=(\{.*\})$/m);
 check("only five selected new objects exported",!!objectBlock&&same([...objectBlock[1].matchAll(/"([^"]+)"/g)].map(m=>m[1]).sort(),objects.sort())&&same(policy.allowed_new_objects.slice().sort(),objects.sort()));
 const zmatch=w.match(/ZEROTAIL_EXPECTED = json\.loads\(r'''([^\n]+)'''\)/);
 check("exact admitted ZeroTail preseed descriptors",!!zmatch&&same(JSON.parse(zmatch[1]),{source:component.row.source,object:component.row.object}));
 check("exclusive ZeroTail cache write and full readback",has(w,['previous_specs = (SOURCE_EXPECTED, OBJECT_EXPECTED, *TENTH_EXPECTED.values(), *QFIVE_EXPECTED.values())','"accepted_zero_tail/Source.lean.txt"','"accepted_zero_tail/OuterElevenTenEightEighteenQFiveNineZeroTail.olean"','"cd14973922b0f89bf481a73502e0e8cc7daab8ebfc10dca4582d43777eac6f61"','before_names | {r["sha256"] for r in ZEROTAIL_EXPECTED.values()}','"prior_cache_unchanged": True','os.O_EXCL','0o444','object_identity(actual, expected)']));
 const omitted=policy.old_objects_omitted_only_from_future_export,omissionNames=omitted.map(r=>r.packet_path).sort();
 const actualOmissions=rows.filter(r=>r.path.endsWith(".olean")).map(r=>r.path).sort();
 check("exact four historical object omissions",omitted.length===4&&same(omissionNames,actualOmissions));
 for(const r of omitted)check("authenticated omitted object "+r.packet_path,!!rowBy[r.packet_path]&&rowBy[r.packet_path].bytes===r.bytes&&rowBy[r.packet_path].sha256===r.sha256&&rowBy[r.packet_path].git_blob_sha1===r.git_blob_sha1);
 const exported=new Set(rows.filter(r=>!r.path.endsWith(".olean")).map(r=>r.path));
 const naiveMissing=Object.keys(p.files).filter(n=>!exported.has(n)).sort();
 check("translated naive pin loop exposes four omissions",same(naiveMissing,omissionNames));
 let present=0,omittedCount=0,loopOK=true;
 for(const [name,sha] of Object.entries(p.files)){
  if(!rowBy[name]||rowBy[name].sha256!==sha){loopOK=false;continue;}
  if(exported.has(name)){present++;continue;}
  const spec=omitted.find(r=>r.packet_path===name);if(!spec||spec.sha256!==sha)loopOK=false;else omittedCount++;
 }
 check("translated corrected pin loop covers every actual pin",loopOK&&omittedCount===4&&present===Object.keys(p.files).length-4&&present+omittedCount===Object.keys(p.files).length);
 check("exported set retains current gate pins",exported.has("gate_pins.json")&&exported.size===rows.length-4);
 const model=json("PIN_EXPORT_DATA_MODEL.json");
 check("recorded actual DATA omission results",same(model.omitted_paths,omissionNames)&&same(model.naive_missing_lookups,naiveMissing)&&model.all_pin_rows_checked===Object.keys(p.files).length&&model.present_pin_rows===present&&model.omitted_pin_rows===4&&model.corrected_loop_passed===true&&model.archive_execution===0);
 const failed=checks.filter(r=>!r.passed);
 return {schema:1,status:failed.length?"AUTHOR_DATA_CHECKS_FAILED":"PASS_INACTIVE_47_5_5_15_AUTHOR_DATA_ONLY",check_count:checks.length,passed:checks.length-failed.length,failed_count:failed.length,failed,checks,scope,qualifications:{native_acceptance_of_new_targets:null,source_reviews_not_control_approval:true,baseline_full_body_basis:"2066 actual Git identities plus genuine preserved control authority; supplied critical bodies checked completely",source_chain_complete_bodies:131,accepted_zero_tail_binary_basis:"previous complete saved-Git base64 readback; no provider-original request",fence_snapshot_not_live_claim:true,controller_helper_Lean_model_execution:0}};
}
