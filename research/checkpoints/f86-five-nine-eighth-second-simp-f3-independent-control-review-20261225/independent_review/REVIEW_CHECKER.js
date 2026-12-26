
function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}

function gitTreeHash(entries) {
 const sorted=[...entries].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const data=[];
 for(const e of sorted){data.push(...utf8(e.mode.replace(/^0(?=40000$)/,"")+" "+e.path+"\0"));for(let i=0;i<40;i+=2)data.push(parseInt(e.sha.slice(i,i+2),16));}
 return sha1([...utf8("tree "+data.length+"\0"),...data]);
}
function treeFromFiles(rows) {
 const node={};for(const r of rows){let p=node;const segs=r.path.split("/");for(const s of segs.slice(0,-1))p=p[s]??(p[s]={});p[segs.at(-1)]={_blob:r};}
 const trees={};
 function build(n,prefix){const entries=Object.entries(n).map(([path,x])=>x._blob?{path,mode:x._blob.mode,type:"blob",sha:x._blob.git_blob_sha1,size:x._blob.bytes}:{path,mode:"040000",type:"tree",sha:build(x,prefix?prefix+"/"+path:path)});const sha=gitTreeHash(entries);trees[prefix]={sha,tree:entries};return sha;}
 return {sha:build(node,""),trees};
}

function reviewF3(data) {
 const checks=[];
 function ck(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const hp=s=>pins(s), own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const prior=data.priorBodies, fresh=data.changedBodies, merged={...prior,...fresh};
 const oldRows=data.priorTree.tree.filter(x=>x.type==="blob"), oldMap=Object.fromEntries(oldRows.map(x=>[x.path,x]));
 const f=data.commit.files, root=data.packetRoot, rows=data.currentRows, rowMap=Object.fromEntries(rows.map(x=>[x.path,x]));
 const pp=JSON.parse(prior["gate_pins.json"]), p=JSON.parse(merged["gate_pins.json"]);
 const review=JSON.parse(data.priorReviewBody), req=JSON.parse(merged["CONTROL_REVIEW_REQUIREMENTS.json"]);
 ck("actual commit identity",data.commit.sha===data.candidate&&data.commit.commit.tree.sha===data.rootTree.sha);
 ck("sole genuine f2 review parent",eq(data.commit.parents.map(x=>x.sha),[data.priorReviewCommit]));
 ck("exact 25 file delta",f.length===25&&f.filter(x=>x.status==="modified").length===11&&f.filter(x=>x.status==="added").length===14);
 ck("no changed path outside current packet",f.every(x=>x.filename.startsWith(root+"/")));
 ck("f2 prior approval identity",hp(data.priorReviewBody).sha256==="4016134463fc22cfde80a032ec114d2cbd808f7ff3c33ae1b1bed2cf1cff81b0");
 ck("genuine previous status",review.status===req.required_status&&review.candidate.commit==="c6a85b6236905fb7e56069b7ffdb60875edfe76a");
 ck("previous review complete map",eq(review.approved_immutable_input_sha256,Object.fromEntries(Object.entries(pp.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"))));
 ck("previous data check receipt",data.priorResult.status==="PASS"&&data.priorResult.check_count===7971&&data.priorResult.failed===0);
 ck("previous 1188 actual files",oldRows.length===1188&&!data.priorTree.truncated);
 for(const x of f){const rel=x.filename.slice(root.length+1),h=hp(fresh[rel]);ck("changed body "+rel,h.git_blob_sha1===x.sha&&eq(h,{bytes:rowMap[rel].bytes,sha256:rowMap[rel].sha256,git_blob_sha1:rowMap[rel].git_blob_sha1}));}
 const tree=treeFromFiles(rows);
 ck("complete current 1202-file tree",rows.length===1202&&tree.sha===data.packetEntry.sha&&tree.sha==="8dd3b3076cdc1a32df6b5853173491c7b2780d7c");
 for(const [name,t] of Object.entries(data.shallowTrees))ck("actual shallow tree hash "+name,gitTreeHash(t.tree)===t.sha);
 ck("root→research",data.rootTree.tree.find(x=>x.path==="research").sha===data.shallowTrees.research.sha);
 ck("research→checkpoints",data.shallowTrees.research.tree.find(x=>x.path==="checkpoints").sha===data.shallowTrees.checkpoints.sha);
 ck("checkpoints→packet",data.shallowTrees.checkpoints.tree.find(x=>x.path==="f86-five-nine-eighth-second-simp-native-20261225").sha===tree.sha);
 const changed=new Set(f.filter(x=>x.status==="modified").map(x=>x.filename.slice(root.length+1)));
 for(const x of oldRows){
  const preserved=changed.has(x.path)?"prior/second_unactivated_f2/"+x.path:x.path, y=rowMap[preserved];
  ck("f2 preserved "+x.path,!!y&&y.mode===x.mode&&y.git_blob_sha1===x.sha&&y.bytes===x.size);
 }
 const expectedReplacements=[['claim.get("fence") == 2','claim.get("fence") == 3'],['pins.get("native_task_fence") == 2','pins.get("native_task_fence") == 3']];
 let forward=prior["run_gate.py"];
 for(const [a,b]of expectedReplacements){ck("unique old strict guard "+a,forward.split(a).length-1===1);forward=forward.replace(a,b);}
 ck("two literal full controller forward",forward===merged["run_gate.py"]);
 let inverse=merged["run_gate.py"];for(const[a,b]of expectedReplacements.slice().reverse()){ck("unique current strict guard "+b,inverse.split(b).length-1===1);inverse=inverse.replace(b,a);}
 ck("complete controller inverse",inverse===prior["run_gate.py"]);
 const diffs=[];for(let i=0;i<forward.length;i++)if(forward[i]!==prior["run_gate.py"][i])diffs.push(i);
 ck("exact two characters",diffs.length===2&&diffs.every(i=>prior["run_gate.py"][i]==="2"&&forward[i]==="3"));
 const rb=JSON.parse(merged["F3_REBINDING.json"]);
 ck("recorded exact two replacements",eq(rb.controller.exact_replacements,expectedReplacements.map(([before,after])=>({before,after}))));
 ck("recorded before/after",eq(hp(prior["run_gate.py"]),{bytes:rb.controller.before.bytes,sha256:rb.controller.before.sha256,git_blob_sha1:rb.controller.before.git_blob_sha1})&&eq(hp(forward),{bytes:rb.controller.after.bytes,sha256:rb.controller.after.sha256,git_blob_sha1:rb.controller.after.git_blob_sha1}));
 for(const x of rb.historical_copies)ck("full old copy "+x.before,merged[x.preserved]===prior[x.before]&&hp(merged[x.preserved]).sha256===x.sha256);
 ck("all 11 old full bodies retained",rb.historical_copies.length===11);
 ck("actual f2 review complete retained",merged[rb.prior_genuine_approval.file]===data.priorReviewBody);
 for(const key of new Set([...Object.keys(p),...Object.keys(pp)])){if(key==="files")continue;ck("config unchanged except fence "+key,key==="native_task_fence"?pp[key]===2&&p[key]===3:eq(pp[key],p[key]));}
 const claim=JSON.parse(merged["ACTUAL_NATIVE_CLAIM.json"]).task,iss=JSON.parse(merged["F3_ISSUANCE.json"]);
 const want={taskId:"p196-r64-five-nine-eighth-second-native-38-1-1",agentNumber:64,owner:"bowen",fence:3,expiresAt:1798258265633,status:"active",resultEventId:null,updatedAt:1798257365633};
 ck("exact genuine f3 issuance",eq(claim,want)&&eq(iss.genuine_reclaim.task,want)&&eq(req.current_task_snapshot,want)&&eq(rb.genuine_task,want));
 ck("historical f2 issuance retained",eq(iss.original_f2_snapshot,JSON.parse(prior["ACTUAL_NATIVE_CLAIM.json"])));
 ck("900000ms historical lease",claim.expiresAt-claim.updatedAt===900000);
 ck("live preflight not claimed",req.current_task_snapshot_is_live_preflight===false&&iss.historical_claim_is_not_live_prelaunch===true);
 for(const name of ["CLAIM_HISTORY.json","READINESS.json","PREPARATION_STATUS.json"]){const x=JSON.parse(merged[name]);ck("current f3 metadata "+name,(x.current_fence??x.current_claim_fence)===3);}
 ck("disabled with blockers",p.enabled===false&&p.activation_blockers.length===3);
 ck("pending control descriptor exact",eq(Object.keys(p.control_review).sort(),["file","sha256"])&&p.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&p.control_review.sha256===p.files[p.control_review.file]);
 ck("pending review not old approval",merged["INDEPENDENT_CONTROL_REVIEW.json"]===prior["INDEPENDENT_CONTROL_REVIEW.json"]&&JSON.parse(merged["INDEPENDENT_CONTROL_REVIEW.json"]).status!==req.required_status);
 const manifest=JSON.parse(merged["SOURCE_MANIFEST.json"]),bb=JSON.parse(merged["BODY_BINDINGS.json"]);
 const rowPins={};
 let full=0,reused=0;
 for(const x of rows){
  let h;
  if(own(merged,x.path)){h=hp(merged[x.path]);full++;ck("full current bytes "+x.path,h.git_blob_sha1===x.git_blob_sha1&&h.bytes===x.bytes);}
  else{h={bytes:x.bytes,git_blob_sha1:x.git_blob_sha1,sha256:pp.files[x.path]};reused++;ck("genuine retained identity "+x.path,!!oldMap[x.path]&&oldMap[x.path].sha===x.git_blob_sha1&&oldMap[x.path].size===x.bytes&&oldMap[x.path].mode===x.mode&&review.approved_immutable_input_sha256[x.path]===h.sha256);}
  rowPins[x.path]={path:x.path,mode:x.mode,...h};ck("current regular mode "+x.path,x.mode==="100644");
  if(x.path!=="gate_pins.json")ck("operative file hash "+x.path,p.files[x.path]===h.sha256);
 }
 ck("all current pins exactly except pins itself",eq(Object.keys(p.files).sort(),rows.map(x=>x.path).filter(x=>x!=="gate_pins.json").sort())&&Object.keys(p.files).length===1201);
 for(const [name,m,excludedKey]of [["SOURCE_MANIFEST.json",manifest,"excluded_self_describing_files"],["BODY_BINDINGS.json",bb,"excluded"]]){
  ck(name+" exact row set",eq(m.rows.map(x=>x.path).sort(),rows.map(x=>x.path).filter(x=>!m[excludedKey].includes(x)).sort()));
  for(const x of m.rows){const a=rowPins[x.path];ck(name+" row "+x.path,a&&x.bytes===a.bytes&&x.sha256===a.sha256&&x.git_blob_sha1===a.git_blob_sha1&&x.mode===a.mode);}
 }
 const code=req.approved_code_sha256;
 ck("seven current code map",Object.keys(code).length===7);
 for(const [k,v]of Object.entries(code))ck("approved code "+k,p.files[k]===v&&rowPins[k].sha256===v&&(k==="run_gate.py"||review.approved_code_sha256[k]===v));
 ck("same scope/limits",eq(p.new_scope,review.approved_scope)&&eq(req.approved_scope,review.approved_scope)&&eq(p.limits,review.approved_limits)&&eq(req.approved_limits,review.approved_limits));
 ck("same source/audit targets",eq(p.targets,pp.targets)&&eq(req.native_source_audits,p.targets));
 ck("same workflow/handoff/closure",req.approved_workflow_sha256===review.approved_workflow_sha256&&req.approved_input_handoff_sha256===review.approved_input_handoff_sha256&&eq(req.approved_operative_closure,review.approved_operative_closure));
 ck("workflow full bytes unchanged",merged["WORKFLOW.yml"]===prior["WORKFLOW.yml"]);
 ck("source genuine schema/authority unchanged",eq(p.source_authorities,pp.source_authorities)&&merged["source_reviews/SECOND_INDEPENDENT_SOURCE_REVIEW.json"]===prior["source_reviews/SECOND_INDEPENDENT_SOURCE_REVIEW.json"]);
 const cd=JSON.parse(merged["CONTROLLER_DELTA.json"]);let cb=merged[cd.prior_file];
 for(const r of cd.replacements){ck("cumulative controller occurrence "+r.label,cb.split(r.before).length-1===r.occurrences);cb=cb.split(r.before).join(r.after);}
 ck("cumulative 9-group forward",cd.replacements.length===9&&cb===forward);
 for(const r of cd.replacements.slice().reverse())cb=cb.split(r.after).join(r.before);
 ck("cumulative 9-group inverse",cb===merged[cd.prior_file]);
 const cfg=JSON.parse(merged["CONFIG_DELTA.json"]),cfgBase=JSON.parse(merged[cfg.baseline_pins_file]);
 let cfgForward={...cfgBase};for(const r of cfg.non_files){ck("cumulative config before "+r.key,eq(cfgForward[r.key],r.before));cfgForward[r.key]=r.after;}
 cfgForward.files=p.files;ck("cumulative 7 config forward",cfg.non_files.length===7&&eq(cfgForward,p));
 let cfgInverse={...p};for(const r of cfg.non_files.slice().reverse())cfgInverse[r.key]=r.before;cfgInverse.files=cfgBase.files;
 ck("cumulative 7 config inverse",eq(cfgInverse,cfgBase));
 const immutable=Object.fromEntries(Object.entries(p.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"));
 ck("exact 1200 immutable approvals",Object.keys(immutable).length===1200&&req.required_immutable_approval_rows===1200&&req.current_packet_body_count===1202);
 ck("all source/root/runtime authority inherited unchanged",rows.filter(x=>/^(accepted_imports.json|current_source\/|original37\/|runtime_manifest.json|sources\/|audits\/)/.test(x.path)).every(x=>oldMap[x.path]?.sha===x.git_blob_sha1));
 const failures=checks.filter(x=>!x.pass);
 return {schema:1,status:failures.length?"FAIL":"PASS",check_count:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,checks,
  facts:{current_files:rows.length,complete_current_paths:full,prior_approved_identity_reuses:reused,fresh_changed_body_reads:data.freshReadCount,explicit_current_history_body_reuses:25-data.freshReadCount,original_f2_files:oldRows.length,exact_modified:11,exact_added:14,current_fence:3,native_attempts:0,original_binders:19,original_premises:16,literal_alternatives:61,actual_runtime_entries:5151,code_hashes:7,immutable_approval_rows:1200},
  current_file_bindings:rowPins,approved_immutable_input_sha256:immutable,approved_code_sha256:code,approved_scope:p.new_scope,approved_limits:p.limits,
  native_execution:0,controller_execution:0,helper_execution:0,model_evaluation:0,provider_original_acquisition:0,ref_action:0};
}