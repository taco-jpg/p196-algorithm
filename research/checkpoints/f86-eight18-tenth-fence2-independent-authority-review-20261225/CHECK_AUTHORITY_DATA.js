
function utf8(s) {
 const out=[];
 for (const ch of s) {
  const c=ch.codePointAt(0);
  if(c<128)out.push(c);
  else if(c<2048)out.push(192|(c>>6),128|(c&63));
  else if(c<65536)out.push(224|(c>>12),128|((c>>6)&63),128|(c&63));
  else out.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));
 }
 return out;
}
function padded(bytes) {
 const a=bytes.slice(),bits=bytes.length*8;
 a.push(128);while(a.length%64!==56)a.push(0);
 const hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(const x of [hi,lo])for(let sh=24;sh>=0;sh-=8)a.push((x>>>sh)&255);
 return a;
}
function sha256bytes(bytes) {
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(bytes),w=new Int32Array(64);
 const rr=(v,n)=>(v>>>n)|(v<<(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}
  let [A,B,C,D,E,F,G,H]=h;
  for(let i=0;i<64;i++){const t1=(H+(rr(E,6)^rr(E,11)^rr(E,25))+((E&F)^(~E&G))+K[i]+w[i])|0,t2=((rr(A,2)^rr(A,13)^rr(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}
  [A,B,C,D,E,F,G,H].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function sha1bytes(bytes){
 const a=padded(bytes),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Int32Array(80);
 const rl=(v,n)=>(v<<n)|(v>>>(32-n));
 for(let o=0;o<a.length;o+=64){
  for(let i=0;i<16;i++)w[i]=(a[o+i*4]<<24)|(a[o+i*4+1]<<16)|(a[o+i*4+2]<<8)|a[o+i*4+3];
  for(let i=16;i<80;i++)w[i]=rl(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let[A,B,C,D,E]=h;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rl(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rl(B,30);B=A;A=t;}
  [A,B,C,D,E].forEach((v,i)=>h[i]=(h[i]+v)|0);
 }
 return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function fingerprint(s){const b=utf8(s);return{bytes:b.length,sha256:sha256bytes(b),git_blob_sha1:sha1bytes(utf8("blob "+b.length+"\0").concat(b)),mode:"100644"};}

function reviewAuthorityAmendment(input) {
 const {bodies,lane,commit,expected,actualClaims}=input;
 const get=p=>bodies[lane+"/"+p], parse=p=>JSON.parse(get(p));
 const checks=[]; const ck=(name,ok,detail)=>{checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});};
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const same=(a,b)=>canon(a)===canon(b);
 const fp=fingerprint;
 const a=parse("FENCE2_AUTHORITY_AMENDMENT.json"), d=parse("FENCE2_AUTHORITY_DELTA.json"), p=parse("gate_pins.json"), oldp=parse("prior/fence1_authority/gate_pins.json"), prior=parse("prior/fence1_authority/GENUINE_FULL_CONTROL_REVIEW.json"), req=parse("CONTROL_REVIEW_REQUIREMENTS.json");
 const rows=(prefix)=>{const bb=parse(prefix+"BODY_BINDINGS.json");const list=bb.rows||bb.files;const m=Object.fromEntries(list.map(r=>[r.path,{...r}]));for(const f of bb.excludes){const body=get(prefix+f);if(typeof body!=="string")throw Error("Missing excluded "+prefix+f);m[f]={path:f,...fp(body)};}return m;};
 const current=rows(""), old=rows("prior/fence1_authority/");
 function treeSha(map) {const root={};for(const [p,r] of Object.entries(map)){const seg=p.split("/");let n=root;for(let i=0;i<seg.length-1;i++){n[seg[i]]??={};n=n[seg[i]];}n[seg.at(-1)]={_blob:r.git_blob_sha1,_mode:r.mode};}
 function visit(n){const entries=Object.entries(n).map(([name,x])=>({name,mode:x._blob?x._mode:"40000",sha:x._blob||visit(x),sort:name+(x._blob?"":"/")})).sort((a,b)=>{const x=utf8(a.sort),y=utf8(b.sort);for(let i=0;i<Math.min(x.length,y.length);i++){if(x[i]!==y[i])return x[i]-y[i];}return x.length-y.length;});let bytes=[];for(const e of entries)bytes.push(...utf8(e.mode+" "+e.name+"\0"),...e.sha.match(/../g).map(x=>parseInt(x,16)));return sha1bytes(utf8("tree "+bytes.length+"\0").concat(bytes));} return visit(root);}
 ck("actual commit sole genuine-review parent",commit.parents.length===1&&commit.parents[0].sha===expected.expected_parent);
 ck("actual root tree",commit.commit.tree.sha===expected.expected_tree);
 ck("amendment candidate root and genuine parent",a.packet_root===expected.root&&a.sole_parent===expected.expected_parent);
 ck("prior genuine candidate",prior.candidate.commit===a.baseline_candidate);
 ck("prior review status",prior.status===req.required_status||prior.status===req.status_required);
 ck("prior review body identity",fp(get("prior/fence1_authority/GENUINE_FULL_CONTROL_REVIEW.json")).sha256===a.genuine_prior_full_control_review.sha256);
 ck("all baseline pins prior approved",Object.entries(oldp.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json").every(([k,v])=>prior.approved_immutable_input_sha256[k]===v));
 ck("baseline map count",Object.keys(old).length===a.baseline_file_count);
 ck("current map count",Object.keys(current).length===a.current_file_count);
 const oldTree=treeSha(old), newTree=treeSha(current);
 ck("original packet tree independently reconstructed",oldTree===a.baseline_packet_tree,{computed:oldTree,expected:a.baseline_packet_tree});
 ck("new packet tree independently reconstructed",newTree===expected.packet_tree,{computed:newTree,expected:expected.packet_tree});
 const mods=commit.files.filter(f=>f.status==="modified").map(f=>f.filename.slice(expected.root.length+1)).sort(),adds=commit.files.filter(f=>f.status==="added").map(f=>f.filename.slice(expected.root.length+1)).sort();
 ck("exact modified paths",same(mods,[...a.modified_paths].sort()));
 ck("exact added paths",same(adds,[...a.added_paths].sort()));
 ck("no delete or foreign path",commit.files.every(f=>["added","modified"].includes(f.status)&&f.filename.startsWith(expected.root+"/")));
 for(const f of commit.files){const rel=f.filename.slice(expected.root.length+1),body=get(rel),id=fp(body);ck("complete actual changed body "+rel,id.git_blob_sha1===f.sha&&current[rel]?.git_blob_sha1===f.sha&&current[rel]?.sha256===id.sha256&&current[rel]?.bytes===id.bytes);}
 for(const [path,r] of Object.entries(old)){if(!a.modified_paths.includes(path))ck("unchanged exact original "+path,same(r,current[path]));}
 for(const h of a.historical_overwritten_bodies){const body=get(h.retained_path),id=fp(body);ck("preserved whole old authority "+h.original_path,id.git_blob_sha1===old[h.original_path]?.git_blob_sha1&&id.sha256===h.sha256&&id.git_blob_sha1===current[h.retained_path]?.git_blob_sha1);}
 const restored=JSON.parse(JSON.stringify(current));for(const x of d.whole_packet_inverse.restore_modified_from_history)restored[x.file]={...current[x.exact_history],path:x.file};for(const k of d.whole_packet_inverse.delete_exact_added_paths)delete restored[k];
 ck("whole-packet inverse exact identities",same(restored,old));
 ck("whole-packet inverse exact Git tree",treeSha(restored)===a.baseline_packet_tree);
 function applyGroups(obj,groups,reverse){const result=JSON.parse(JSON.stringify(obj));for(const g of reverse?[...groups].reverse():groups){const oldKey=reverse?"after":"before",newKey=reverse?"before":"after";let n=result;for(const k of g.path.slice(0,-1)){if(!n||typeof n!=="object")throw Error("invalid group parent");n=n[k];}const key=g.path.at(-1),present=Object.hasOwn(n,key);if(present!==g[oldKey+"_present"]||(present&&!same(n[key],g[oldKey])))throw Error("group precondition "+g.path.join("."));if(g[newKey+"_present"])n[key]=JSON.parse(JSON.stringify(g[newKey]));else delete n[key];}return result;}
 const allowed={
 "ACTUAL_NATIVE_CLAIM.json":["task.fence","task.updatedAt","task.expiresAt"],
 "CLAIM_QUALIFICATION.json":["task.fence","task.updatedAt","task.expiresAt","historical_previous_gate_claim"],
 "CONTROL_REVIEW_REQUIREMENTS.json":["frozen_current_fence","current_task_snapshot.fence","current_task_snapshot.updatedAt","current_task_snapshot.expiresAt","historical_full_control_review","authority_amendment_review_required","authority_amendment_delta","current_packet_files","required_pin_count","required_immutable_approvals"],
 "FINALIZATION_CONTRACT.json":["sole_candidate_parent","current_fence","claim_frozen.fence","claim_frozen.updatedAt","claim_frozen.expiresAt","historical_full_control_review","authority_amendment_review_pending"],
 "READINESS.json":["status","claim_snapshot.fence","claim_snapshot.updatedAt","claim_snapshot.expiresAt","blockers"],
 "READINESS_AND_FINALIZATION.json":["blockers","independent_controls","current_claim_fence"],
 "SCOPE.json":["frozen_fence"],
 "PACKAGE.json":["status","sole_parent","native_task_fence","current_body_count","pins","immutable_approvals","independent_full_control_review","authority_amendment"],
 "INDEPENDENT_CONTROL_REVIEW.json":["status","candidate_enabled","required_status","qualification","historical_full_control_review","frozen_current_fence"]
 };
 for(const g of d.core_json_file_groups){const before=parse(g.history_file),after=parse(g.file);ck("JSON forward "+g.file,same(applyGroups(before,g.groups,false),after));ck("JSON inverse "+g.file,same(applyGroups(after,g.groups,true),before));ck("allowed authority fields "+g.file,g.groups.every(x=>allowed[g.file]?.includes(x.path.join("."))),g.groups.map(x=>x.path.join(".")));ck("exact JSON before identity "+g.file,fp(get(g.history_file)).sha256===g.before.sha256);ck("exact JSON after identity "+g.file,fp(get(g.file)).sha256===g.after.sha256);}
 const np=JSON.parse(JSON.stringify(p)),op=JSON.parse(JSON.stringify(oldp));delete np.files;delete op.files;
 ck("pins scalars forward",same(applyGroups(op,d.gate_pins_scalar_groups,false),np));ck("pins scalars inverse",same(applyGroups(np,d.gate_pins_scalar_groups,true),op));
 ck("only three pin scalar amendments",d.gate_pins_scalar_groups.length===3&&same(d.gate_pins_scalar_groups.map(x=>x.path.join(".")).sort(),["activation_blockers","control_review.sha256","native_task_fence"].sort()));
 ck("operative disabled and review pending",p.enabled===false&&parse("INDEPENDENT_CONTROL_REVIEW.json").status==="PENDING_INDEPENDENT_FENCE2_AUTHORITY_AMENDMENT_REVIEW"&&p.activation_blockers.length===2);
 ck("descriptor exact two fields",same(Object.keys(p.control_review).sort(),["file","sha256"])&&p.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&p.control_review.sha256===fp(get(p.control_review.file)).sha256);
 ck("pin exact key set",same(Object.keys(p.files).sort(),Object.keys(current).filter(x=>x!=="gate_pins.json").sort())&&Object.keys(p.files).length===a.current_pins);
 for(const [path,hash] of Object.entries(p.files))ck("current pin "+path,current[path]?.sha256===hash&&current[path]?.mode==="100644");
 for(const fn of ["BODY_BINDINGS.json","SOURCE_MANIFEST.json"]){const doc=parse(fn),list=doc.rows||doc.files;ck(fn+" exclusions and count",same(list.map(x=>x.path).sort(),Object.keys(current).filter(x=>!doc.excludes.includes(x)).sort()));for(const row of list)ck(fn+" exact row "+row.path,same(row,current[row.path]));}
 const claim=parse("ACTUAL_NATIVE_CLAIM.json").task,service=actualClaims.find(x=>x.taskId===claim.taskId);
 ck("exact genuine reclaimed issuance",same(claim,a.authority.genuine_reclaimed_fence2_claim)&&claim.fence===2&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.status==="active"&&claim.resultEventId===null&&claim.expiresAt-claim.updatedAt===900000);
 ck("same current owner/fence after renewal",service?.fence===2&&service.agentNumber===64&&service.owner==="bowen"&&service.status==="active");
 ck("strict original claim guard retained",get("run_gate.py").includes(a.controller.strict_guard)&&a.controller.change_count===0);
 ck("strict guard rejects stale fence",a.controller.strict_guard.includes('claim["fence"] == pins.get("native_task_fence")')&&a.controller.strict_guard.includes('type(claim.get("fence")) is int')&&a.controller.strict_guard.includes('claim["expiresAt"] - claim["updatedAt"] == 900000'));
 ck("controller and workflow exact prior approvals",fp(get("run_gate.py")).sha256===prior.approved_code_sha256["run_gate.py"]&&fp(get("WORKFLOW.yml")).sha256===prior.approved_workflow_sha256&&get("WORKFLOW.yml").includes(p.proposed_branch));
 ck("all scope/limits and code approvals unchanged",same(p.new_scope,prior.approved_scope)&&same(p.limits,prior.approved_limits)&&same(req.approved_code_sha256,prior.approved_code_sha256));
 ck("all original native/targets/runtime/provider fields unchanged",same(oldp.targets,p.targets)&&same(oldp.runtime,p.runtime)&&same(oldp.closure,p.closure)&&same(oldp.source_authorities,p.source_authorities));
 for(const [path,r] of Object.entries(a.unchanged_critical_identities))ck("critical exact unchanged "+path,same(current[path],r)&&same(old[path],r));
 ck("no executable/source/audit delta",["controller_groups","workflow_groups","source_groups","audit_groups"].every(k=>d[k].length===0));
 ck("author actions remain zero and no selfapproval",Object.values(a.actions).every(x=>x===0)&&d.self_approval===false);
 ck("same scope full contract inherited",same(req.approved_scope,prior.approved_scope)&&same(req.approved_limits,prior.approved_limits));
 const immutable=Object.fromEntries(Object.entries(p.files).filter(([k])=>k!=="INDEPENDENT_CONTROL_REVIEW.json"));ck("current immutable approval count",Object.keys(immutable).length===a.current_immutable_approvals);
 if(lane==="eight16"){ck("placeholder explicitly disabled",parse("INDEPENDENT_CONTROL_REVIEW.json").candidate_enabled===false);ck("required status equals unchanged controller",parse("INDEPENDENT_CONTROL_REVIEW.json").required_status==="PASS_EIGHT16_43_SOURCE_CONTROL_REVIEW_INACTIVE");ck("package authority pointer exact",parse("PACKAGE.json").authority_amendment==="FENCE2_AUTHORITY_AMENDMENT.json");}
 return {status:checks.every(x=>x.ok)?"PASS":"FAIL",checks,failures:checks.filter(x=>!x.ok),count:checks.length,current_map:current,baseline_map:old,approved_immutable_input_sha256:immutable,baseline_packet_tree:oldTree,current_packet_tree:newTree};
}
