
function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}

const checks=[];const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v; const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
const sorted=o=>Object.keys(o).sort();const sets=(a,b)=>same([...a].sort(),[...b].sort());
const j=n=>JSON.parse(body(n));const hashCache=new Map();const hash=s=>{if(!hashCache.has(s))hashCache.set(s,pins(s));return hashCache.get(s);};
const actual=new Map(meta.current_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
const old=new Map(meta.baseline_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
const p=j("gate_pins.json"), req=j("CONTROL_REVIEW_REQUIREMENTS.json"), m=j("SOURCE_MANIFEST.json"), bb=j("BODY_BINDINGS.json");
const preservation=j("BASELINE_PRESERVATION.json"), oldPins=j("prior/repair1_failed_f3/gate_pins.json"), oldReview=j("prior/repair1_failed_f3/INDEPENDENT_CONTROL_REVIEW.json");
ck("actual candidate/sole parent",meta.candidate.sha==="26c1b7b4f7a639d464f5dc5758f2dcd40f916562"&&meta.candidate.tree.sha==="791d660cbd831a3adabcfe3afa1280dea03f495f"&&same(meta.candidate.parents.map(x=>x.sha),["20b6a053285988b555e927b4fc8ea5e30f9eeea4"]));
ck("1143 complete Git leaves",actual.size===1143&&meta.current_tree.sha==="8ab6a1970accf2eb6a71e82de77481bc2a19268a"&&!meta.current_tree.truncated);
ck("1034 baseline leaves",old.size===1034&&meta.baseline_tree.sha==="fa8659122b2ce8852c47215890f52f54dcb79065"&&!meta.baseline_tree.truncated);
for(const k of ["current","parent","baseline"]){
 ck(k+" root relation",meta[k+"_root"].sha===meta[k+"_commit_tree"]);
 ck(k+" research link",meta[k+"_root"].tree.find(x=>x.path==="research").sha===meta[k+"_research"].sha);
 ck(k+" checkpoints link",meta[k+"_research"].tree.find(x=>x.path==="checkpoints").sha===meta[k+"_checkpoints"].sha);
}
const trim=(t,skip)=>t.tree.filter(x=>x.path!==skip).map(x=>({path:x.path,sha:x.sha,mode:x.mode,type:x.type}));
ck("only research root changes",same(trim(meta.current_root,"research"),trim(meta.parent_root,"research")));
ck("only checkpoints changes",same(trim(meta.current_research,"checkpoints"),trim(meta.parent_research,"checkpoints")));
ck("only current packet added",same(trim(meta.current_checkpoints,"f86-eight18-explicit-carry-native-20261225"),trim(meta.parent_checkpoints,"f86-eight18-explicit-carry-native-20261225"))&&!meta.parent_checkpoints.tree.some(x=>x.path==="f86-eight18-explicit-carry-native-20261225"));
ck("actual packet child",meta.current_checkpoints.tree.find(x=>x.path==="f86-eight18-explicit-carry-native-20261225").sha===meta.current_tree.sha);
ck("actual baseline child",meta.baseline_checkpoints.tree.find(x=>x.path==="f86-eight18-proof-repair1-native-20261225").sha===meta.baseline_tree.sha);
ck("prior independent approval exact origin",hash(body("prior/repair1_failed_f3/INDEPENDENT_CONTROL_REVIEW.json")).sha256==="1965fbd6ebf3d383c6b6fcbe1cd7056a18186d018915d67f10f4eedb1e7f0ee4"&&body("prior/repair1_failed_f3/INDEPENDENT_CONTROL_REVIEW.json")===meta.prior_review_origin);
ck("prior genuine approval status",oldReview.status==="PASS_EIGHT18_43_SOURCE_CONTROL_REVIEW_INACTIVE"&&oldReview.static_verification.all_pass&&oldReview.static_verification.actual_files===1034);
ck("prior review origin Git commit",meta.prior_review_commit.sha==="a3ed5ca72a51b9222c073ded24441f161cdc9c12"&&meta.prior_review_commit.files.some(x=>x.sha==="da8a79eaba142a80a93bb1333134539d48ff9590"&&x.status==="added"));
const baselineApproval={...oldPins.files};delete baselineApproval["INDEPENDENT_CONTROL_REVIEW.json"];
ck("prior1032 exact approval map",Object.keys(baselineApproval).length===1032&&same(oldReview.approved_immutable_input_sha256,baselineApproval));
ck("1142 exact operative pin paths",Object.keys(p.files).length===1142&&sets(Object.keys(p.files),[...actual.keys()].filter(x=>x!=="gate_pins.json")));
ck("manifest1139 exact paths",Object.keys(m.rows).length===1139&&sets(Object.keys(m.rows),[...actual.keys()].filter(x=>!m.excludes.includes(x))));
ck("body1140 exact paths",Object.keys(bb.rows).length===1140&&sets(Object.keys(bb.rows),[...actual.keys()].filter(x=>!bb.excludes.includes(x))));
const freshRows=[];const inheritedRows=[];
for(const [n,row]of actual){
 const s=body(n,false);
 if(typeof s==="string"){
  const h=hash(s);ck("complete remote body "+n,h.bytes===row.size&&h.git_blob_sha1===row.sha);
  if(n!=="gate_pins.json")ck("complete operative SHA "+n,h.sha256===p.files[n]);
  freshRows.push({path:n,...h,mode:row.mode,verification:"complete_remote_body_or_identical_Git_blob_alias"});
 }
 if(m.rows[n])ck("source manifest Git binding "+n,m.rows[n].bytes===row.size&&m.rows[n].git_blob_sha1===row.sha&&m.rows[n].mode===row.mode&&m.rows[n].sha256===p.files[n]);
 if(bb.rows[n])ck("body map Git binding "+n,bb.rows[n].bytes===row.size&&bb.rows[n].git_blob_sha1===row.sha&&bb.rows[n].mode===row.mode&&bb.rows[n].sha256===p.files[n]);
}
ck("1034 preservation rows",preservation.rows.length===1034&&sets(preservation.rows.map(x=>x.original_path),[...old.keys()]));
for(const row of preservation.rows){
 const original=old.get(row.original_path),current=actual.get(row.preserved_path);
 ck("original baseline mapping "+row.original_path,original.sha===row.git_blob_sha1&&original.size===row.bytes&&original.mode===row.mode);
 ck("current preserved identical body "+row.original_path,current&&current.sha===original.sha&&current.size===original.size&&current.mode===original.mode);
 ck("prior full-body SHA authority "+row.original_path,row.original_path==="gate_pins.json"?hash(body("prior/repair1_failed_f3/gate_pins.json")).sha256===row.sha256:oldPins.files[row.original_path]===row.sha256);
 if(typeof body(row.preserved_path,false)!=="string"){
  ck("unread current preserved SHA "+row.preserved_path,p.files[row.preserved_path]===row.sha256&&row.original_path===row.preserved_path);
  inheritedRows.push({...row,verification:"unchanged_genuine_prior_full_body_review_reuse"});
 }
}
ck("1004 unchanged/30 history copies",preservation.rows.filter(x=>x.original_path===x.preserved_path).length===1004&&preservation.rows.filter(x=>x.original_path!==x.preserved_path).length===30);
ck("all139 changed/new full bodies",meta.fresh_rows.length===139&&meta.fresh_rows.every(x=>typeof body(x.path,false)==="string"));
ck("all1143 accounted independently",new Set([...freshRows.map(x=>x.path),...inheritedRows.map(x=>x.preserved_path)]).size===1143);
function inverse(name,file){
 const d=j(name),before=body(d.baseline.file),after=body(file);
 ck(name+" original body pins",hash(before).bytes===d.baseline.bytes&&hash(before).sha256===d.baseline.sha256);
 ck(name+" current body pins",hash(after).bytes===d.current.bytes&&hash(after).sha256===d.current.sha256);
 let f=before;for(const g of d.groups){ck(name+" exact count "+g.label,f.split(g.old).length-1===g.count);f=f.split(g.old).join(g.new);}
 ck(name+" complete forward",f===after);
 let back=after;for(const g of [...d.groups].reverse()){ck(name+" inverse count "+g.label,back.split(g.new).length-1===g.count);back=back.split(g.new).join(g.old);}
 ck(name+" complete inverse",back===before);
 return d;
}
const cd=inverse("CONTROLLER_DELTA.json","run_gate.py"),wd=inverse("WORKFLOW_DELTA.json","WORKFLOW.yml");
ck("exact6 controller/3 workflow groups",cd.groups.length===6&&wd.groups.length===3);
const conf=j("CONFIG_DELTA.json"),before=JSON.parse(body(conf.baseline_file)),current=JSON.parse(body("gate_pins.json"));delete before.files;delete current.files;
ck("exact10 config groups",conf.groups.length===10);const f=JSON.parse(JSON.stringify(before));
for(const g of conf.groups){ck("config old "+g.field,same(f[g.field],g.before));f[g.field]=g.after;}
ck("config complete forward",same(f,current));
for(const g of [...conf.groups].reverse()){ck("config inverse "+g.field,same(f[g.field],g.after));f[g.field]=g.before;}
ck("config complete inverse",same(f,before));

const code=body("run_gate.py"),oldCode=body("prior/repair1_failed_f3/run_gate.py"),wf=body("WORKFLOW.yml");
const suffix=code.slice(code.indexOf("def bind_restored(")),main=code.slice(code.indexOf("def main():"));
const oldSuffix=oldCode.slice(oldCode.indexOf("def bind_restored(")),oldMain=oldCode.slice(oldCode.indexOf("def main():"));
const stage=code.slice(code.indexOf("        def stage("),code.indexOf("        record[\"status\"] = \"passed\""));
ck("entire restoration/native suffix exact",suffix===oldSuffix&&hash(suffix).bytes===16630&&hash(suffix).sha256==="5b59107c7772d5bfcadefaafb86feeae27d0b2e8d87f783cbc332c3d6c0797f5");
ck("entire main exact",main===oldMain&&hash(main).bytes===12002&&hash(main).sha256==="24e21e5c2245bb00cadf072b4fb9d50dda0eef12981ea7f6992a865f1d775515");
ck("exact3921 native block",hash(stage).bytes===3921&&hash(stage).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
const scope={accepted_inputs:43,new_modules:1,new_endpoints:1,native_stages:3};
const limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
ck("disabled exact scope/resources",p.enabled===false&&same(p.new_scope,scope)&&same(p.limits,limits)&&same(req.approved_scope,scope)&&same(req.approved_limits,limits));
ck("current approval genuinely pending",j("INDEPENDENT_CONTROL_REVIEW.json").status!=="PASS_EIGHT18_43_SOURCE_CONTROL_REVIEW_INACTIVE"&&req.current_control_approval===null&&p.activation_blockers.includes("PENDING_INDEPENDENT_CONTROL_REVIEW"));
ck("exact review/closure descriptors",same(p.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:p.files["INDEPENDENT_CONTROL_REVIEW.json"]})&&same(p.closure,{file:"accepted_imports.json",sha256:p.files["accepted_imports.json"],expected_import_count:43}));
const claim=j("ACTUAL_NATIVE_CLAIM.json").task;
ck("genuine frozen fence4 snapshot",same(claim,req.current_task_snapshot)&&claim.taskId==="p196-r64-eight18-native-43-1-1"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===p.native_task_fence&&claim.fence===4&&claim.status==="active"&&claim.resultEventId===null&&claim.expiresAt-claim.updatedAt===900000);
ck("strict dynamic fence guard retained",code.includes('claim["fence"] == pins.get("native_task_fence")')&&code.includes('type(claim.get("fence")) is int and claim["fence"] > 0'));
for(const[n,h]of Object.entries(req.approved_code_sha256))ck("exact approved code "+n,hash(body(n)).sha256===h&&p.files[n]===h);
ck("exact4 approved code fields",sets(Object.keys(req.approved_code_sha256),["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"]));
ck("unchanged helper/runtime Git objects",["runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","runtime_manifest.json","accepted_imports.json","ACCEPTED43_HANDOFF.json"].every(n=>actual.get(n).sha===old.get(n).sha&&p.files[n]===oldPins.files[n]));
ck("43 handoff descriptor exact",hash(body("ACCEPTED43_HANDOFF.json")).sha256===req.approved_input_handoff_sha256);
ck("workflow exact descriptor",hash(wf).sha256===req.approved_workflow_sha256);
const target=p.targets[0],authority=p.source_authorities[target.module],sr=j(authority.file),sb=j("explicit_carry_review/INDEPENDENT_BINDINGS.json"),ep=j("ENDPOINTS.json").endpoints[0];
ck("only one actual selected module/type",p.targets.length===1&&target.module==="P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen"&&target.endpoints.length===1&&target.endpoints[0]===target.module+".actual196_0001000_ten_eight_four_nine_eighteen");
ck("actual current review immutable origin",authority.review_commit==="20b6a053285988b555e927b4fc8ea5e30f9eeea4"&&authority.candidate_commit==="fcea33c4c3911b697423bc64d6a274c2d9585223"&&hash(body(authority.file)).sha256==="523c9ebf798ecfe957892d813bd9604bc6a956a1ae58dc857ab42d6d6652f1dc"&&hash(body(authority.file)).bytes===23439);
ck("source authority exact real schema",sr.schema===1&&sr.status==="PASS_UNCOMPILED"&&sr.candidate.commit===authority.candidate_commit&&sr.source.sha256===target.source_sha256&&sr.source.bytes===target.source_bytes&&sr.audit.sha256===target.audit_sha256&&sr.audit.bytes===target.audit_bytes&&sr.endpoint===target.endpoints[0]&&same(sr.exact_source_scope,{new_modules:1,endpoints:1}));
ck("17/14 full original binders",sr.original_binders===17&&sr.original_public_binders===17&&sr.original_premises===14&&sr.original_telescope_premises===14&&ep.original_binders===17&&ep.original_premises===14);
ck("source reviewed exact43 closure",same(sr.accepted_input_scope,{accepted_inputs:43,pending_dependencies:0,source_nodes:44,project_edges:80,standard_edges:5,sole_direct_import:"P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"}));
const air=sr.accepted_input_review;
ck("source admission qualifications preserved",["whole_manifest_equals_prior","all43_source_object_trace_key_mode_records_exact","original_unknown_and_null_fields_preserved","only_target_source_hash_changes_in_closure"].every(k=>air[k]===true)&&air.pending_current_object===null&&air.new_native_acceptance===false&&air.fresh_runtime_restoration_performed===false&&air.genuine_prior_source_review==="6e1925da747010992adc74dd9a0f6b8230b8b71f");
ck("source current manifest both aliases",air.manifest.sha256===hash(body("explicit_carry_source/ACCEPTED_INPUTS43.json")).sha256&&body("explicit_carry_source/ACCEPTED_INPUTS43.json")===body("eight18_source/ACCEPTED_INPUTS43.json"));
ck("278 genuine source checks and real fields",sr.static_verification.check_count===278&&sr.static_verification.failed.length===0&&sr.static_verification.complete_current_files===19&&sr.static_verification.actual_current_git_file_bindings===19&&sr.static_verification.source_delta_groups===1&&sr.static_verification.theorem_headers===36);
ck("source-only limitations exact",["Lean_execution","checker_execution","controller_or_project_helper_execution","model_or_census_execution","original_provider_acquisition","ref_action","current_source_acceptance","resource_fit_observed","native_control_approval"].every(k=>sr.limitations[k]===false)&&sr.blocking_findings.length===0);
ck("genuine companion status/whole body",hash(body("explicit_carry_review/INDEPENDENT_BINDINGS.json")).sha256===sr.bindings.sha256&&sr.bindings.sha256==="e39797cb0316cd43bec4a9c3b280a49c24df227f55e22b8556ca5902e0470e14"&&sr.bindings.bytes===371836&&sb.status==="PASS_DATA_ONLY"&&same(sb.candidate,sr.candidate)&&sb.check_count===278&&sb.failed.length===0&&sb.current_complete_body_bindings.length===19);
ck("genuine companion zero executions",["proof_execution","model_execution","project_helper_execution","controller_execution","provider_original_acquisitions","ref_mutations"].every(k=>sb.actions[k]===0));
for(const r of sb.current_complete_body_bindings){const n="explicit_carry_source/"+r.path,h=hash(body(n));ck("source packet exact original "+r.path,h.bytes===r.bytes&&h.sha256===r.sha256&&p.files[n]===r.sha256);}
const text=body(target.source_file),audit=body(target.audit_file);
ck("selected source/audit exact review aliases",text===body("explicit_carry_source/draft/OuterElevenTenEightFourNineEighteen.lean.txt")&&audit===body("explicit_carry_source/draft/ImportedAudit.lean.txt")&&body(authority.file)===body("explicit_carry_review/INDEPENDENT_SOURCE_REVIEW.json"));
ck("source/audit full exact hashes",hash(text).sha256===target.source_sha256&&hash(text).bytes===30052&&hash(audit).sha256===target.audit_sha256&&hash(audit).bytes===3070);
const marker="theorem "+target.endpoints[0].split(".").pop();
const literal=text.split(marker)[1].split(" := by")[0],literalAudit=audit.split("\nexample")[1].split(" :=")[0],pub=j("eight18_source/PUBLIC_TYPES.json");
ck("unique full type",text.split(marker).length===2&&audit.split("\nexample\n").length===2);
ck("exact full literal type chains",literal===literalAudit&&literal===ep.literal_type&&literal===ep.audit_literal_type&&literal===pub.literal_full_type&&literal===pub.literal_audit_type&&literal===sr.literal_full_type&&literal===sr.full_literal_type&&literal===sr.full_type);
ck("full type hash/telescope/audit",hash(literal).sha256===ep.literal_type_sha256&&ep.literal_type_sha256===ep.audit_literal_type_sha256&&ep.literal_type_sha256===sr.literal_type_sha256&&sr.public_telescope===literal.split(" :\n",1)[0]+" :\n"&&sr.full_audit_text===audit);
ck("no hidden witness/age premises",pub.original_binders===17&&pub.original_premises===14&&pub.additional_history_age_growth_premises===0&&pub.same_t_d_L===true&&ep.predicate_expansion===null);
const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
ck("source accepted49 only/audit target only",same(imports(text),target.source_imports)&&same(target.source_imports,["P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"])&&same(imports(audit),[target.module]));
const pd=j("explicit_carry_source/PROOF_DELTA.json"),oldText=body("prior/repair1_failed_f3/"+target.source_file);
ck("single source proof inverse",text.split(pd.after).length===2&&text.replace(pd.after,pd.before)===oldText&&oldText.replace(pd.before,pd.after)===text);
const failed=sr.actual_failed_original;
ck("actual failure binding",failed.commit==="1e94e922aa8118fb80c57e0fe747c1cc0db2b11a"&&failed.head==="50ee43c49b01f792bf5ba383e0e1e799233c77e3"&&failed.run===51884678468&&failed.job===160411962012&&failed.attempt===1&&failed.returncode===1&&failed.stages===1&&failed.new_objects===0&&failed.replays===0&&failed.imported_audits===0&&failed.recovery_sorryAx_rejected);
ck("original failed log complete",hash(body("actual_51884678468_1/original/r64-eight18-native/evidence/OuterElevenTenEightFourNineEighteen.compile.log")).sha256===failed.compile_log.sha256);

return {checks,failed:checks.filter(x=>!x.pass),complete:freshRows,inherited:inheritedRows};