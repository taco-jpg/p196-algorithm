/* Preserved reviewer-only schema assumption; not a candidate execution. */
function reviewPartial(body, meta) {

function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}

const checks=[];const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
const same=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b)),keys=o=>Object.keys(o).sort(),sets=(a,b)=>same([...a].sort(),[...b].sort());
const j=n=>JSON.parse(body(n));const cache=new Map(),hash=s=>{if(!cache.has(s))cache.set(s,pins(s));return cache.get(s);};
const actual=new Map(meta.current_tree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r])),old=new Map(meta.baseline_tree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
const p=j("gate_pins.json"),req=j("CONTROL_REVIEW_REQUIREMENTS.json"),m=j("SOURCE_MANIFEST.json"),bb=j("BODY_BINDINGS.json"),pres=j("SECOND_BASELINE_PRESERVATION.json");
const oldPins=j("prior/second_unactivated_f1/gate_pins.json"),oldReview=j("historical_reviews/ORIGINAL_SECOND38_CONTROL_REVIEW.json");
ck("actual candidate identity and sole parent",meta.candidate.sha==="c6a85b6236905fb7e56069b7ffdb60875edfe76a"&&meta.candidate.tree.sha==="70feb271169c29a023b4ad941d9976014de17e87"&&same(meta.candidate.parents.map(r=>r.sha),["d6cb00c9663237c5fdee918d821c36364d98a823"]));
ck("actual1188 current Git leaves",actual.size===1188&&meta.current_tree.sha==="b0b7582cad3a7119753eebbcae88bd07ab88120b"&&!meta.current_tree.truncated);
ck("actual1004 baseline Git leaves",old.size===1004&&meta.baseline_tree.sha==="d90163d550dd849d21048a3c43ee5c2e0ecfde3c"&&!meta.baseline_tree.truncated);
const strip=(t,skip)=>t.tree.filter(r=>r.path!==skip).map(({path,mode,type,sha})=>({path,mode,type,sha}));
for(const n of ["current","parent","baseline"]){
 ck(n+" actual research link",meta[n+"_root"].tree.find(r=>r.path==="research").sha===meta[n+"_research"].sha);
 ck(n+" actual checkpoints link",meta[n+"_research"].tree.find(r=>r.path==="checkpoints").sha===meta[n+"_checkpoints"].sha);
}
ck("whole .github and nonresearch unchanged",same(strip(meta.current_root,"research"),strip(meta.parent_root,"research")));
ck("other research unchanged",same(strip(meta.current_research,"checkpoints"),strip(meta.parent_research,"checkpoints")));
const packetName="f86-five-nine-eighth-second-simp-native-20261225";
ck("only one new packet subtree",!meta.parent_checkpoints.tree.some(r=>r.path===packetName)&&same(strip(meta.current_checkpoints,packetName),strip(meta.parent_checkpoints,packetName))&&meta.current_checkpoints.tree.find(r=>r.path===packetName).sha===meta.current_tree.sha);
ck("baseline root exact",meta.baseline_commit.tree.sha===meta.baseline_root.sha&&meta.baseline_checkpoints.tree.find(r=>r.path==="f86-five-nine-eighth-second-native-20261225").sha===meta.baseline_tree.sha);
ck("genuine prior independent approval",oldReview.schema===1&&oldReview.status==="PASS_FIVE_NINE_EIGHTH_SECOND38_SOURCE_CONTROL_REVIEW_INACTIVE"&&oldReview.reviewer==="/root/uniform_gluing"&&oldReview.candidate.commit==="1af83e27c13e42d3224103eb60296d46ae4e0a28"&&oldReview.candidate.packet_tree===meta.baseline_tree.sha&&oldReview.static_verification.complete_current_files===1004);
ck("prior genuine approval actual origin",hash(body("historical_reviews/ORIGINAL_SECOND38_CONTROL_REVIEW.json")).sha256==="0526cacb2800ea3cee29b7c50d51d03b0e324aca1bb7d8009f3aae838e7cb30a"&&meta.prior_control_review_commit.sha==="0316823e5a79017ebb4bc3fda579f2579f389c1f"&&meta.prior_control_review_commit.files.some(r=>r.sha===hash(body("historical_reviews/ORIGINAL_SECOND38_CONTROL_REVIEW.json")).git_blob_sha1&&r.status==="added"));
const priorMap={...oldPins.files};delete priorMap["INDEPENDENT_CONTROL_REVIEW.json"];
ck("exact1002 prior immutable approvals",Object.keys(priorMap).length===1002&&same(priorMap,oldReview.approved_immutable_input_sha256));
ck("exact1187 operative pins",Object.keys(p.files).length===1187&&sets(keys(p.files),[...actual.keys()].filter(n=>n!=="gate_pins.json")));
ck("exact1184 source manifest paths",m.rows.length===1184&&sets(m.rows.map(r=>r.path),[...actual.keys()].filter(n=>!m.excluded_self_describing_files.includes(n))));
ck("exact1185 body-binding paths",bb.rows.length===1185&&sets(bb.rows.map(r=>r.path),[...actual.keys()].filter(n=>!bb.excluded.includes(n))));
for(const [label,map]of [["manifest",m.rows],["body",bb.rows]])for(const row of map){const a=actual.get(row.path);ck(label+" full actual Git binding "+row.path,!!a&&a.sha===row.git_blob_sha1&&a.size===row.bytes&&a.mode===row.mode&&p.files[row.path]===row.sha256);}
const complete=[],inherited=[];
for(const [n,row]of actual){
 const s=body(n,false);if(typeof s!=="string")continue;const h=hash(s);
 ck("complete body "+n,h.git_blob_sha1===row.sha&&h.bytes===row.size&&row.mode==="100644");
 if(n!=="gate_pins.json")ck("complete operative hash "+n,h.sha256===p.files[n]);
 complete.push({path:n,...h,mode:row.mode,verification:"complete_Git_body_or_identical_blob_alias"});
}
ck("all1004 baseline rows",pres.rows.length===1004&&sets(pres.rows.map(r=>r.original_path),[...old.keys()]));
for(const r of pres.rows){
 const a=old.get(r.original_path),c=actual.get(r.preserved_path);
 ck("baseline actual metadata "+r.original_path,a.sha===r.git_blob_sha1&&a.size===r.bytes&&a.mode===r.mode);
 ck("current baseline preservation "+r.original_path,!!c&&c.sha===a.sha&&c.size===a.size&&c.mode===a.mode);
 ck("prior complete SHA authority "+r.original_path,r.original_path==="gate_pins.json"?hash(body("prior/second_unactivated_f1/gate_pins.json")).sha256===r.sha256:oldPins.files[r.original_path]===r.sha256);
 if(typeof body(r.preserved_path,false)!=="string"){ck("unchanged approved SHA "+r.preserved_path,r.original_path===r.preserved_path&&p.files[r.preserved_path]===r.sha256);inherited.push({...r,verification:"unchanged_genuine_prior_approval_reuse"});}
}
ck("976 unchanged28 history originals184 additions",pres.rows.filter(r=>r.original_path===r.preserved_path).length===976&&pres.rows.filter(r=>r.original_path!==r.preserved_path).length===28&&actual.size-old.size===184);
ck("all212 changed/new paths completely read",meta.fresh_rows.length===212&&meta.fresh_rows.every(r=>typeof body(r.path,false)==="string"));
ck("all1188 paths accounted",new Set([...complete.map(r=>r.path),...inherited.map(r=>r.preserved_path)]).size===1188);
function reversible(n){
 const d=j(n),a=body(d.prior_file),z=body(d.current_file);let f=a;
 ck(n+" baseline hashes",hash(a).bytes===d.before.bytes&&hash(a).sha256===d.before.sha256&&hash(a).git_blob_sha1===d.before.git_blob_sha1);
 ck(n+" current hashes",hash(z).bytes===d.after.bytes&&hash(z).sha256===d.after.sha256&&hash(z).git_blob_sha1===d.after.git_blob_sha1);
 for(const g of d.replacements){ck(n+" forward occurrences "+g.label,f.split(g.before).length-1===g.occurrences);f=f.split(g.before).join(g.after);}
 ck(n+" full forward",f===z);
 for(const g of [...d.replacements].reverse()){ck(n+" reverse occurrences "+g.label,f.split(g.after).length-1===g.occurrences);f=f.split(g.after).join(g.before);}
 ck(n+" full inverse",f===a);return d;
}
const cd=reversible("CONTROLLER_DELTA.json"),wd=reversible("WORKFLOW_DELTA.json");
ck("exact9 controller3 workflow groups",cd.replacements.length===9&&wd.replacements.length===3);
const cfg=j("CONFIG_DELTA.json"),oldCfg=JSON.parse(body(cfg.baseline_pins_file)),newCfg=JSON.parse(body("gate_pins.json"));delete oldCfg.files;delete newCfg.files;let cf=JSON.parse(JSON.stringify(oldCfg));
ck("exact7 nonfile configuration groups",cfg.non_files.length===7);
for(const g of cfg.non_files){ck("config before "+g.key,same(cf[g.key],g.before));cf[g.key]=g.after;}ck("configuration full forward",same(cf,newCfg));
for(const g of [...cfg.non_files].reverse()){ck("config inverse "+g.key,same(cf[g.key],g.after));cf[g.key]=g.before;}ck("configuration full inverse",same(cf,oldCfg));

const code=body("run_gate.py"),oldCode=body("prior/second_unactivated_f1/run_gate.py"),wf=body("WORKFLOW.yml"),scope={accepted_inputs:38,new_modules:1,new_endpoints:1,native_stages:3},limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
const suffix=code.slice(code.indexOf("def restore_and_bind38(")),main=code.slice(code.indexOf("def main():")),stage=code.slice(code.indexOf("        def stage("),code.indexOf('        need(len(record["targets"])'));
ck("unchanged19618 restoration/native suffix",suffix===oldCode.slice(oldCode.indexOf("def restore_and_bind38("))&&hash(suffix).bytes===19618&&hash(suffix).sha256==="caed219b808fae4cc5c5d923a5842ecf8d02a51c2e8ffd48221d3f40f0bf4ad1");
ck("unchanged14208 full main",main===oldCode.slice(oldCode.indexOf("def main():"))&&hash(main).bytes===14208&&hash(main).sha256==="30635eae4ba2898c27c68bf649879c5fd6b098eab3dec53741801527357423f3");
ck("unchanged3921 native stage",hash(stage).bytes===3921&&hash(stage).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
ck("disabled exact38/1/1/3 and resources",p.enabled===false&&same(p.new_scope,scope)&&same(req.approved_scope,scope)&&same(p.limits,limits)&&same(req.approved_limits,limits)&&p.activation_blockers.length>0&&j("INDEPENDENT_CONTROL_REVIEW.json").status!==req.required_status);
ck("exact operative descriptors",same(p.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:p.files["INDEPENDENT_CONTROL_REVIEW.json"]})&&same(p.closure,{file:"accepted_imports.json",sha256:p.files["accepted_imports.json"],expected_import_count:38})&&same(p.closure,req.approved_operative_closure));
const claim=j("ACTUAL_NATIVE_CLAIM.json").task;
ck("genuine historicalf2 snapshot not live claim",same(claim,req.current_task_snapshot)&&claim.taskId==="p196-r64-five-nine-eighth-second-native-38-1-1"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===2&&p.native_task_fence===2&&claim.status==="active"&&claim.resultEventId===null&&claim.expiresAt-claim.updatedAt===900000&&req.current_task_snapshot_is_live_preflight===false);
ck("both strictf2 comparisons",code.includes('claim.get("fence") == 2')&&code.includes('pins.get("native_task_fence") == 2')&&!code.includes('claim.get("fence") == 1')&&!code.includes('pins.get("native_task_fence") == 1'));
const codeNames=["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","original37/run_gate.py","original37/original36/run_gate.py","original37/original36/original35/run_gate.py"];
ck("exact7 code approval names",sets(keys(req.approved_code_sha256),codeNames));
for(const n of codeNames)ck("current code hash "+n,hash(body(n)).sha256===req.approved_code_sha256[n]&&p.files[n]===req.approved_code_sha256[n]);
for(const n of codeNames.filter(n=>n!=="run_gate.py"))ck("unchanged accepted helper "+n,old.get(n).sha===actual.get(n).sha&&oldPins.files[n]===p.files[n]);
ck("unchanged runtime/38 data manifest",["runtime_manifest.json","accepted_imports.json","INPUTS38_HANDOFF.json"].every(n=>old.get(n).sha===actual.get(n).sha&&oldPins.files[n]===p.files[n])&&same(p.runtime,oldPins.runtime));
ck("workflow/handoff exact review bindings",hash(wf).sha256===req.approved_workflow_sha256&&hash(body("INPUTS38_HANDOFF.json")).sha256===req.approved_input_handoff_sha256);
const target=p.targets[0],sr=j("source_reviews/SECOND_INDEPENDENT_SOURCE_REVIEW.json"),sb=j("source_reviews/SECOND_INDEPENDENT_BINDINGS.json"),checked=j("current_source/independent_review/REVIEW_CHECK_RESULT.json"),design=j("current_source/PUBLIC_TYPES.json"),currentUnion=j("current_source/INPUT_BINDINGS38.json"),sourceUnion=j("source_packet/ACCEPTED_INPUTS38.json");
ck("one selected Second38 target",p.targets.length===1&&target.module==="P196.Actual196NongrowthAdjacency.OuterElevenFiveNineEighthSecondSupport"&&target.endpoints.length===1&&target.endpoints[0]===target.module+".actual196_0001000_eleven_five_nine_eighth_second_support"&&p.new_target_first_native===true);
ck("genuine actual source review identity",hash(body("source_reviews/SECOND_INDEPENDENT_SOURCE_REVIEW.json")).sha256==="6f5f14cbb5e3ff473c566cc053cfd872535956ce830422581c29192b0cf57778"&&hash(body("source_reviews/SECOND_INDEPENDENT_SOURCE_REVIEW.json")).bytes===44102&&body("source_reviews/SECOND_INDEPENDENT_SOURCE_REVIEW.json")===body("current_source/INDEPENDENT_SOURCE_REVIEW.json")&&sr.schema===1&&sr.status==="PASS_UNCOMPILED"&&sr.candidate.commit==="44aaefd15948d51d9c3b4c30b03512659eb77d45"&&meta.parent_commit.sha==="d6cb00c9663237c5fdee918d821c36364d98a823");
ck("source review genuine369 scope/status fields",same(sr.exact_source_scope,{new_modules:1,endpoints:1})&&sr.module===target.module&&sr.endpoint===target.endpoints[0]&&sr.original_binders===19&&sr.original_premises===16&&sr.static_verification.check_count===369&&sr.static_verification.passed===369&&sr.static_verification.failed===0&&sr.static_verification.literal_triples===61&&sr.static_verification.current_complete_remote_bodies===17&&sr.static_verification.prior395_complete_remote_bodies===18&&sr.static_verification.retained_cc566_complete_bodies_reverified===102&&sr.static_verification.stored_rows_not_rerun===304);
ck("ordinary null state not false/current acceptance",sr.native_acceptance===null&&sr.current_compiled_object===null&&sr.current_axioms===null&&code.includes('source_review["native_acceptance"] is None'));
ck("genuine source execution boundaries",["Lean","official_checker","controller","project_helper","model_or_census","provider_original_acquisition","artifact_acquisition","ref_mutation"].every(k=>sr.execution_counts[k]===0)&&sr.execution_counts.own_data_checker===1);
ck("complete real companion binding",hash(body("source_reviews/SECOND_INDEPENDENT_BINDINGS.json")).sha256==="2a01c032f4becd5f0270ae39810ee1d7788d0f41a6359ead6709e133c585d457"&&hash(body("source_reviews/SECOND_INDEPENDENT_BINDINGS.json")).bytes===532585&&body("source_reviews/SECOND_INDEPENDENT_BINDINGS.json")===body("current_source/INDEPENDENT_BINDINGS.json")&&sb.schema===1&&sb.status==="PASS_SOURCE_DATA_BINDINGS_UNCOMPILED"&&sb.candidate.commit===sr.candidate.commit);
ck("genuine data-result actual schema",checked.schema===1&&checked.status==="PASS"&&checked.check_count===369&&checked.passed===369&&checked.failed===0&&checked.facts.current_files===17&&checked.facts.prior18_full_bodies===18&&checked.facts.retained_prior102_full_bodies===102&&checked.facts.original_binders===19&&checked.facts.original_premises===16&&checked.facts.literal_triples===61&&checked.facts.stored_assignments_not_rerun===304&&checked.execution_boundary.data_only);
for(const k of ["proof_execution","model_evaluation","controller_execution","project_helper_execution","official_checker_execution","original_provider_acquisition","ref_mutation"])ck("prior review zero execution "+k,checked.execution_boundary[k]===0);
for(const role of ["complete_data_inputs","data_checker","data_result"]){const r=sb[role],n="current_source/"+r.file,h=hash(body(n));ck("whole genuine source-review evidence "+role,h.sha256===r.sha256&&h.bytes===r.bytes&&h.git_blob_sha1===r.git_blob_sha1&&p.files[n]===r.sha256);}
const srcTree=new Map(sb.current_actual_tree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
ck("actual17 source tree and exact map",srcTree.size===17&&keys(sb.current_complete_bodies).length===17&&sb.current_actual_tree.sha==="ff925061e8988e98e357880cdba56c547f6a2d9b"&&!sb.current_actual_tree.truncated&&sets([...srcTree.keys()],keys(sb.current_complete_bodies)));
for(const [path,r]of Object.entries(sb.current_complete_bodies)){const a=srcTree.get(path),h=hash(body("current_source/"+path));ck("complete current source authority "+path,a.mode==="100644"&&a.sha===r.git_blob_sha1&&a.size===r.bytes&&h.git_blob_sha1===r.git_blob_sha1&&h.sha256===r.sha256&&h.bytes===r.bytes&&p.files["current_source/"+path]===r.sha256);}
const source=body(target.source_file),audit=body(target.audit_file),endpoint=target.endpoints[0];
ck("selected source and audit exact review",hash(source).bytes===19658&&hash(source).sha256===target.source_sha256&&target.source_sha256===sr.source.sha256&&hash(audit).bytes===5431&&hash(audit).sha256===target.audit_sha256&&target.audit_sha256===sr.audit.sha256&&source===body("current_source/draft/OuterElevenFiveNineEighthSecondSupport.lean.txt")&&audit===body("current_source/draft/FullTypeAudit.lean.txt"));
const imp=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),seventh="P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport";
ck("acceptedSeventh only source import",same(imp(source),[seventh])&&same(imp(source),target.source_imports)&&same(imp(audit),[target.module])&&same(target.audit_imports,[target.module]));

return {checks,complete,inherited};
}
