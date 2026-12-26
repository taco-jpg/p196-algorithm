"use strict";
// Pure DATA-only current collector preparation verifier; no network, Python or project invocation.

function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const a=Array.from(b),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)a.push((lo>>>(i*8))&255);return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}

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
function verifyR2Preparation(input){
 const checks=[],ck=(name,passed)=>{checks.push({check:name,passed:!!passed});};
 const B=input.bodies,rows=input.rows,cfg=input.config,J=p=>JSON.parse(B[p]);
 const canonical=v=>JSON.stringify((function f(x){if(Array.isArray(x))return x.map(f);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,f(x[k])]));return x;})(v));
 const eq=(a,b)=>canonical(a)===canonical(b),code=B["collect_original.py"],wf=B["WORKFLOW.yml"],old=B["prior/r1_design/collect_original.py"],oldwf=B["prior/r1_design/WORKFLOW.yml"],delta=J("SOURCE_AND_WORKFLOW_DELTA.json");
 for(const [kind,a,z]of [["source",old,code],["workflow",oldwf,wf]]){
  let x=a;for(const g of delta[kind+"_groups"]){ck(kind+" forward count "+g.label,x.split(g.before).length-1===g.occurrences);x=x.split(g.before).join(g.after);}
  ck(kind+" exact full forward",x===z);
  for(const g of [...delta[kind+"_groups"]].reverse()){ck(kind+" inverse count "+g.label,x.split(g.after).length-1===g.occurrences);x=x.split(g.after).join(g.before);}ck(kind+" exact full inverse",x===a);
  ck(kind+" current full pin",eq(pins(z),delta.current[kind]));ck(kind+" baseline full pin",eq(pins(a),delta.baseline[kind]));
 }
 ck("40 source and2 workflow groups",delta.source_groups.length===40&&delta.workflow_groups.length===2);
 const span=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)));
 for(const [n,a,b]of [
 ["integrity JSON and safe paths","def check(","class NoRedirect"],
 ["network allowlists and one-artifact latch","class NoRedirect","def preflight("],
 ["ZIP validation and runtime guard","def archive_inventory(","def projection_from_saved_root_log("],
 ["raw chunk and full blob readback","class DetachedPublisher","    def finish("],
 ["whole DATA publication","def publish_custody(","def main("]])ck("unchanged implementation "+n,span(code,a,b)===span(old,a,b));
 ck("detached tree publication only message changes",span(code,"    def finish(","def publish_custody(")===span(old,"    def finish(","def publish_custody(").replace("preserve exact failed Eleventh43 R1 original 51908317653","preserve exact successful Eleventh43 R2 original 51916256586"));
 ck("main failure preservation only current status marker changes",code.slice(code.indexOf("def main("))===old.slice(old.indexOf("def main(")).replaceAll("PASS_ORIGINAL_FAILED_RUN_ARCHIVE_CUSTODY_DATA_ONLY","PASS_ORIGINAL_SUCCESSFUL_RUN_ARCHIVE_CUSTODY_DATA_ONLY").replace("P196_ELEVENTH43_R1_DATA_CUSTODY_JSON=","P196_ELEVENTH43_R2_DATA_CUSTODY_JSON="));
 ck("disabled current schema",cfg.enabled===false&&cfg.schema==="p196-eleventh43-r2-original-data-collector-v1");
 ck("exact unique routes",cfg.proposed_branch==="research/f86-eleventh43-retry2-original-data-20261225"&&cfg.workflow===".github/workflows/research-f86-eleventh43-retry2-original-data-20261225.yml"&&cfg.packet_root==="research/checkpoints/f86-eleventh43-retry2-original-collector-design-20261225");
 ck("no new original or proof execution in preparation",input.original_calls===0&&input.native_calls===0&&input.Python_AST===false&&input.collector_executed===false);
 ck("one artifact zero log and retries",eq(cfg.acquisition,{artifact_endpoint_invocations:1,automatic_retries:0,job_log_requests:0,proof_execution:0,archived_code_execution:false}));
 ck("root spent log counter",eq(cfg.root_counters,{new_artifact_requests_before_collector:0,new_joblog_requests_before_collector:1,new_joblog_requests_by_collector:0}));
 ck("unchanged bounds",eq(cfg.bounds,J("prior/r1_design/INPUTS.json").bounds));
 ck("two old spent originals forbidden",eq(cfg.prior_originals,[{run_id:51902583816,job_id:160469256939,artifact_requests_already_spent:1,joblog_requests_already_spent:1,forbidden:true},{run_id:51908317653,job_id:160487508690,artifact_requests_already_spent:1,joblog_requests_already_spent:1,forbidden:true}]));
 const target=J("TARGET_BINDINGS.json"),runMeta=J("authority/ROOT_ACTUAL_RUN.json"),jobs=J("authority/ROOT_ACTUAL_JOBS.json"),arts=J("authority/ROOT_ARTIFACT_METADATA.json"),job=jobs.jobs[0],art=arts.artifacts[0];
 ck("actual new native identities",cfg.original.run_id===51916256586&&cfg.original.job_id===160512746735&&cfg.original.artifact_id===17899850844&&cfg.original.head==="c0eb07ac3de13e0832eaa9f5e7927c053346be78"&&cfg.original.attempt===1&&cfg.original.workflow_id===468902016);
 ck("exact current job wrapper",eq(Object.keys(jobs).sort(),["jobs","total_count"])&&jobs.total_count===1&&jobs.jobs.length===1);
 ck("exact current artifact wrapper",eq(Object.keys(arts),["artifacts"])&&arts.artifacts.length===1);
 ck("saved original run success",runMeta.id===cfg.original.run_id&&runMeta.head_sha===cfg.original.head&&runMeta.head_branch===cfg.original.branch&&runMeta.run_attempt===1&&runMeta.status==="completed"&&runMeta.conclusion==="success"&&runMeta.workflow_id===cfg.original.workflow_id);
 ck("saved original job success",job.id===cfg.original.job_id&&job.run_id===cfg.original.run_id&&job.head_sha===cfg.original.head&&job.head_branch===cfg.original.branch&&job.run_attempt===1&&job.status==="completed"&&job.conclusion==="success");
 ck("all nine original workflow stages complete",job.steps.length===9&&new Set(job.steps.map(s=>s.number)).size===9&&job.steps.every(s=>s.status==="completed"&&s.conclusion==="success"));
 ck("exact saved original artifact",art.id===cfg.original.artifact_id&&art.name===cfg.original.artifact_name&&art.size_in_bytes===cfg.original.outer.bytes&&art.digest==="sha256:"+cfg.original.outer.sha256&&art.workflow_run.id===cfg.original.run_id&&art.workflow_run.head_sha===cfg.original.head&&art.expired===false);
 for(const [kind,s]of Object.entries(cfg.original.terminal_metadata_files))ck("complete original metadata binding "+kind,rows[s.file].bytes===s.bytes&&rows[s.file].sha256===s.sha256&&rows[s.file].git_blob_sha1===s.git_blob_sha1);
 ck("exact outer archive pin",eq(cfg.original.outer,{bytes:17280289,sha256:"838c319cee52ba0ef89a82196c5ab01d25c89e4e8e8d9d95d6d4170df822ea24"}));
 ck("exact inner archive pin",eq(cfg.original.inner_expected,{bytes:17631486,sha256:"9c68bc086fd54632d19c5f84a4149c5f8f68691aa4a8d3632ce7fc576f5857db"}));
 ck("complete spent original log",rows["authority/ROOT_ORIGINAL_JOB_LOG.txt"].bytes===4386553&&rows["authority/ROOT_ORIGINAL_JOB_LOG.txt"].sha256==="701911f9881b8fa0e3a01e0130e77ed845f3e66f2a2758dbfa12ca1536e833bb"&&cfg.original.root_joblog.requests_already_spent===1&&cfg.original.root_joblog.collector_requests===0);
 const projection=J("SAVED_CONSOLE_DATA_CHECKS.json");
 ck("all318 recovered saved-console checks passed",projection.all_pass===true&&projection.check_count===318&&projection.checks.length===318&&projection.checks.every(c=>c.passed)&&projection.original_endpoint_calls===0);
 ck("nine successful selected originals no missing",projection.rows.length===9&&projection.rows.reduce((a,r)=>a+r.chunks,0)===137&&projection.completion.missing_files.length===0&&projection.completion.all_expected_members_present===true&&projection.completion.recorded_job_status==="success");
 const native=J("authority/PROJECTED_RUN.json"),exp=J("authority/PROJECTED_EXPORT.json"),np=J("authority/TARGET_ACTUAL_PINS.json"),review=J("authority/TARGET_CONTROL_REVIEW.json"),accepted=J("authority/TARGET_ACCEPTED_IMPORTS.json"),actualTree=J("authority/TARGET_ACTUAL_PACKET_TREE.json"),expected=target.expected_success,ep=target.endpoints;
 ck("original full17/14 and33quadruples",ep.original_binders===17&&ep.original_premises===14&&ep.literal_support.length===33);
 ck("original full declaration exact",B["authority/TARGET_SOURCE.lean.txt"].includes(ep.full_declaration+" := by"));
 ck("original full expanded audit exact",B["authority/TARGET_AUDIT.lean.txt"].includes(ep.audit_literal_type)&&pins(ep.literal_type).sha256===ep.literal_type_sha256&&pins(ep.audit_literal_type).sha256===ep.audit_literal_type_sha256);
 ck("original source and audit current",rows["authority/TARGET_SOURCE.lean.txt"].bytes===target.target.source_bytes&&rows["authority/TARGET_SOURCE.lean.txt"].sha256===target.target.source_sha256&&rows["authority/TARGET_AUDIT.lean.txt"].bytes===target.target.audit_bytes&&rows["authority/TARGET_AUDIT.lean.txt"].sha256===target.target.audit_sha256);
 ck("original enabled exact scope and limits",np.enabled===true&&eq(np.new_scope,{accepted_inputs:43,new_modules:1,new_endpoints:1,native_stages:3})&&eq(np.new_scope,target.scope)&&eq(np.limits,target.limits)&&eq(np.runtime,target.runtime)&&eq(np.targets,[target.target]));
 ck("exact original native success",native.status==="passed"&&native.source_commit===cfg.original.head&&native.native_processes_started===3&&native.native_launch_attempts===3&&eq(native.scope,target.scope)&&native.pins_sha256===rows["authority/TARGET_ACTUAL_PINS.json"].sha256&&native.pins_sha256===target.pins_sha256);
 ck("old proofs and canonical actions absent",["old_source_compilations","old_replays","canonical_key_updates","version_probes"].every(k=>native[k]===0)&&native.canonical_activation===false);
 ck("successful original target exact",eq(native.targets,[expected.target_record])&&native.targets[0].status==="passed"&&native.targets[0].source_sha256===target.target.source_sha256&&native.targets[0].audit_sha256===target.target.audit_sha256&&native.targets[0].object_sha256===expected.object.sha256&&native.targets[0].trace_sha256===null&&native.targets[0].canonical_replay_key===null);
 ck("standard3 axioms only",eq(expected.allowed_axioms,["propext","Classical.choice","Quot.sound"])&&eq(native.targets[0].endpoint_axioms,{[ep.endpoint]:expected.allowed_axioms}));
 ck("three original stage order",eq(native.stages.map(s=>s.stage),["compile","official_replay","imported_audit"]));
 for(let i=0;i<3;i++){
  const s=native.stages[i],g=s.postcheck,rt=g.runtime,p={compile:"authority/PROJECTED_COMPILE.log",official_replay:"authority/PROJECTED_REPLAY.log",imported_audit:"authority/PROJECTED_AUDIT.log"}[s.stage];
  ck("exact original successful stage "+s.stage,s.returncode===0&&s.status==="passed"&&s.seconds>0&&eq(Object.fromEntries(Object.entries(s).filter(([k])=>k!=="postcheck")),expected.stages[i]));
  ck("same object original stage "+s.stage,eq(g.new_object_hashes,{[target.target.module.replaceAll(".","/")+".olean"]:expected.object.sha256}));
  ck("full original log "+s.stage,rows[p].sha256===s.log_sha256&&rows[p].sha256===expected.logs[s.stage].sha256&&rows[p].bytes===expected.logs[s.stage].bytes);
  ck("original43 guard "+s.stage,g.status==="passed"&&g.accepted_import_count===43&&g.actual_link_count===43&&eq(g.restored_objects,{status:"passed",count:43})&&eq(g.failures,[])&&eq(g.mode_failures,[]));
  ck("original5151 runtime guard "+s.stage,rt.status==="passed"&&rt.manifest_sha256===target.runtime.inventory.sha256&&rt.declared_records===5145&&rt.actual_entries===5151&&rt.declared_regular_files===4672&&rt.expected_records_sha256===rt.actual_records_sha256&&rt.actual_records_sha256==="8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"&&eq(rt.missing,[])&&eq(rt.extra,[])&&eq(rt.changed,[]));
 }
 ck("empty replay actually exists",Object.prototype.hasOwnProperty.call(B,"authority/PROJECTED_REPLAY.log")&&B["authority/PROJECTED_REPLAY.log"]==="");
 ck("latest guard exact",eq(native.latest_postcheck,native.stages[2].postcheck));
 ck("new object whole exact",expected.object.bytes===2818176&&expected.object.sha256==="1d977dd0906bbb2c2635ebfed096ce875222b129c3bc331bd9b5abc369d8b55a"&&expected.object.git_blob_sha1==="79074d2332667e534c8d45304dbb251188c78acc"&&expected.object.original_zip_mode===420);
 ck("43 original source graph plus1 new",eq(native.source_graph,Object.fromEntries([...accepted.imports.map(r=>[r.module,r.imports]),[target.target.module,target.target.source_imports]])));
 ck("unchanged original43 full manifest",B["authority/TARGET_ACCEPTED_IMPORTS.json"]===B["prior/r1_design/authority/TARGET_ACCEPTED_IMPORTS.json"]);
 ck("unknowns stay unknown",native.original_compiler_binary_sha256===null&&native.original_full_std_inventory===null&&native.original_unknown_runtime_fields_preserved===true);
 for(const r of accepted.imports){const rel=r.module.replaceAll(".","/")+".olean";ck("old exact object link "+r.module,native.accepted_import_snapshot[rel]===r.object.sha256&&native.accepted_import_links[rel].object_sha256===r.object.sha256);}
 ck("actual original1330-tree",actualTree.truncated===false&&actualTree.sha===target.packet_tree&&target.bootstrap_files.length===1330&&treeFromFiles(target.bootstrap_files).sha===target.packet_tree);
 const act=Object.fromEntries(actualTree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 ck("actual original1330 blobs",Object.keys(act).length===1330);
 for(const r of target.bootstrap_files){const a=act[r.path],x=exp.members[target.bootstrap_prefix+r.path];
  ck("actual Git body binding "+r.path,a&&a.sha===r.git_blob_sha1&&a.size===r.bytes&&a.mode===r.mode);
  if(x)ck("actual export hash "+r.path,x.bytes===r.bytes&&x.sha256===r.sha256);
  else {const o=target.expected_omissions[0];ck("only historical omitted object "+r.path,r.path===o.packet_path&&r.bytes===o.original_provider.bytes&&r.sha256===o.original_provider.sha256&&r.git_blob_sha1===o.original_provider.git_blob&&parseInt(r.mode.slice(-3),8)===o.original_provider.original_mode);}
  if(r.path!=="gate_pins.json")ck("original operative input SHA "+r.path,np.files[r.path]===r.sha256);
 }
 ck("original export census and only new object",Object.keys(exp.members).length===1420&&Object.keys(exp.members).filter(p=>p.startsWith(target.bootstrap_prefix)).length===1329&&exp.job_status==="success"&&eq(exp.allowed_new_objects,[expected.object.path]));
 ck("original omitted provider exact",eq(exp.omitted_regular_files,[{path:target.expected_omissions[0].export_path,reason:"not_the_new_object"}]));
 const immutable=Object.fromEntries(Object.entries(np.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
 ck("genuine original1328 approval",Object.keys(immutable).length===1328&&eq(review.approved_immutable_input_sha256,immutable)&&review.status===target.control_review.status&&eq(review.approved_scope,target.scope)&&eq(review.approved_limits,target.limits));
 ck("genuine original descriptor",eq(np.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:rows["authority/TARGET_CONTROL_REVIEW.json"].sha256}));
 for(const [p,q]of [["run_gate.py","authority/TARGET_ACTUAL_CONTROLLER.py.txt"],["runtime_helpers.py","authority/TARGET_HELPER_TEXT.py.txt"]])ck("genuine original whole code "+p,review.approved_code_sha256[p]===rows[q].sha256);
 const parent=J("PARENT_TREES.json");for(const k of ["root","research","checkpoints"])ck("exact detached publication parent tree "+k,parent[k].truncated===false&&gitTreeHash(parent[k].tree)===parent[k].sha);
 ck("exact original publication parent",cfg.publication.parent_commit===target.head&&cfg.publication.parent_tree===target.tree&&parent.root.sha===target.tree&&cfg.publication.ref_updates===0&&cfg.publication.git_object_writes_only===true);
 ck("new custody prefix does not overwrite",!parent.checkpoints.tree.some(x=>x.path==="f86-eleventh43-retry2-original-archive-custody-20261225"));
 const oldCfg=J("prior/r1_design/INPUTS.json");
 for(const [p,sha]of Object.entries(oldCfg.immutable_files))ck("preserved prior40 immutable body "+p,rows["prior/r1_design/"+p].sha256===sha);
 ck("prior genuine review not current",J("prior/R1_INDEPENDENT_CONTROL_REVIEW.json").candidate.commit==="1004ac542d4b5bfc2c0262ced484e3110cf5ac21"&&J("prior/R1_ACTUAL_DATA_CUSTODY_REVIEW.json").candidate.commit==="d3b42e28e7c04072329ae0ec9ffabc9e77ce2e0a");
 const pending=J("INDEPENDENT_CONTROL_REVIEW.json");ck("current honest pending approval",pending.status==="PENDING_GENUINE_INDEPENDENT_REVIEW"&&pending.candidate===null&&pending.data_only_intake_approved===false&&pending.native_proof_execution_approved===false);
 ck("review descriptor exactly two keys",eq(Object.keys(cfg.review).sort(),["file","sha256"])&&cfg.review.sha256===rows["INDEPENDENT_CONTROL_REVIEW.json"].sha256);
 ck("current required review exact",J("CONTROL_REVIEW_REQUIREMENTS.json").required_review.status==="PASS_ELEVENTH43_R2_ORIGINAL_DATA_COLLECTOR_INACTIVE");
 ck("target binding exact",cfg.target_bindings.sha256===rows["TARGET_BINDINGS.json"].sha256);
 for(const token of ['FORBIDDEN_RUNS = (51902583816, 51908317653)','set(original[kind]) == {"total_count", "jobs"}','len(entries) == 1421','len(export["members"]) == 1420','len(actual_bootstrap) == 1329','len(immutable) == 1328','verify_successful_native_record(packet, target, files, modes)','raw == b""','b"sorryAx" not in raw','"native_acceptance": None','guard["new_object_hashes"] == {relative + ".olean": object_pin["sha256"]}','run["latest_postcheck"] == run["stages"][-1]["postcheck"]'])ck("explicit current guard "+token,code.includes(token));
 ck("no stale failed-native verifier",!code.includes("verify_failed_native_record(")&&!code.includes("PASS_ORIGINAL_FAILED_RUN_ARCHIVE_CUSTODY_DATA_ONLY"));
 ck("only current inactive route in workflow",wf.includes("branches: [research/f86-eleventh43-retry2-original-data-20261225]")&&!wf.includes("retry1-original"));
 ck("same DATA workflow permissions and bound",wf.includes("contents: write\n  actions: read")&&wf.includes("timeout-minutes: 20")&&wf.includes("cancel-in-progress: false"));
 ck("current review before collector",wf.indexOf("Authenticate the genuine inactive DATA review")<wf.indexOf("Acquire only the new original artifact once")&&wf.includes("PASS_ELEVENTH43_R2_ORIGINAL_DATA_COLLECTOR_INACTIVE")&&wf.includes('parents[1:] == [review["candidate"]["commit"]]')&&wf.includes('delta == expected'));
 ck("metadata snapshot includes all immutable bodies",Object.keys(cfg.immutable_files).length===Object.keys(B).length-1);
 for(const [p,sha]of Object.entries(cfg.immutable_files))ck("whole author snapshot body "+p,pins(B[p]).sha256===sha&&rows[p].sha256===sha);
 ck("whole archive still pending",J("AUTHORITY_READBACKS.json").whole_original_archive.startsWith("UNACQUIRED"));
 return{schema:1,status:checks.every(c=>c.passed)?"PASS_INACTIVE_R2_COLLECTOR_AUTHOR_DATA_CHECKS":"FAIL_INACTIVE_R2_COLLECTOR_AUTHOR_DATA_CHECKS",check_count:checks.length,all_pass:checks.every(c=>c.passed),checks,failed_checks:checks.filter(c=>!c.passed),qualification:"Fresh complete DATA checks after tool-store recovery. Not independent approval, Python AST parsing, collector execution, original acquisition or whole-ZIP verification. Snapshot predates this report and the final manifest/INPUTS.",execution:{original_endpoint_calls:0,collector:0,Python_AST:0,Lean:0,checker:0,helper:0,model:0,ref:0}};
}
