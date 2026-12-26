(function audit(input,H){
const checks=[];function ck(name,condition,detail){checks.push({check:name,passed:!!condition,...(detail===undefined?{}:{detail})});if(!condition)throw Error(name);}
function bytes(s){return Array.from(H.utf8(s));}
function treeSha(rows){const sorted=[...rows].sort((a,b)=>{const x=bytes(a.path+(a.type==="tree"?"/":"")),y=bytes(b.path+(b.type==="tree"?"/":""));for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]-y[i];return x.length-y.length;});let body=[];for(const r of sorted){body.push(...bytes((r.type==="tree"?"40000":r.mode)+" "+r.path),0,...r.sha.match(/../g).map(x=>parseInt(x,16)));}return H.sha1(bytes("tree "+body.length+"\0").concat(body));}
function subtree(rows){const root={};for(const r of rows){const p=r.path.split("/");let n=root;for(const c of p.slice(0,-1)){if(!n[c])n[c]={};n=n[c];}ck("unique target path "+r.path,!(p.at(-1)in n));n[p.at(-1)]={blob:r};}function walk(n){return treeSha(Object.entries(n).map(([name,x])=>x.blob?{path:name,mode:x.blob.mode,type:"blob",sha:x.blob.git_blob_sha1}:{path:name,mode:"040000",type:"tree",sha:walk(x)}));}return walk(root);}
const f=input.files,cfg=input.inputs,t=input.target;
ck("new candidate disabled",cfg.enabled===false);
ck("new artifact remains unacquired",cfg.root_counters.new_artifact_requests_before_collector===0);
ck("root joblog spent once, collector zero",cfg.root_counters.new_joblog_requests_before_collector===1&&cfg.root_counters.new_joblog_requests_by_collector===0);
ck("exact source task43/1/1/3 retained",JSON.stringify(t.scope)===JSON.stringify({accepted_inputs:43,new_modules:1,new_endpoints:1,native_stages:3}));
ck("exact original17/14/33 retained",t.endpoints.original_binders===17&&t.endpoints.original_premises===14&&t.endpoints.literal_support.length===33);
ck("declaration present in exact source",f["authority/TARGET_SOURCE.lean.txt"].includes(t.endpoints.full_declaration+" := by"));
ck("complete literal audit present",f["authority/TARGET_AUDIT.lean.txt"].includes(t.endpoints.audit_literal_type));
ck("current source pin",H.textPin(f["authority/TARGET_SOURCE.lean.txt"]).sha256===t.target.source_sha256);
ck("current audit pin",H.textPin(f["authority/TARGET_AUDIT.lean.txt"]).sha256===t.target.audit_sha256);
const rootRun=JSON.parse(f["authority/ROOT_ACTUAL_RUN.json"]),job=JSON.parse(f["authority/ROOT_ACTUAL_JOBS.json"]).jobs[0],art=JSON.parse(f["authority/ROOT_ARTIFACT_METADATA.json"]).artifacts[0];
ck("exact original run",rootRun.id===51908317653&&rootRun.head_sha===t.head&&rootRun.workflow_id===cfg.original.workflow_id&&rootRun.status==="completed"&&rootRun.conclusion==="failure");
ck("exact original job",job.id===160487508690&&job.run_id===rootRun.id&&job.conclusion==="failure");
ck("exact original artifact",art.id===17896516725&&art.workflow_run.id===rootRun.id&&art.workflow_run.head_sha===t.head&&art.size_in_bytes===13836971&&art.digest==="sha256:"+cfg.original.outer.sha256&&!art.expired);
ck("complete saved original log identity",H.textPin(f["authority/ROOT_ORIGINAL_JOB_LOG.txt"]).bytes===563158&&H.textPin(f["authority/ROOT_ORIGINAL_JOB_LOG.txt"]).sha256===cfg.original.root_joblog.sha256);
const run=JSON.parse(f["authority/PROJECTED_RUN.json"]),exp=JSON.parse(f["authority/PROJECTED_EXPORT.json"]);
ck("only one failed compile/no accepted endpoint",run.status==="failed"&&run.native_processes_started===1&&run.native_launch_attempts===1&&run.targets.length===0&&run.stages.length===1&&run.stages[0].returncode===1&&run.stages[0].stage==="compile");
ck("exact1351 export payload rows",Object.keys(exp.members).length===1351);
ck("one exact omitted historical object",exp.omitted_regular_files.length===1&&exp.omitted_regular_files[0].path===t.expected_omissions[0].export_path);
const pins=input.targetPins,actual=new Map(input.actualGit.map(r=>[r.path,r]));
for(const r of t.bootstrap_files){const g=actual.get(r.path);ck("actual target Git binding "+r.path,!!g&&g.sha===r.git_blob_sha1&&g.size===r.bytes&&g.mode===r.mode);ck("complete target pin "+r.path,r.sha256===(r.path==="gate_pins.json"?input.actualTargetPinsSha:pins.files[r.path]));}
ck("complete1264 target tree",t.bootstrap_files.length===1264&&actual.size===1264&&subtree(t.bootstrap_files)===t.packet_tree);
const cr=JSON.parse(f["authority/TARGET_CONTROL_REVIEW.json"]);const im=Object.fromEntries(Object.entries(pins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
ck("genuine root1262 original code approval",Object.keys(im).length===1262&&JSON.stringify(cr.approved_immutable_input_sha256)===JSON.stringify(im));
for(const [k,v]of Object.entries(input.parentTrees).filter(([k])=>k!=="schema"))ck("full immutable parent tree "+k,v.truncated===false&&treeSha(v.tree)===v.sha);
ck("only new custody directory proposed",!input.parentTrees.checkpoints.tree.some(r=>r.path==="f86-eleventh43-retry1-original-archive-custody-20261225"));
const code=f["collect_original.py"],workflow=f["WORKFLOW.yml"];
ck("no project subprocess or dynamic import",!/^import (subprocess|importlib|ctypes)/m.test(code)&&!/(?<![.\w])(eval|exec|compile|__import__)\s*\(/.test(code));
ck("one allowlisted original route",code.includes('"/actions/artifacts/" + str(ORIGINAL_ARTIFACT) + "/zip"'));
ck("no joblog or ref endpoint",!code.includes('"/git/refs')&&!code.includes('"/actions/jobs/" + str(ORIGINAL_JOB) + "/logs"'));
ck("exclusive acquisition attempt precedes download",code.indexOf('with latch.open("xb")')<code.indexOf('url = API + "/actions/artifacts/"'));
ck("no automatic original retry",cfg.acquisition.automatic_retries===0&&cfg.acquisition.artifact_endpoint_invocations===1);
ck("prior templates remain data text",!workflow.includes("read.py")&&!workflow.includes("verify_original_archive.py"));
ck("publication POST allowlist",code.includes('path in ("/git/blobs", "/git/trees", "/git/commits")'));
ck("root sole original target",cfg.original.head===t.head&&cfg.original.run_id!==51902583816&&cfg.prior_originals[0].forbidden===true);
ck("current root branch exact",cfg.original.branch===t.branch);
ck("pending approval honest",JSON.parse(f["INDEPENDENT_CONTROL_REVIEW.json"]).independent_approval===false);
for(const [name,text]of Object.entries(f)){ck("full UTF8 authored/retained body "+name,typeof text==="string");ck("safe packet path "+name,!name.startsWith("/")&&!name.split("/").some(p=>p===".."||p.toUpperCase()==="TRANSFER_PRIVATE.JSON"));}
return {schema:1,status:"AUTHOR_STATIC_DATA_CHECKS_ONLY_NOT_INDEPENDENT_APPROVAL",check_count:checks.length,passed:checks.filter(r=>r.passed).length,failed:checks.filter(r=>!r.passed),checks,execution:{collector:0,Python_AST:0,Lean:0,checker:0,controller:0,project_helper:0,model:0,provider_original:0,ref:0}};
})