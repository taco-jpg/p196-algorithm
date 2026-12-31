return function checkRelay(I,H){
const checks=[];const check=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});
const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
const same=(a,b)=>canon(a)===canon(b),count=(s,q)=>s.split(q).length-1,pinEq=(s,p)=>same(H.pin(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
const A=JSON.parse(I.selected.activation),B=JSON.parse(I.current_base.activation),P=JSON.parse(I.selected.policy),O=JSON.parse(I.original.policy),R=JSON.parse(I.actual.printed_result),run=JSON.parse(I.actual.run),jobs=JSON.parse(I.actual.jobs),artifacts=JSON.parse(I.actual.artifacts),C=JSON.parse(I.commit_api),D=JSON.parse(I.compare_api);
const root="research/checkpoints/direct196-5c8c/terminal-three-ci",base="65521c1032c7b0bd1d9aafb038c76923264d5cab";
const selected=[
 ["source",root+"/artifact_relay.py","c023fa300f37f65f45fce18524389130e6742769",24922,"91952e609c1554b7ec7c2798e82c5bbb18930aa626f285fe4c9130da8626297a"],
 ["policy",root+"/ARTIFACT_RELAY_POLICY.json","38aaa4c6b6956c6c9106152d9d419e7915cff682",15963,"293ba58637290ea87ebc75a2e0e2845364224d11106b84b0ce7ddf5167fcde6c"],
 ["workflow",".github/workflows/p196-terminal-three.yml","39aa5f74b831c85f9959f178b4cf2e31bf88b0da",6809,"01a7de0b0c6228e26743fa566ab9778b1d3835005ea87b7555f64e8b553885cb"]
];
for(const [name,path,git_blob,bytes,sha256]of selected){check("selected-body:"+name,pinEq(I.selected[name],{git_blob,bytes,sha256}));check("manifest-row:"+name,pinEq(I.selected[name],A.reviewed_files[path])&&A.reviewed_files[path].mode==="100644");}
check("original-helper-pin",H.pin(I.original.source).git_blob==="84c33a433c548634207780be13365af37f62734d");
check("original-policy-pin",H.pin(I.original.policy).git_blob==="7e1ac635292952475f2494a2d736414502635ef9");
check("original-workflow-pin",H.pin(I.original.workflow).git_blob==="8b2483eb2a5c34747628ea5495cb9694e3ae0fe8");
check("current-N-manifest",H.pin(I.current_base.activation).git_blob==="fd3379e9e5007a8a223ffd828ac8434d6898ff19");
check("current-N-workflow",H.pin(I.current_base.workflow).git_blob==="6386f4cf3bc5f8104a081e8778ec6a06cd706467");
check("selected-manifest-pin",pinEq(I.selected.activation,I.candidate.manifest));
check("nine-source-replacements",I.source_changes.length===9);
let forward=I.original.source;for(let i=0;i<I.source_changes.length;i++){const[a,b]=I.source_changes[i];check("source-old-unique:"+i,count(forward,a)===1);forward=forward.replace(a,b);}
check("whole-helper-forward",forward===I.selected.source);
let inverse=I.selected.source;for(const[a,b]of[...I.source_changes].reverse())inverse=inverse.replace(b,a);check("whole-helper-inverse",inverse===I.original.source);
let wf=I.original.workflow;for(let i=0;i<I.workflow_changes.length;i++){const[a,b]=I.workflow_changes[i];check("workflow-replacement-count:"+i,count(wf,a)===[1,1,2,2,2][i]);wf=wf.split(a).join(b);}check("whole-workflow-forward",wf===I.selected.workflow);
let wi=I.selected.workflow;for(const[a,b]of[...I.workflow_changes].reverse())wi=wi.split(b).join(a);check("whole-workflow-inverse",wi===I.original.workflow);
const defs=s=>[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(x=>({name:x[1],index:x.index})).map((x,i,a)=>({name:x.name,body:s.slice(x.index,a[i+1]?.index??s.length)}));
const oldDefs=defs(I.original.source),newDefs=defs(I.selected.source);
check("helper-function-order",same(oldDefs.map(x=>x.name),newDefs.map(x=>x.name)));
for(const d of oldDefs)if(!["inputs","zip_inventory","prepare"].includes(d.name))check("literal-helper-function:"+d.name,d.body===newDefs.find(x=>x.name===d.name)?.body);
check("fixed-repository",A.repository===P.repository&&P.repository==="taco-jpg/p196-algorithm");
check("fixed-existing-ref",A.ref===P.temporary_ref&&P.temporary_ref==="refs/heads/research/direct196-terminal-three-5c8c");
check("sole-current-parent",same(A.parents,[base])&&A.base_commit===base&&A.event_before===base&&P.activation_base===base);
check("review-candidate-blocked",A.mode==="maintenance_only"&&A.independent_control_review.status==="PENDING"&&I.selected.source.includes('review.get("status") == "PASS"'));
check("commit-parent",C.sha===I.candidate.commit&&same(C.parents.map(x=>x.sha),[base]));
check("commit-tree",C.tree.sha===I.candidate.tree&&C.tree.sha==="889739aceac9b24e3d41c139d32bb4d7a486f498");
check("one-manifest-trailer",count(C.message,"Terminal-CI-Manifest: ")===1&&C.message.endsWith("Terminal-CI-Manifest: "+I.candidate.manifest.git_blob));
check("exact-three-file-compare",D.status==="ahead"&&D.ahead_by===1&&D.total_commits===1&&D.files.length===3&&same(D.files.map(x=>x.filename).sort(),selected.map(x=>x[1]).sort()));
for(const[name,path,blob]of selected){const f=D.files.find(x=>x.filename===path);check("compare-leaf:"+name,f?.sha===blob&&f?.status==="modified");const slash=path.lastIndexOf("/"),t=I.tree_readbacks.find(x=>x.path===path.slice(0,slash))?.parsed,e=t?.tree.find(x=>x.path===path.slice(slash+1));check("actual-leaf-mode:"+name,e?.mode==="100644"&&e?.type==="blob"&&e?.sha===blob);}
check("complete-tree-path-evidence",I.tree_readbacks.length===7&&I.tree_readbacks.every(x=>x.parsed.sha===x.sha&&!x.parsed.truncated));
for(const t of I.tree_readbacks)if(t.path){const slash=t.path.lastIndexOf("/"),parent=slash<0?"":t.path.slice(0,slash),name=t.path.slice(slash+1),p=I.tree_readbacks.find(x=>x.path===parent)?.parsed;check("tree-link:"+t.path,p?.tree.find(x=>x.path===name)?.sha===t.sha);}
const changed=new Set(selected.map(x=>x[1]));
check("same72-reviewed-paths",Object.keys(A.reviewed_files).length===72&&same(Object.keys(A.reviewed_files).sort(),Object.keys(B.reviewed_files).sort()));
for(const[path,row]of Object.entries(B.reviewed_files))if(!changed.has(path))check("inherited-execution-row:"+path,same(row,A.reviewed_files[path]));
for(const field of ["unchanged_policy_files","reviewed_maintenance_files","reviewed_generated_outputs"])check("literal:"+field,same(A[field],B[field]));
check("ten-six-twelve-fixed",Object.keys(A.unchanged_policy_files).length===10&&Object.keys(A.reviewed_maintenance_files).length===6&&Object.keys(A.reviewed_generated_outputs).length===12);
check("delta-old-new-exact",A.delta.length===3&&A.delta.every(x=>changed.has(x.path)&&x.old.mode==="100644"&&x.new.mode==="100644"&&x.old.git_blob===B.reviewed_files[x.path].git_blob&&x.new.git_blob===A.reviewed_files[x.path].git_blob));
const allowed=new Set(["base_commit","parents","event_before","independent_control_review","reviewed_files","delta","activation_scope","preserved_run11","original_artifact_relay"]);
for(const key of new Set([...Object.keys(A),...Object.keys(B)]))if(!allowed.has(key))check("literal-manifest-field:"+key,same(A[key],B[key]));
check("preserved-run11",A.preserved_run11!==undefined&&A.original_artifact_relay.original_run===52826040458&&!A.original_artifact_relay.new_native_authorization);
check("prior-actual-success-bound",A.original_artifact_relay.prior_proven_run===52779019395&&A.original_artifact_relay.prior_whole_custody_packet==="0f70d6db26becc9f40b314d3725d3584eab681a5");
check("original-run-metadata",run.id===52826040458&&run.head_sha===base&&run.run_attempt===1&&run.workflow_id===474274915&&run.status==="completed"&&run.conclusion==="failure");
const ar=artifacts.artifacts.find(x=>x.id===18271648914);
check("original-artifact-metadata",artifacts.total_count===1&&ar?.name===P.original.artifact_name&&ar?.workflow_run.id===run.id&&ar?.workflow_run.head_sha===base&&!ar?.expired&&ar?.size_in_bytes===59531396&&ar?.digest==="sha256:"+P.original.artifact_sha256);
check("full-original-job-log",pinEq(I.actual.full_job_log,P.original.original_job_log));
check("uploader45",I.actual.full_job_log.includes("With the provided path, there will be 45 files uploaded"));
check("printed-original-result",pinEq(I.actual.printed_result,P.original.result_pin));
check("actual-native-skipped",jobs.jobs.some(x=>x.id===163529805051&&x.conclusion==="skipped"&&x.steps.length===0));
check("actual-maintenance-failed",jobs.jobs.some(x=>x.id===163523552787&&x.conclusion==="failure"));
check("result-failure-not-promoted",R.status==="FAILED_MAINTENANCE"&&R.native_actions===0&&R.run_id==="52826040458"&&R.commit===base&&R.failure==="Required maintenance command failed: checkpoints-write"&&!R.all_required_checks_passed);
check("original32-command-logs",R.commands.length===32&&R.commands.slice(0,-1).every(x=>x.returncode===0)&&R.commands[31].returncode===1);
check("original-checkpoint-command",same(R.commands[31].argv,["python3","-B","tools/audit_checkpoints.py","--write","--check"])&&R.commands[31].log.bytes===671760&&R.commands[31].log.git_blob==="8777757378e47dea004523067930e389c8ee5866");
check("policy-counts",P.member_count===39&&P.generated_count===6&&P.generated_bytes===58696569&&P.original.observed_uploaded_files===45&&P.selected_members.length===39);
const expected={"RESULT.json":P.original.result_pin};for(const c of R.commands)expected[c.log.path]=c.log;for(const x of R.generated_changes)expected["generated/"+x.path]=x;
check("whole-selected-member-set",same(Object.keys(expected).sort(),P.selected_members.map(x=>x.path).sort())&&new Set(P.selected_members.map(x=>x.path)).size===39);
for(const x of P.selected_members){const e=expected[x.path];check("original-member:"+x.path,!!e&&["bytes","sha256","git_blob"].every(k=>x[k]===e[k]));check("safe-member:"+x.path,!x.path.startsWith("/")&&!x.path.includes("\\")&&!x.path.split("/").some(s=>!s||s==="."||s===".."));}
check("all-six-generated-literal",R.generated_changes.length===6&&R.generated_changes.every(x=>x.mode==="100644"&&!x.deleted&&P.selected_members.some(y=>y.path==="generated/"+x.path&&y.target_path===x.path&&y.mode===x.mode&&y.role==="actual_generated_file")));
check("exact-selected-byte-total",P.selected_members.reduce((a,x)=>a+x.bytes,0)===59459940);
check("exact-generated-byte-total",R.generated_changes.reduce((a,x)=>a+x.bytes,0)===58696569);
check("unchanged-limits",same(P.limits,O.limits)&&P.limits.memory_bytes===8589934592&&P.limits.cpu_count===1&&P.limits.wall_seconds===900);
check("unchanged-restrictions",same(P.restrictions,O.restrictions));
const order=P.selected_members.map(x=>x.path).sort((a,b)=>Number(a.startsWith("generated/"))-Number(b.startsWith("generated/"))||a.localeCompare(b));
check("diagnostics-before-generated",order.slice(0,33).every(x=>!x.startsWith("generated/"))&&order.slice(33).every(x=>x.startsWith("generated/"))&&order.slice(0,33).includes("logs/checkpoints-write.log"));
check("exact-diagnostic-priority-source",I.selected.source.includes('for name in sorted(expected, key=lambda name: (name.startswith("generated/"), name)):'));
check("readonly-workflow-permissions",I.selected.workflow.includes("permissions:\n  contents: read\n  actions: read\n")&&!I.selected.workflow.includes("contents: write"));
check("fixed-workflow-trigger",I.selected.workflow.includes("      - research/direct196-terminal-three-5c8c")&&!I.selected.workflow.includes("workflow_dispatch:"));
check("readonly-two-jobs",same([...I.selected.workflow.slice(I.selected.workflow.indexOf("\njobs:\n")+7).matchAll(/^  ([a-z_]+):$/gm)].map(x=>x[1]),["capture","export_original_shard"]));
check("bounded-depth-two",count(I.selected.workflow,"fetch-depth: 2")===2&&!I.selected.workflow.includes("fetch-depth: 0"));
check("no-native-maintenance-invocation",!I.selected.workflow.includes("/run_native.py")&&!I.selected.workflow.includes("/maintenance.py"));
check("same-run-artifact-binding",I.selected.workflow.includes("artifact-ids: ${{ needs.capture.outputs.artifact_id }}")&&I.selected.workflow.includes("TERMINAL_RELAY_MANIFEST_SHA256: ${{ needs.capture.outputs.manifest_sha256 }}"));
check("bounded-matrix",I.selected.workflow.includes("max-parallel: 4")&&I.selected.workflow.includes("fail-fast: false"));
check("pinned-actions",[...I.selected.workflow.matchAll(/uses: ([^\n]+)/g)].every(x=>/^actions\/(checkout|upload-artifact|download-artifact)@[0-9a-f]{40}$/.test(x[1])));
const boots=[...I.selected.workflow.matchAll(/"([a-z_]+\.py)":"([0-9a-f]{64})"/g)];
check("six-bootstrap-pins",boots.length===6);
for(let i=0;i<boots.length;i++)check("bootstrap:"+i,A.reviewed_files[root+"/"+boots[i][1]]?.sha256===boots[i][2]);
check("no-new-action-claim",I.qualifications.python_execution===false&&I.qualifications.artifact_acquisition===false&&I.qualifications.archive_extraction===false&&I.qualifications.native_actions===0&&I.qualifications.ref_mutations===0);
return{schema:"p196.run11.original-relay.author-checks.v1",status:checks.every(x=>x.pass)?"PASS_METADATA_SOURCE_REVIEW_NATIVE_AND_ACQUISITION_NOT_RUN":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,candidate:I.candidate,execution:{javascript_checks:true,python:false,artifact_acquisition:false,archive:false,native:0,provider:0,ref:0}};
};
