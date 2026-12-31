const checks=[];
function need(ok,label){checks.push({label,pass:!!ok});if(!ok)throw Error(label);}
const ids=["1327ef3e8b4cc5ac5d819fa6e14b07e9453ef426","37239c18765a85da2eb727cc9ef0b198fb547649","7085d7108951f1b022a6a64a6be938ccfd2dd8c9","8800ffd96fb570b3addb6c6d9746038dee72eaf6","f10b6ea4a8d9940734636ddf8b802f1644a74944"];
const old=I.original_activation,now=I.selected_activation;
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
need(now.base_commit==="aa90f5103c61656d9c9c4be1977aa71f6ea50ec0","exact current tip is reviewed base");
need(equal(now.parents,[now.base_commit])&&now.event_before===now.base_commit,"soleparent and normal forward event match");
need(now.mode==="maintenance_only"&&now.independent_control_review.status==="PENDING","unactivated candidate is review-gated");
for(const k of ["schema","repository","ref","packet","workflow","unknown_prior_runs_untouched","unchanged_policy_files","reviewed_generated_outputs"])
 need(equal(now[k],old[k]),"unchanged activation field "+k);
need(Object.keys(old.reviewed_files).length===57&&Object.keys(now.reviewed_files).length===62,"57 original plus exactly five");
for(const [path,pin]of Object.entries(old.reviewed_files))need(equal(now.reviewed_files[path],pin),"whole inherited mode/blob/size/SHA unchanged "+path);
need(Object.keys(I.bodies).length===5,"exact five retrieved raw bodies");
let bytes=0;
for(const sha of ids){
 const raw=I.bodies[sha],pin=H.pin(raw),path=now.packet+"/history/maintenance-blobs/"+sha+".txt";
 need(pin.git_blob===sha,"raw original Git identity "+sha);
 need(equal(now.reviewed_files[path],{mode:"100644",...pin}),"selected descriptor matches whole bytes "+sha);
 const leaf=I.actual_leaf_tree.tree.find(x=>x.path===sha+".txt");
 need(leaf&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===sha&&leaf.size===pin.bytes,"actual regular tree leaf "+sha);
 const delta=now.delta.find(x=>x.path===path);
 need(delta&&delta.old===null&&equal(delta.new,{mode:"100644",git_blob:sha}),"add-only exact delta "+sha);
 const actual=I.actual_compare.files.find(x=>x.filename===path);
 need(actual&&actual.sha===sha&&actual.status==="added"&&actual.deletions===0,"actual compare is exact addition "+sha);
 need(I.failed_command_log.includes("'"+sha+"'"),"original failed command names blob "+sha);
 need(!path.endsWith(".lean")&&!path.endsWith(".md"),"archive remains outside active Lean/document scan "+sha);
 bytes+=pin.bytes;
}
need(bytes===22853,"bounded five raw payload bytes");
need(now.delta.length===5&&I.actual_compare.files.length===5&&!I.actual_leaf_tree.truncated,"entire five-file delta and complete leaf tree");
need(I.actual_compare.status==="ahead"&&I.actual_compare.ahead_by===1&&I.actual_compare.behind_by===0,"normal one-commit successor");
need(I.selected_commit.tree.sha==="250115f118be146769a71da5d498bb70ec951c32","actual selected tree");
need(I.selected_commit.parents.length===1&&I.selected_commit.parents[0].sha===now.base_commit,"actual soleparent");
need(I.selected_commit.message.includes("Terminal-CI-Manifest: "+H.pin(JSON.stringify(now,null,2)+"\n").git_blob),"acyclic exact manifest trailer");
need(I.original_run.id===52742683429&&I.original_run.head_sha===now.base_commit&&I.original_run.run_attempt===1&&I.original_run.conclusion==="failure","original completed failed run retained");
need(I.original_result.status==="FAILED_MAINTENANCE"&&I.original_result.native_actions===0&&I.original_result.generated_changes.length===0,"original maintenance result, no generated/native credit");
need(I.original_jobs.jobs.find(x=>x.name==="native").conclusion==="skipped","native was actually skipped");
const last=I.original_result.commands.at(-1);
need(last.label==="evidence-refs"&&last.returncode===2,"actual failed helper and exit");
need(H.pin(I.failed_command_log).bytes===last.log.bytes&&H.pin(I.failed_command_log).sha256===last.log.sha256,"whole failed-command log matches original receipt");
need(I.failed_command_log.includes("fatal: bad revision '8800ffd96fb570b3addb6c6d9746038dee72eaf6'"),"actual raw-blob revision failure retained");
for(const [name,body]of [["guard.py",I.guard],["maintenance.py",I.maintenance],["workflow.yml.txt",I.workflow]])
 need(H.pin(body).git_blob===old.reviewed_files[old.packet+"/"+name].git_blob,"whole unchanged execution body "+name);
need(H.pin(I.workflow).git_blob===old.reviewed_files[old.workflow].git_blob,"actual workflow identical");
const maint=I.workflow.split("\n  native:")[0];
need(maint.includes("fetch-depth: 1")&&!maint.includes("sparse-checkout"),"original maintenance full shallow checkout retained");
need(I.maintenance.includes('"tools/prepare_git_evidence_refs.py", "--repo", ".", "--fetch-missing"'),"mandatory evidence preparer still executed");
need(H.pin(I.original_prepare_evidence).git_blob==="639eaa62f8f36e69f54d3a9647016d6da643f07a","original mandatory preparer unchanged");
need(H.pin(I.original_prepare_relocated).git_blob==="f7713d64c01f77fbb71c6e06fc5126e762dea1a9","original relocated helper retained");
need(I.original_prepare_relocated.includes("missing_blobs")&&I.original_prepare_relocated.includes('fetch(root, "origin", *missing_blobs[i:i + 128])'),"measured original helper condition retained");
need(I.guard.includes('event["before"] == activation["event_before"]')&&I.guard.includes('parents = [x[7:].decode("ascii")')&&I.guard.includes('activation["base_commit"], "HEAD"'),"exact normal-forward parent, event and whole-delta guards retained");
return {schema:"p196.terminal.five-existing-blobs-author-check.v1",status:"PASS_DATA_ONLY_SUCCESSOR_NATIVE_NOT_INVOKED",passed:checks.length,failed:0,checks,native_actions:0,python_executions:0,ref_mutations:0,qualifications:["This is an executed JavaScript identity/delta check, not Python or Lean execution.","All mandatory maintenance and native controls remain unchanged. The next run must actually pass maintenance before native readiness.","Original failed run and original three-target source scope remain preserved."]};
