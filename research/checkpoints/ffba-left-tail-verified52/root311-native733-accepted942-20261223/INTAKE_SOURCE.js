function intakeArchive733(x,H,J) {
 const checks=[], C=(name,pass)=>checks.push({name,pass:!!pass}), eq=(a,b)=>J(a)===J(b);
 const p=x.plan,r=x.result,targets=p.targets, passed=r.completed_targets;
 const e={
  "repository": "taco-jpg/p196-algorithm",
  "branch": "research/ffba-head7-current627-20261223",
  "run": 52633232533,
  "job": 162876560690,
  "candidate": "8e15d397e32fbe06f75ac23fc69b1cee705ac85b",
  "native_schema": "p196-native733-original/v1",
  "intake_schema": "p196-native733-archive-root-intake/v1",
  "prior_count": 927,
  "pair_count": 609,
  "target_count": 15,
  "success_count": 15,
  "bodies": 94,
  "audits": 94,
  "source_bytes": 182449,
  "donor_count": 1,
  "failed_exit": null,
  "plan": "97dafcbb08195064b851e6207681a537e7f8a5d4774aaf35183d3551a2e0d38d",
  "core": "488f168a3ce722c3e2d6f2602d445a7bb888a7a3d876ee78b59157fd2e4ca55b",
  "pairs": "21fd30317fba22f3e20a87373d05fd0813361c1b9f290cab35853767bc8e0a60",
  "donors": "3be5203297a4227e9826bb1c58e42d3fa1ed8a383e5d0cd00dbdb707c5caf35a",
  "manifest": "ff51723c976078026a38333607ca7a4dbd4d1997d7cc7f68ffa46a5b678cafcb",
  "workflow_blob": "59423df1ac06d3f773ffc19b653e45a2257b0d22",
  "artifact_id": 18193005151,
  "artifact_name": "p196-native733-kernel-high-three-52633232533-1",
  "artifact_bytes": 1184550572,
  "artifact_digest": "sha256:5d9ffa8a29da33fceaf9db43876544b67a35d7d6016a359423a97a8409525486",
  "recovery_run": 52638742543,
  "recovery_job": 162894945175,
  "recovery_activation": "88e130a9d87ff0caea427fd30c133ab82c837023",
  "recovery_commit": "cc45840fee382c7308eae9ce32be07708b374b74",
  "recovery_tree": "d254a1f702389a8ad8c4e9631bea98d67d66224b",
  "evidence_prefix": "research/checkpoints/ffba-left-tail-verified52/native733-evidence-recovery-record-20261223",
  "original_control_path": "research/checkpoints/ffba-left-tail-verified52/native733-kernel-high-three-frontier-20261223",
  "original_work_basename": "p196_native733_kernel_high_three",
  "recovery_index": {
    "bytes": 94870,
    "sha256": "9253f9ef8c47565a5372a78c71019c1e90ecaba196f233fea9e6876fb47a7b16",
    "git_blob": "6c4fbea99c93595048b351e4d1c28e9fdf4fab10"
  },
  "original_result": {
    "bytes": 200906,
    "sha256": "972ff333350650ad62917bb375e0cb2d052cfdc6536e762019af15db4caf6af2",
    "git_blob": "133ef66fc0cb9a081da4d85335afc84f54863e22"
  },
  "recovery_validation_blob": "033b04bf918a5702ff27bd823ed3410961fe2f14",
  "recovery_script": {
    "path": "research/checkpoints/ffba-left-tail-verified52/native733-evidence-recovery-control-20261223/recover_native733_evidence.py",
    "bytes": 47252,
    "sha256": "b7256a3bae1309426999bc79223136d5df4bab6e5f7a2ba3fbde88228f895b01",
    "git_blob": "1717d8df02c811a2c509fbfcd4062749812a5bd0"
  },
  "recovery_config": {
    "path": "research/checkpoints/ffba-left-tail-verified52/native733-evidence-recovery-control-20261223/RECOVERY_CONFIG.json",
    "bytes": 15200,
    "sha256": "6700dc64ec0cfd9be9364f46804ab7959481b4d7dd3ac1e4daf5cef1c059e4a9",
    "git_blob": "ac459608aee0a16cf662775a224421d57d72c740"
  },
  "recovery_workflow": {
    "path": ".github/workflows/ffba-native733-evidence-recovery.yml",
    "bytes": 1659,
    "sha256": "1e6b0ba88d2ce2897f2627e3474e6671c071550dbf296fa4637cdea42054f698",
    "git_blob": "17232d6fd7105a539d9b76ff9837b72a7895f23b"
  }
};
 const complete=e.success_count===e.target_count,attempted=e.success_count+(complete?0:1);
 const need=(pass,label)=>{if(!pass)throw new Error("Native733 archive input: "+label);};
 const own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const object=o=>o!==null&&typeof o==="object"&&!Array.isArray(o);
 const relative=s=>typeof s==="string"&&s.length>0&&!s.startsWith("/")&&!s.includes("\\")&&!s.includes("\0")&&s.split("/").every(z=>z!==""&&z!=="."&&z!=="..");
 const absolute=s=>typeof s==="string"&&s.startsWith("/")&&relative(s.slice(1));
 const identity=v=>object(v)&&Number.isSafeInteger(v.bytes)&&v.bytes>=0&&/^[a-f0-9]{64}$/.test(v.sha256)&&/^[a-f0-9]{40}$/.test(v.git_blob);
 need(object(x.recovery_files),"complete recovery_files map required");
 const rf=x.recovery_files,fileIds=Object.create(null),descriptors=Object.create(null);
 for(const [path,raw] of Object.entries(rf)){need(relative(path)&&typeof raw==="string","canonical exact UTF-8 file");}
 const file=path=>{need(own(rf,path),"missing "+path);return rf[path];};
 const fid=path=>fileIds[path]||(fileIds[path]=H.id(file(path)));
 const json=path=>JSON.parse(file(path));
 const index=json("RECOVERY_INDEX.json");
 need(object(index)&&Array.isArray(index.files),"recovery index shape");
 C("exact recovered index bytes",eq(fid("RECOVERY_INDEX.json"),e.recovery_index));
 const indexedPaths=index.files.map(v=>v.path);
 need(indexedPaths.every(relative)&&new Set(indexedPaths).size===indexedPaths.length&&!indexedPaths.includes("RECOVERY_INDEX.json"),"unique index destinations");
 C("complete published file map",eq(Object.keys(rf).sort(),indexedPaths.concat(["RECOVERY_INDEX.json"]).sort()));
 for(const v of index.files){
  need(identity(v)&&object(v.origin),"indexed identity and origin "+v.path);
  descriptors[v.path]=v;
  C("exact recovered file "+v.path,eq(fid(v.path),{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob}));
 }
 const originalIdentity={repository:e.repository,candidate:e.candidate,path:e.original_control_path,run_id:e.run,job_id:e.job,artifact_id:e.artifact_id,artifact_bytes:e.artifact_bytes,artifact_sha256:e.artifact_digest.slice(7)};
 C("recovery index original scope",index.schema==="p196-native733-original-artifact-recovery-index/v1"&&index.status==="RECOVERED_ORIGINAL_DATA_READY_FOR_ROOT_REVIEW"&&index.validation_status==="PASS_ORIGINAL_BYTE_BINDINGS"&&eq(index.original,originalIdentity));
 C("recovery index activation scope",index.activation_head===e.recovery_activation&&index.recovery_run_id===e.recovery_run&&index.recovery_run_attempt===1&&index.evidence_path===e.evidence_prefix);
 C("recovery index exact record paths",index.original_result_file==="original/work/evidence/original_result.json"&&index.original_receipts_prefix==="original/verification"&&index.all_zip_members_file==="ZIP_MEMBERS.json"&&index.validation_file==="ORIGINAL_VALIDATION.json");
 C("recovery index no execution",eq(index.no_execution,{recovered_code:0,compiler:0,kernel_replay:0,accepted_rebuild:0,intake:0,admission:0})&&eq(index.original_resources_unchanged,p.resources));
 C("recovery index publication boundary",eq(index.publication,{atomic_expected_head:e.recovery_activation,single_owned_branch:e.branch,files_added_only_under:e.evidence_prefix,no_default_branch_or_global_changes:true,post_mutation_response_and_full_readback_are_outside_this_commit:true}));
 need(object(x.recovery_run)&&object(x.recovery_job)&&object(x.recovery_publication),"actual recovery run/job/publication metadata");
 C("actual recovery first run",x.recovery_run.id===e.recovery_run&&x.recovery_run.head_sha===e.recovery_activation&&x.recovery_run.head_branch===e.branch&&x.recovery_run.event==="push"&&x.recovery_run.run_attempt===1&&x.recovery_run.status==="completed"&&x.recovery_run.conclusion==="success");
 C("actual recovery terminal job",x.recovery_job.id===e.recovery_job&&x.recovery_job.run_id===e.recovery_run&&x.recovery_job.name==="recover_original"&&x.recovery_job.status==="completed"&&x.recovery_job.conclusion==="success");
 C("actual recovery publication commit",eq(x.recovery_publication,{commit:e.recovery_commit,tree:e.recovery_tree,parents:[e.recovery_activation]}));
 const manifest=json("ZIP_MEMBERS.json");
 need(object(manifest)&&Array.isArray(manifest.entries),"complete original member manifest");
 C("single exact original ZIP",manifest.schema==="p196-native733-original-zip-members/v1"&&eq(manifest.archive,{id:e.artifact_id,bytes:e.artifact_bytes,sha256:e.artifact_digest.slice(7)}));
 need(typeof manifest.work_prefix==="string"&&manifest.work_prefix.endsWith("/")&&relative(manifest.work_prefix.slice(0,-1))&&manifest.work_prefix.endsWith(e.original_work_basename+"/"),"original ZIP work prefix");
 need(typeof manifest.control_prefix==="string"&&manifest.control_prefix.endsWith("/")&&relative(manifest.control_prefix.slice(0,-1))&&(manifest.control_prefix===e.original_control_path+"/"||manifest.control_prefix.endsWith("/"+e.original_control_path+"/")),"original ZIP control prefix");
 const members=Object.create(null);
 let totalMemberBytes=0;
 for(const m of manifest.entries){
  need(object(m)&&typeof m.directory==="boolean"&&typeof m.member==="string","member record");
  need(relative(m.directory&&m.member.endsWith("/")?m.member.slice(0,-1):m.member)&&!own(members,m.member),"unique canonical ZIP member");
  need(Number.isSafeInteger(m.bytes)&&m.bytes>=0&&Number.isSafeInteger(m.compressed_bytes)&&m.compressed_bytes>=0,"member byte counts");
  need(m.directory||/^[a-f0-9]{64}$/.test(m.sha256),"regular member digest");
  members[m.member]=m;totalMemberBytes+=m.bytes;
 }
 C("complete bounded original ZIP directory",manifest.entries.length<=20000&&Number.isSafeInteger(totalMemberBytes)&&totalMemberBytes===manifest.uncompressed_bytes&&totalMemberBytes<=4738202288);
 const member=name=>{need(own(members,name)&&members[name].directory===false,"missing regular member "+name);return members[name];};
 const pair=v=>({bytes:v.bytes,sha256:v.sha256});
 const originalFile=(path,name)=>{
  const d=descriptors[path],m=member(name);need(d!==undefined,"missing indexed original member "+path);
  C("ZIP member binding "+path,d.origin.kind==="exact_original_zip_member"&&d.origin.member===name&&eq(pair(d.origin),pair(m))&&eq(pair(fid(path)),pair(m)));
  return file(path);
 };
 for(const v of index.files){
  if(v.origin.kind==="exact_original_zip_member")originalFile(v.path,v.origin.member);
  else need(["previously_pinned_source_authority","read_only_github_metadata","recovery_generated_record"].includes(v.origin.kind),"unknown evidence origin");
 }
 const resultPath="original/work/evidence/original_result.json";
 C("exact original result bytes",eq(fid(resultPath),e.original_result)&&eq(json(resultPath),r)&&r.schema===e.native_schema);
 originalFile(resultPath,manifest.work_prefix+"evidence/original_result.json");
 const validation=json("ORIGINAL_VALIDATION.json");
 C("exact recovery validation record",fid("ORIGINAL_VALIDATION.json").git_blob===e.recovery_validation_blob&&validation.schema==="p196-native733-recovered-original-validation/v1"&&validation.status==="PASS_ORIGINAL_BYTE_BINDINGS"&&Array.isArray(validation.checks)&&validation.checks.length>0&&validation.checks.every(v=>v.passed===true)&&eq(validation.failures,[])&&validation.root_intake_pending===true&&validation.original_result_status===r.status);
 C("no recovery proof or intake execution",["recovery_compiler_calls","recovery_kernel_replay_calls","intake_calls","admitted"].every(k=>validation[k]===0));
 const sourceBinding=json("RECOVERY_SOURCE_BINDING.json"),transport=json("RECOVERY_TRANSPORT.json");
 C("reviewed recovery source configuration workflow",sourceBinding.schema==="p196-native733-recovery-source-binding/v1"&&sourceBinding.activation_head===e.recovery_activation&&sourceBinding.repository===e.repository&&sourceBinding.owned_branch===e.branch&&eq(sourceBinding.script,e.recovery_script)&&eq(sourceBinding.configuration,e.recovery_config)&&eq(sourceBinding.workflow,e.recovery_workflow));
 C("recovery exact source publication contract",sourceBinding.original_controls_candidate===e.candidate&&sourceBinding.original_manifest.sha256===e.manifest&&sourceBinding.original_frozen_workflow.git_blob===e.workflow_blob&&eq(sourceBinding.permissions_required,{contents:"write",actions:"read"})&&eq(sourceBinding.publication,{method:"createCommitOnBranch",expectedHeadOid:e.recovery_activation,branchName:e.branch,evidence_prefix:e.evidence_prefix,deletions:[],maximum_mutation_attempts:1}));
 C("single ZIP recovery transport",transport.schema==="p196-native733-original-artifact-recovery-transport/v1"&&transport.activation_head===e.recovery_activation&&transport.original_candidate===e.candidate&&transport.original_run===e.run&&transport.original_job===e.job&&eq(transport.archive,{id:e.artifact_id,bytes:e.artifact_bytes,sha256:e.artifact_digest.slice(7),download_attempts:1,redirect_requests:1,body_requests:1,automatic_retry:false}));
 C("recovery no original console replay or admission",["original_log_endpoint_calls","original_native_reruns","compiler_calls","kernel_replay_calls","intake_calls","admitted"].every(k=>transport[k]===0)&&transport.automatic_retry===false&&transport.root_review_and_intake_required===true);
 const metadataNames=["repository","branch","run","job","artifact"];
 for(const name of metadataNames)need(descriptors["metadata/"+name+".json"].origin.kind==="read_only_github_metadata","actual metadata origin "+name);
 C("original run job artifact exact metadata bytes",eq(x.run,json("metadata/run.json"))&&eq(x.job,json("metadata/job.json"))&&eq(x.artifact,json("metadata/artifact.json")));
 const repository=json("metadata/repository.json"),branch=json("metadata/branch.json");
 C("recovery repository and owned ref",repository.full_name===e.repository&&repository.id===1417407400&&repository.default_branch!==e.branch&&branch.ref==="refs/heads/"+e.branch&&branch.object.type==="commit"&&branch.object.sha===e.recovery_activation);
 const apiRoot="/repos/"+e.repository;
 const expectedRequests=[
  [apiRoot,200],[apiRoot+"/git/ref/heads/"+e.branch,200],
  [apiRoot+"/actions/runs/"+e.run,200],[apiRoot+"/actions/jobs/"+e.job,200],
  [apiRoot+"/actions/artifacts/"+e.artifact_id,200],
  [apiRoot+"/contents/"+e.evidence_prefix+"?ref="+e.recovery_activation,404],
  [apiRoot+"/actions/artifacts/"+e.artifact_id+"/zip",302]
 ];
 need(Array.isArray(transport.requests_before_publication),"recovery request ledger");
 C("exact original recovery requests without log endpoint",transport.requests_before_publication.length===expectedRequests.length&&transport.requests_before_publication.every((q,i)=>q.method==="GET"&&q.endpoint===expectedRequests[i][0]&&q.status===expectedRequests[i][1]&&q.retry===false));
 C("metadata request exact byte identities",metadataNames.every((name,i)=>eq(transport.requests_before_publication[i].response,fid("metadata/"+name+".json"))));
 const zipRequest=transport.requests_before_publication[6];
 C("single verified archive storage response",zipRequest.exact_zip_verified===true&&typeof zipRequest.storage_host==="string"&&(zipRequest.storage_host.endsWith(".blob.core.windows.net")||zipRequest.storage_host.endsWith(".actions.githubusercontent.com")));
 const frozenPath="authority/FROZEN_NATIVE733_WORKFLOW.yml";
 C("frozen original workflow bytes",x.workflow===file(frozenPath)&&fid(frozenPath).git_blob===e.workflow_blob&&descriptors[frozenPath].origin.kind==="previously_pinned_source_authority"&&eq({bytes:descriptors[frozenPath].origin.bytes,sha256:descriptors[frozenPath].origin.sha256,git_blob:descriptors[frozenPath].origin.git_blob},fid(frozenPath)));
 const controls=json("original/controls/MANIFEST.json");
 C("complete original control map",eq(Object.keys(x.files).sort(),controls.files.map(v=>v.path).concat(["MANIFEST.json"]).sort())&&x.files["MANIFEST.json"]===originalFile("original/controls/MANIFEST.json",manifest.control_prefix+"MANIFEST.json"));
 for(const row of controls.files){
  need(relative(row.path),"frozen control relative path");
  const destination="original/controls/"+row.path+(row.path.endsWith(".py")?".txt":"");
  C("original control bytes "+row.path,x.files[row.path]===originalFile(destination,manifest.control_prefix+row.path));
 }
 const workJson=name=>JSON.parse(originalFile("original/work/evidence/"+name,manifest.work_prefix+"evidence/"+name));
 const expectedAccepted=x.pairs.map(v=>({module:v.module,source:{bytes:v.source_bytes,sha256:v.source_sha256},object:{bytes:v.object_bytes,sha256:v.object_sha256}}));
 C("accepted original before after byte inventories",eq(workJson("accepted_before.json"),expectedAccepted)&&eq(workJson("accepted_after.json"),expectedAccepted));
 for(const v of x.pairs){
  const path=manifest.work_prefix+"lean/"+v.module.replace(/\./g,"/");
  C("accepted original source object members "+v.module,eq(pair(member(path+".lean")),{bytes:v.source_bytes,sha256:v.source_sha256})&&eq(pair(member(path+".olean")),{bytes:v.object_bytes,sha256:v.object_sha256}));
 }
 const expectedSources=targets.map(v=>({module:v.module,bytes:v.source_bytes,sha256:v.source_sha256}));
 const expectedVerified=passed.map(v=>({module:v.module,source:v.verified.source,object:v.verified.object}));
 C("new source original before after inventories",eq(workJson("new_sources_before.json"),expectedSources)&&eq(workJson("new_sources_after.json"),expectedSources));
 C("verified original before after inventories",eq(workJson("verified_prefix.json"),expectedVerified)&&eq(workJson("verified_prefix_after.json"),expectedVerified));
 need(absolute(validation.original_absolute_work_root)&&validation.original_absolute_work_root.endsWith("/"+e.original_work_basename),"original absolute work root");
 const absoluteWork=validation.original_absolute_work_root;
 const workMember=path=>{need(absolute(path)&&path.startsWith(absoluteWork+"/"),"original path outside bound work root");return manifest.work_prefix+path.slice(absoluteWork.length+1);};
 const receiptBindings=[],objectBindings=[],originalLogs=[];
 const copied=workJson("copied_members.json");
 C("exact original copied-member ledger",eq(copied,workJson("original732_copied_members.json"))&&copied.length===2*e.pair_count+1&&fid("original/work/evidence/copied_members.json").sha256===r.copied_members_sha256);
 for(let i=0;i<x.pairs.length;i++)for(const [j,kind,ext] of [[0,"source",".lean"],[1,"object",".olean"]]){
  const v=x.pairs[i],q=copied[2*i+j];
  C("original selected donor member "+v.module+" "+kind,q.module===v.module&&q.kind===kind&&q.provider_id===v.provider_id&&q.bytes===v[kind+"_bytes"]&&q.sha256===v[kind+"_sha256"]&&q.member===q.archive_prefix+v[kind+"_member_suffix"]&&workMember(q.destination)===manifest.work_prefix+"lean/"+v.module.replace(/\./g,"/")+ext);
 }
 const runtimeMember=member(manifest.work_prefix+"runtime.zip"),runtimeCopy=copied[copied.length-1];
 C("original runtime ZIP member and copy",eq(pair(runtimeMember),{bytes:p.runtime.bytes,sha256:p.runtime.sha256})&&runtimeCopy.kind==="runtime"&&runtimeCopy.provider_id==="original732"&&eq(pair(runtimeCopy),pair(runtimeMember))&&runtimeCopy.member===runtimeCopy.archive_prefix+p.runtime.archive_suffix&&workMember(runtimeCopy.destination)===manifest.work_prefix+"runtime.zip");
 for(const key of ["manifest","receipt"]){
  need(absolute(p.runtime[key]),"original runtime absolute "+key);
  const suffix=p.runtime[key].slice(1),names=manifest.entries.filter(z=>!z.directory&&(z.member===suffix||z.member.endsWith("/"+suffix))).map(z=>z.member);
  need(names.length===1,"unique original runtime "+key);
  const path="original/runtime/"+suffix.split("/").pop();
  originalFile(path,names[0]);
  C("original runtime "+key+" hash",fid(path).sha256===(key==="manifest"?p.runtime.manifest_sha256:r.runtime_receipt_sha256));
 }
 C("exact terminal first run",x.run.id===e.run&&x.run.head_sha===e.candidate&&x.run.status==="completed"&&x.run.conclusion===(complete?"success":"failure")&&x.run.run_attempt===1&&x.run.event==="push");
 C("exact terminal original job",x.job.id===e.job&&x.job.status==="completed"&&x.job.conclusion===(complete?"success":"failure"));
 C("original evidence upload succeeded",x.job.steps.some(s=>s.name==="Preserve the original evidence and reusable objects"&&s.conclusion==="success"));
 C("exact current plan",H.id(x.files["PLAN.json"]).sha256===e.plan&&eq(JSON.parse(x.files["PLAN.json"]),p));
 C("exact accepted authority",H.id(x.files[p.core_file]).sha256===e.core&&eq(JSON.parse(x.files[p.core_file]),x.core)&&x.core.accepted_count===e.prior_count&&x.core.pairs.length===e.prior_count);
 C("exact selected pairs",H.id(x.files["PAIRS.json"]).sha256===e.pairs&&eq(JSON.parse(x.files["PAIRS.json"]),x.pairs)&&x.pairs.length===e.pair_count);
 C("exact donor authority",H.id(x.files["DONORS.json"]).sha256===e.donors&&eq(JSON.parse(x.files["DONORS.json"]),x.donors));
 C("exact manifest",H.id(x.files["MANIFEST.json"]).sha256===e.manifest);
 C("manifest binds all controls",JSON.parse(x.files["MANIFEST.json"]).files.every(v=>x.files[v.path]!==undefined&&eq(H.id(x.files[v.path]),{bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob})));
 C("exact activated workflow",H.id(x.workflow).git_blob===e.workflow_blob);
 C("accepted tuple identity",x.pairs.every(v=>{const a=x.core.pairs[v.ordinal-1];return a&&["module","source_sha256","object_sha256"].every(k=>a[k]===v[k])&&eq(a.imports,v.imports)}));
 const seen=new Set();let topo=true;for(const v of x.pairs){topo=topo&&!seen.has(v.module)&&v.imports.filter(z=>z.startsWith("P196.")).every(z=>seen.has(z));seen.add(v.module);}
 const coreNames=new Set(x.core.pairs.map(v=>v.module));
 for(const t of targets){topo=topo&&!seen.has(t.module)&&!coreNames.has(t.module)&&t.direct_imports.filter(z=>z.startsWith("P196.")).every(z=>seen.has(z));seen.add(t.module);}
 C("fresh target dependency order",topo);
 C("fixed source scope",targets.length===e.target_count&&p.target_count===e.target_count&&p.theorem_bodies===e.bodies&&p.public_audits===e.audits&&p.source_bytes===e.source_bytes&&eq(r.ordered_targets,targets));
 C("exact native identity",eq(r.new_job,{GITHUB_REF_NAME:p.branch,GITHUB_RUN_ATTEMPT:"1",GITHUB_RUN_ID:String(e.run),GITHUB_SHA:e.candidate}));
 C("exact completed prefix",r.verified_prefix_count===e.success_count&&passed.length===e.success_count&&passed.every((v,i)=>v.module===targets[i].module&&v.position===i+1&&v.status==="PASS_NEW_TARGET_COMPILE_REPLAY_EXACT_AUDITS"));
 C("exact builder calls in order",r.builder_calls===attempted&&eq(r.builder_targets,targets.slice(0,attempted).map(v=>v.module)));
 C("exact terminal disposition",complete ? r.status==="PASS_ORDERED_NEW_TARGETS_COMPILE_REPLAY_EXACT_AUDITS"&&r.active_target===null&&eq(r.unattempted_targets,[])&&r.error==null&&r.accepted_count_after_remote_run===e.prior_count : r.status==="FAILED_OR_INCOMPLETE_PREFIX_EVIDENCE_RETAINED"&&r.active_target.module===targets[e.success_count].module&&eq(r.unattempted_targets,targets.slice(e.success_count+1))&&r.error.type==="SystemExit");
 C("postbinding passed",r.post_bindings_passed===true&&r.accepted_inputs_unchanged===true&&r.all_new_sources_unchanged===true&&r.verified_prefix_unchanged===true&&r.controls_unchanged===true&&r.runtime_tools_and_zip_unchanged===true);
 C("no accepted rebuild replay or old evidence call",["accepted_compile_calls","accepted_replay_calls","old_intake_calls","old_original_log_calls"].every(k=>r[k]===0));
 C("no retry or remote catalog append",r.automatic_retry===false&&r.automatic_catalog_append===false&&r.root_intake_pending===true&&r.accepted_count===e.prior_count);
 C("exact copied pair/member count",r.accepted_pairs===e.pair_count&&r.selected_pairs===e.pair_count&&r.copied_members===2*e.pair_count+1&&r.selected_source_object_bytes===x.pairs.reduce((n,v)=>n+v.source_bytes+v.object_bytes,0));
 C("original control pins",r.plan_sha256===e.plan&&r.core_sha256===e.core&&r.pairs_sha256===e.pairs&&r.donors_sha256===e.donors&&r.manifest_sha256===e.manifest);
 C("each byte donor used once",r.download_calls===e.donor_count&&p.donor_order.length===e.donor_count&&eq(Object.keys(r.downloads).sort(),p.donor_order.slice().sort())&&p.donor_order.every(k=>eq(r.downloads[k].artifact,x.donors[k])&&r.downloads[k].sha256===x.donors[k].sha256&&r.downloads[k].status==="DOWNLOADED_EXACT_ZIP"));
 C("runtime installation and tools bound",r.installer_exit_code===0&&r.runtime_zip_sha256===p.runtime.sha256&&/^[a-f0-9]{64}$/.test(r.runtime_receipt_sha256)&&["lean","checker"].every(k=>r.tools_after[k].sha256===p.runtime[k+"_sha256"]));
 C("per-target limits unchanged",p.resources.rlimit_as_bytes===8589934592&&p.resources.rlimit_cpu_seconds===1200&&p.resources.subprocess_wall_timeout_seconds===1200&&p.resources.cpu_affinity_slots===1&&p.resources.lean_flag==="-j1"&&p.resources.max_heartbeats===4000000);
 C("exact original receipts collected",r.original_builder_receipts.length===attempted&&r.receipt_collection_errors.length===0&&eq(r.original_builder_receipts.map(v=>v.module),r.builder_targets));
 for(const row of r.original_builder_receipts){C("exact original receipt bytes "+row.module,H.id(x.builder_receipt_texts[row.module]).sha256===row.sha256&&eq(JSON.parse(x.builder_receipt_texts[row.module]),row.receipt));}
 for(let i=0;i<e.success_count;i++){
  const t=targets[i],v=passed[i],b=v.verified.receipt,src=x.files[t.source_file],prefix=String(i+e.prior_count+1)+" ";
  const saved=r.original_builder_receipts.find(z=>z.module===t.module);
  C(prefix+"source identity",H.id(src).git_blob===t.source_git_blob&&H.id(src).sha256===t.source_sha256&&H.id(src).bytes===t.source_bytes);
  C(prefix+"source imports and scope",eq([...src.matchAll(/^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(z=>z[1]),t.direct_imports)&&[...src.matchAll(/^(?:private[ \t]+)?theorem[ \t]+/gm)].length===t.theorem_body_count&&[...src.matchAll(/^#print axioms[ \t]+/gm)].length===t.expected_audits.length);
  C(prefix+"proof-token and resource policy",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(src)&&src.includes("set_option maxHeartbeats 4000000")&&src.includes("set_option autoImplicit false"));
  C(prefix+"receipt stable",eq(saved.receipt,b)&&saved.sha256===v.verified.receipt_sha256&&b.module===t.module);
  C(prefix+"builder success",b.passed===true&&b.axiom_audit_passed===true&&b.source_unchanged===true);
  C(prefix+"source and runtime bound",b.source_sha256===t.source_sha256&&b.lean_sha256===p.runtime.lean_sha256&&b.checker_sha256===p.runtime.checker_sha256&&eq(v.verified.source,{bytes:t.source_bytes,sha256:t.source_sha256}));
  C(prefix+"two successful stages",eq(b.steps.map(s=>s.name),["compile","official_kernel_replay"])&&b.steps.every(s=>s.exit_code===0&&s.seconds>=0&&s.seconds<1200));
  C(prefix+"compile command",eq(b.steps[0].command,[p.runtime.lean,"-j1","-o",b.source.replace(/\.lean$/,".olean"),b.source]));
  C(prefix+"same-object official replay",eq(b.steps[1].command,[p.runtime.checker,t.module]));
  C(prefix+"output object bound",v.verified.object.bytes>0&&v.verified.object.sha256===b.olean_sha256&&/^[a-f0-9]{64}$/.test(b.olean_sha256));
  C(prefix+"exact audit names",eq(Object.keys(b.axioms).sort(),t.expected_audits.slice().sort())&&eq(v.verified.axioms,b.axioms));
  C(prefix+"standard axioms only",Object.values(b.axioms).every(a=>a.every(z=>["propext","Classical.choice","Quot.sound"].includes(z))));
  const verificationPrefix="original/verification/"+t.module.replace(/\./g,"_")+"/";
  const receiptPaths=indexedPaths.filter(z=>z.startsWith(verificationPrefix)&&z.endsWith("/receipt.json"));
  need(receiptPaths.length===1,"one exact original receipt for "+t.module);
  const receiptPath=receiptPaths[0],folder=receiptPath.slice(0,-"receipt.json".length),stamp=folder.slice(verificationPrefix.length,-1);
  need(/^\d{8}T\d{12}Z$/.test(stamp),"original verification timestamp");
  C(prefix+"complete original verification files",eq(indexedPaths.filter(z=>z.startsWith(verificationPrefix)).sort(),[verificationPrefix+"latest.json",...["receipt.json","source.lean","compile.log","official_kernel_replay.log"].map(z=>folder+z)].sort()));
  const zipFolder=manifest.work_prefix+"lean/verification/"+t.module.replace(/\./g,"_")+"/"+stamp+"/";
  const receiptRaw=originalFile(receiptPath,zipFolder+"receipt.json");
  C(prefix+"original receipt data and location",x.builder_receipt_texts[t.module]===receiptRaw&&eq(JSON.parse(receiptRaw),b)&&workMember(saved.path)===zipFolder+"receipt.json"&&b.started_utc===stamp);
  const zipSource=manifest.work_prefix+"lean/"+t.module.replace(/\./g,"/")+".lean",zipObject=zipSource.replace(/\.lean$/,".olean");
  C(prefix+"actual source and snapshot bytes",workMember(b.source)===zipSource&&workMember(b.source_snapshot)===zipFolder+"source.lean"&&originalFile(folder+"source.lean",zipFolder+"source.lean")===src&&originalFile("original/new_sources/"+t.module.replace(/\./g,"/")+".lean",zipSource)===src);
  C(prefix+"archived same output object",eq(pair(member(zipSource)),v.verified.source)&&eq(pair(member(zipObject)),v.verified.object));
  const latest=JSON.parse(originalFile(verificationPrefix+"latest.json",manifest.work_prefix+"lean/verification/"+t.module.replace(/\./g,"_")+"/latest.json"));
  C(prefix+"original latest receipt",workMember(latest.receipt)===zipFolder+"receipt.json"&&latest.passed===true);
  const logs=Object.create(null),logIdentities={};
  for(const s of b.steps){
   const path=folder+s.name+".log",memberPath=workMember(s.log);
   logs[s.name]=originalFile(path,memberPath);
   C(prefix+"exact archived "+s.name+" log",memberPath===zipFolder+s.name+".log"&&fid(path).sha256===s.log_sha256);
   logIdentities[s.name]={published_path:path,zip_member:memberPath,...fid(path)};
  }
  const audits=[...logs.compile.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)].map(z=>[z[1],z[2].split(",").map(a=>a.trim()).filter(Boolean)]);
  audits.push(...[...logs.compile.matchAll(/'([^']+)' does not depend on any axioms/g)].map(z=>[z[1],[]]));
  const printedNames=audits.map(z=>z[0]),printedAxioms=Object.fromEntries(audits);
  C(prefix+"exact printed original log audits",audits.length===t.expected_audits.length&&new Set(printedNames).size===audits.length&&eq(printedNames.slice().sort(),t.expected_audits.slice().sort())&&eq(printedAxioms,b.axioms)&&eq(printedAxioms,v.verified.axioms));
  C(prefix+"complete recovered target record",Object.entries(t).every(([k,z])=>eq(v[k],z))&&eq(v.verified,{receipt:b,receipt_sha256:fid(receiptPath).sha256,source:pair(member(zipSource)),object:pair(member(zipObject)),axioms:printedAxioms}));
  receiptBindings.push({module:t.module,member:zipFolder+"receipt.json",...fid(receiptPath),steps:b.steps,expected_audits:t.expected_audits});
  objectBindings.push({module:t.module,source_member:zipSource,source:pair(member(zipSource)),object_member:zipObject,object:pair(member(zipObject))});
  originalLogs.push({module:t.module,receipt:{published_path:receiptPath,zip_member:zipFolder+"receipt.json",...fid(receiptPath)},logs:logIdentities});
 }
 C("complete recovery validation target bindings",eq(validation.completed_target_bindings,receiptBindings)&&eq(validation.target_source_objects,objectBindings));
 if(!complete){
 const failed=r.original_builder_receipts[e.success_count].receipt;
 C("failed target excluded",failed.passed===false&&failed.steps.length===1&&failed.steps[0].name==="compile"&&failed.steps[0].exit_code===e.failed_exit&&failed.source_sha256===targets[e.success_count].source_sha256&&!passed.some(v=>v.module===failed.module));
 }else C("all fresh targets verified",e.success_count===e.target_count&&r.original_builder_receipts.every(z=>z.receipt.passed===true));
 C("artifact exact run",x.artifact.id===e.artifact_id&&x.artifact.workflow_run.id===e.run&&x.artifact.workflow_run.head_sha===e.candidate&&x.artifact.name===e.artifact_name);
 C("artifact digest size",x.artifact.size_in_bytes===e.artifact_bytes&&x.artifact.digest===e.artifact_digest&&x.artifact.expired===false);
 const ok=checks.every(v=>v.pass);
 return {schema:e.intake_schema,status:ok?"PASS_ADMIT_VERIFIED_PREFIX":"FAIL_NO_ADMISSION",checks,previous_accepted_count:e.prior_count,accepted_count:ok?e.prior_count+e.success_count:e.prior_count,run:e.run,job:e.job,candidate:e.candidate,
 new_pairs:ok?passed.map((v,i)=>({module:targets[i].module,imports:targets[i].direct_imports,source_sha256:targets[i].source_sha256,object_sha256:v.verified.object.sha256})):[],
 theorem_bodies:ok?targets.slice(0,e.success_count).reduce((n,t)=>n+t.theorem_body_count,0):0,public_audits:ok?targets.slice(0,e.success_count).reduce((n,t)=>n+t.expected_audits.length,0):0,verified_prefix_count:ok?e.success_count:0,
 verified_targets:passed.map((v,i)=>({ordinal:e.prior_count+1+i,module:v.module,source:v.verified.source,object:v.verified.object,axioms:v.verified.axioms,receipt_sha256:v.verified.receipt_sha256,compile_seconds:v.verified.receipt.steps[0].seconds,kernel_replay_seconds:v.verified.receipt.steps[1].seconds,mathematical_scope:targets[i].mathematical_scope})),
 batch_complete:ok&&complete,failed_target:complete?null:targets[e.success_count].module,unattempted_targets:complete?[]:targets.slice(e.success_count+1).map(t=>t.module),original_result_identity:fid(resultPath),recovery_index_identity:fid("RECOVERY_INDEX.json"),original_member_manifest_identity:fid("ZIP_MEMBERS.json"),recovery_validation_identity:fid("ORIGINAL_VALIDATION.json"),recovery_source_binding_identity:fid("RECOVERY_SOURCE_BINDING.json"),original_archive:{id:e.artifact_id,bytes:e.artifact_bytes,sha256:e.artifact_digest.slice(7)},recovery_publication:x.recovery_publication,evidence_prefix:e.evidence_prefix,original_log_identities:originalLogs,custody_scope:"Exact original uploaded result, receipt, source snapshot and log bytes, bound by the fixed recovered ZIP/member/index identities. No original console projection or raw tool envelope is asserted.",scope:complete?"All fresh targets are admitted only after every bound compile, same-object replay, exact audit and custody check. P196, original196 Entry, unrestricted First228 and physical realization remain unresolved.":"Only the verified prefix is admitted. The failed source and untouched successors are excluded. P196, original196 Entry, unrestricted First228 and physical realization remain unresolved."};
}