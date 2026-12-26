function buildPhysical4PrefixContext(originalRaw, manifestRaw, directory, admissionRaw, independentReviewRaw) {
  const J=value=>JSON.stringify(value,null,2)+"\n", P=pinText;
  const custodyCommit="281a739d25ce30fda952a5797a1f1d62f47330d5";
  const custodyPrefix="reports/research/Direct196Nongrowth/MirroredPhysicalFourR2/51965751021_1";
  const currentPrefix="original-physical4-r2/";
  const actualPrefix=currentPrefix+"actual/";
  const manifest=JSON.parse(manifestRaw), files={};
  const manifestFile=currentPrefix+"CUSTODY_MANIFEST.json";
  files[manifestFile]=manifestRaw;
  const present=manifest.members.filter(x=>x.status==="EXACT");
  const absent=manifest.members.filter(x=>x.status==="ABSENT");
  if(present.length!==46||absent.length!==31)throw Error("Original 46/31 custody differs");
  for(const item of present) {
    if(item.path.endsWith(".olean"))continue;
    const raw=originalRaw[item.path];
    if(typeof raw!=="string")throw Error("Original text absent "+item.path);
    const pin=P(raw);
    if(pin.bytes!==item.bytes||pin.sha256!==item.sha256||pin.git_blob!==item.git_blob)throw Error("Original raw pin differs "+item.path);
    files[actualPrefix+item.path]=raw;
  }
  if(Object.keys(files).length!==46)throw Error("Exactly45 original text bodies plus manifest required");
  const map=path=>actualPrefix+path;
  const prepare="r91-mirrored-physical-four-prepare/packet/", run="r91-mirrored-physical-four-run/";
  const control=JSON.parse(originalRaw[prepare+"control.json"]), root=JSON.parse(originalRaw[run+"result.json"]);
  const row=control.modules[0], result=root.accepted_modules[0], base="P196/Direct196Nongrowth/ElevenFiveFourMirroredNext";
  const moduleRoot=run+"modules/00-ElevenFiveFourMirroredNext/";
  const member=path=>{const found=present.find(x=>x.path===path);if(!found)throw Error("No original exact member "+path);return found;};
  const memberPin=path=>{const found=member(path);return{bytes:found.bytes,sha256:found.sha256,git_blob:found.git_blob}};
  const material=(path,kind)=>({commit:custodyCommit,path:custodyPrefix+"/actual/"+path,...memberPin(path),role:kind});
  const sourcePath=run+"work/"+base+".lean",objectPath=run+"work/"+base+".olean";
  const item={index:0,module:row.module,source:memberPin(sourcePath),object:memberPin(objectPath),audit:memberPin(moduleRoot+"ImportedAudit.lean"),
    material:{".lean":material(sourcePath,"source"),".olean":material(objectPath,"object")},
    result_file:map(moduleRoot+"result.json"),aggregate_result_path:result.result_path,
    control_file:map(moduleRoot+"evidence/control.json"),audit_file:map(moduleRoot+"ImportedAudit.lean"),
    dependency_file:map(moduleRoot+"evidence/dependency-reuse.json"),
    original_audit_path:moduleRoot+"ImportedAudit.lean",
    stages:Object.fromEntries(["compile","replay","audit"].map(stage=>[stage,{receipt:map(moduleRoot+"evidence/"+stage+".json"),log:map(moduleRoot+"evidence/"+stage+".log")}]))};
  const failedRoot=run+"modules/01-ElevenFiveFourMirroredEightOneIncoming/";
  const rootAdmissionFile=currentPrefix+"ROOT_PREFIX1_ADMISSION.json";
  const admission=admissionRaw?JSON.parse(admissionRaw):null;
  if(admissionRaw)files[rootAdmissionFile]=admissionRaw;
  const independentReviewFile=currentPrefix+"INDEPENDENT_PREFIX1_REVIEW.json";
  if(independentReviewRaw)files[independentReviewFile]=independentReviewRaw;
  const evidence=Object.fromEntries(Object.entries(files).filter(([name])=>name!==rootAdmissionFile).map(([name,raw])=>[name,P(raw)]));
  const dependency={status:"ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT",source_sha256:item.source.sha256,object_sha256:item.object.sha256,
    acceptance_source_commit:manifest.candidate,acceptance_workflow_run:String(manifest.run_id),
    acceptance_result_sha256:result.result_sha256,acceptance_audit_sha256:item.audit.sha256,
    root_acceptance_sha256:admissionRaw?P(admissionRaw).sha256:null,
    original_batch_index:0,original_batch_module_count:4,original_batch_full_endpoint_count:8,original_accepted_prefix_count:1,
    dependency_compilations:0,dependency_replays:0};
  const absencePaths={object:run+"work/"+control.modules[1].module.replaceAll(".","/")+".olean",
    replay:failedRoot+"evidence/replay.json",audit:failedRoot+"evidence/audit.json"};
  for(const path of Object.values(absencePaths))if(!absent.some(x=>x.path===path))throw Error("Exact original absence missing "+path);
  const spec={schema:"p196-physical4-r2-accepted-prefix1-copy-binding-v1",
    status:admissionRaw?"READY_WITH_ACTUAL_ROOT_ACCEPTED_PREFIX1":"PENDING_ACTUAL_ROOT_PREFIX1_ADMISSION",
    original_candidate:manifest.candidate,original_run:String(manifest.run_id),original_job:manifest.job_id,original_attempt:manifest.run_attempt,
    custody:{commit:custodyCommit,prefix:custodyPrefix,manifest_file:manifestFile,manifest:P(manifestRaw),original_exact_count:46,original_absent_count:31,original_log:manifest.original_log,original_log_acquisitions:1,original_archive_acquisitions:0},
    original_module_order:control.modules.map(x=>x.module),original_endpoint_counts:control.modules.map(x=>x.endpoints.length),
    prefix_order:[row.module],root_admission:admissionRaw?{file:rootAdmissionFile,pin:P(admissionRaw),role:"ACTUAL_ROOT_ACCEPTANCE_NOT_COLLECTOR_OR_REVIEW_PROPOSAL",commit:"ee4dfb234507c43ac1dc2dddc8716d7a3c4ac318",path:custodyPrefix+"/ROOT_PREFIX1_ACCEPTANCE.json"}:null,
    independent_review:independentReviewRaw?{file:independentReviewFile,pin:P(independentReviewRaw)}:null,
    evidence,original_control_file:map(prepare+"control.json"),original_run_control_file:map(run+"control.json"),
    original_input_file:map(prepare+"provenance/input.json"),original_root_result_file:map(run+"result.json"),
    original_progress_file:map(run+"progress.json"),original_runtime_file:map("r91-mirrored-physical-four-runtime-receipt.json"),
    original_context_receipt_file:map(prepare+"provenance/ACCEPTED_CONTEXT_VALIDATION.json"),modules:[item],
    dependencies:{[row.module]:dependency},preserved_failure:{module:control.modules[1].module,result_file:map(failedRoot+"result.json"),compile_receipt_file:map(failedRoot+"evidence/compile.json"),compile_log_file:map(failedRoot+"evidence/compile.log"),object_status:"ABSENT_FROM_ORIGINAL_EXPORT",replay_status:"ABSENT_FROM_ORIGINAL_EXPORT",audit_status:"ABSENT_FROM_ORIGINAL_EXPORT",absence_paths:absencePaths},
    native_processes:0,dependency_compilations:0,dependency_replays:0,provider_original_acquisitions:0};
  const metadataRefs={};
  for(const ent of directory){
    if(ent.name==="actual"||ent.name==="CUSTODY_MANIFEST.json")continue;
    metadataRefs[currentPrefix+ent.name]={commit:custodyCommit,path:custodyPrefix+"/"+ent.name,git_blob:ent.sha,bytes:ent.size};
  }
  return{spec,raw:J(spec),files,metadataRefs,admission,originalControl:control,originalRoot:root,module:item};
}