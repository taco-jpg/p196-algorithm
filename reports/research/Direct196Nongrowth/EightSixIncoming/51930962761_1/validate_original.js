function validateOriginalEightSix(controller,decoded,originalLog,sha,git,byteAPI,artifact){
 const checks=[],ck=(ok,name)=>{if(!ok)throw Error(name);checks.push({name,pass:true});};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const prefix="r91-eight-six-incoming-",candidate="b2633e1d60966a60f9b9921cc0a9a107ebd9151e",run="51930962761";
 const file=s=>{const f=decoded.files[prefix+s];ck(!!f,"original file "+s);return f;},json=s=>JSON.parse(file(s).text);
 const pc=JSON.parse(controller.files["EXPECTED_PREPARED_CONTROL.json"].content);
 ck(pc.modules.length===1&&pc.modules[0].endpoints.length===1,"one new module full1");
 ck(file("prepare/packet/control.json").text===controller.files["EXPECTED_PREPARED_CONTROL.json"].content,"byte-exact prepared control");
 for(const s of["preflight/control.json","run/control.json"])ck(same(json(s),pc),"same exact reviewed control "+s);
 ck(pc.dependency_compilations===0&&pc.dependency_replays===0&&Object.keys(pc.dependencies).length===3,"three old dependencies no native");
 const prep=json("prepare/preparation.json"),outcome=json("job-outcomes.json"),aggregate=json("run/result.json"),runtime=json("runtime-receipt.json");
 for(const [label,x]of[["prepare",prep],["outcome",outcome],["aggregate",aggregate]]){ck(x.source_commit===candidate,"actual candidate "+label);ck(x.workflow_run===run,"actual run "+label);}
 ck(prep.control_sha256===controller.expected_prepared_control.sha256&&prep.payload_manifest_sha256===controller.manifest.sha256,"preparation exact control and manifest");
 ck(prep.native_processes===0&&prep.dependency_compilations===0&&prep.dependency_replays===0&&prep.provider_proof_archives_downloaded===0,"preparation copy only");
 ck(outcome.workflow_attempt==="1"&&outcome.branch===controller.branch,"exact attempt and branch");
 ck(same(outcome.outcomes,{PREPARE_OUTCOME:"success",RUNTIME_OUTCOME:"success",NATIVE_OUTCOME:"success"}),"all original workflow stages passed");
 ck(outcome.canonical_acceptance_claimed===false&&outcome.publisher_executed===false,"workflow did not self-publish acceptance");
 ck(aggregate.status==="ONE_MODULE_ONE_ENDPOINT_PASS"&&aggregate.native_processes===3&&aggregate.accepted_modules.length===1,"one complete original module result");
 ck(aggregate.dependency_compilations===0&&aggregate.dependency_replays===0,"aggregate zero old native");
 ck(runtime.status==="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"&&runtime.artifact_id===17786433755,"original accepted runtime");
 ck(runtime.bundle_sha256==="0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80"&&runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9","exact runtime bundle and manifest");
 ck(runtime.records_verified===5145&&runtime.regular_files_verified===4672,"complete runtime inventory");
 ck(runtime.native_processes_launched===0&&runtime.runtime_builds===0&&runtime.p196_compilations===0&&runtime.p196_replays===0,"runtime no native launches");
 ck(runtime.source_workflow_catalogue_failure_preserved===true,"original catalogue failure preserved");
 const copies={};
 for(const short of["FOUNDATION_COPY_RECEIPT.json","FOUNDATION_ORIGIN.json","REPEAT_ZERO_COPY_RECEIPT.json","INCOMING_COPY_RECEIPT.json"]){
   const f=file("prepare/packet/provenance/"+short),expected=pc.files["provenance/"+short];
   ck(!!expected&&f.bytes===expected.bytes&&f.sha256===expected.sha256,"exact frozen copy provenance "+short);
   copies[short]=JSON.parse(f.text);
 }
 for(const short of["FOUNDATION_COPY_RECEIPT.json","REPEAT_ZERO_COPY_RECEIPT.json","INCOMING_COPY_RECEIPT.json"]){const c=copies[short];ck(c.native_processes===0&&c.dependency_compilations===0&&c.dependency_replays===0,"copy-only receipt "+short);}
 ck(copies["REPEAT_ZERO_COPY_RECEIPT.json"].workflow_run==="51901177548"&&copies["INCOMING_COPY_RECEIPT.json"].workflow_run==="51917488653","exact original accepted dependency runs");
 const accepted=[];
 for(let index=0;index<pc.modules.length;index++){
   const m=pc.modules[index],short=m.module.split(".").at(-1),base="run/modules/"+String(index).padStart(2,"0")+"-"+short+"/",evidence=base+"evidence/";
   const source=controller.files["sources/"+short+".lean.txt"],audit=controller.files["audits/"+short+".lean.txt"];
   ck(source.sha256===m.source_sha256&&audit.sha256===m.audit_sha256,"reviewed exact source/audit "+short);
   for(const s of["prepare/packet/work/"+m.module.replaceAll(".","/")+".lean","run/work/"+m.module.replaceAll(".","/")+".lean"]){const f=file(s);ck(f.text===source.content&&f.sha256===m.source_sha256&&f.bytes===m.source_bytes,"actual exact source "+s);}
   for(const s of["prepare/packet/audits/"+short+".lean.txt",base+"ImportedAudit.lean"]){const f=file(s);ck(f.text===audit.content&&f.sha256===m.audit_sha256&&f.bytes===m.audit_bytes,"actual exact audit "+s);}
   const resultFile=file(base+"result.json"),result=JSON.parse(resultFile.text),mc=json(evidence+"control.json"),depFile=file(evidence+"dependency-reuse.json"),dep=JSON.parse(depFile.text);
   ck(same(mc,m),"full actual module control "+short);
   ck(result.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"&&result.native_processes===3,"strict original three-stage pass "+short);
   ck(result.source_commit===candidate&&result.workflow_run===run,"exact original identity "+short);
   ck(result.source_sha256===m.source_sha256&&result.audit_sha256===m.audit_sha256&&result.control_sha256===controller.expected_prepared_control.sha256,"exact result source audit control "+short);
   ck(result.driver_sha256===controller.files[controller.driver].sha256,"actual reviewed driver "+short);
   ck(result.original_source_packet_blob===m.source_origin.packet_blob&&result.independent_source_review_blob===m.source_origin.review_blob,"actual independent source authority "+short);
   ck(same(result.endpoints,m.endpoints)&&same(result.explicit_type_examples,m.type_examples)&&result.full_type_examples===m.endpoints.length,"complete endpoint type examples "+short);
   ck(same(dep.original_dependencies,pc.dependencies)&&dep.dependency_compilations===0&&dep.dependency_replays===0,"exact copied accepted dependencies "+short);
   ck(dep.accepted_prior_targets.length===index,"exact prior target prefix "+short);
   for(let j=0;j<index;j++){const prior=accepted[j],r=dep.accepted_prior_targets[j];ck(r.module===prior.module&&r.source_sha256===prior.source.sha256&&r.object_sha256===prior.object.sha256&&r.result_sha256===prior.result.sha256,"exact accepted prefix object "+j+"/"+short);}
   const objectPath="run/work/"+m.module.replaceAll(".","/")+".olean",of=file(objectPath),bytes=[];
   for(const c of of.base64_chunks)bytes.push(...byteAPI.b64decode(c));
   ck(bytes.length===of.bytes&&byteAPI.sha256(bytes)===of.sha256,"whole original binary hash "+short);
   const objectId={bytes:of.bytes,sha256:of.sha256,git_blob:byteAPI.gitBlob(bytes)};
   ck(result.object_sha256===objectId.sha256&&result.object_bytes===objectId.bytes,"result original binary identity "+short);
   ck(result.records.length===3&&same(result.records.map(x=>x.stage),["compile","replay","audit"]),"exact ordered native stages "+short);
   const rootDir="/home/runner/work/_temp/"+prefix+"run",work=rootDir+"/work",tool="/workspace/scratch/ffba608bf883/native_runtime/runtime/";
   const expectedCommands=[
     [tool+"toolchain/bin/lean","-DwarningAsError=true","-j1","-o",work+"/"+m.module.replaceAll(".","/")+".olean",work+"/"+m.module.replaceAll(".","/")+".lean"],
     [tool+"checker/.lake/build/bin/lean4checker","-v",m.module],
     [tool+"toolchain/bin/lean","-DwarningAsError=true","-j1",rootDir+"/modules/"+String(index).padStart(2,"0")+"-"+short+"/ImportedAudit.lean"]
   ];
   for(let si=0;si<3;si++){
     const stage=["compile","replay","audit"][si],record=json(evidence+stage+".json"),log=file(evidence+stage+".log");
     ck(same(record,result.records[si]),"actual stage record matches result "+short+"/"+stage);
     ck(record.status==="PASS"&&record.exit_code===0&&record.seconds>=0&&record.seconds<=1200,"actual successful bounded stage "+short+"/"+stage);
     ck(same(record.command,expectedCommands[si])&&record.cwd===work&&record.LEAN_PATH===work&&record.LEAN_NUM_THREADS==="1","exact reviewed native command/environment "+short+"/"+stage);
     ck(same(record.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200}),"unchanged native caps "+short+"/"+stage);
     ck(record.source_sha256===source.sha256&&record.audit_source_sha256===audit.sha256&&record.dependency_reuse_sha256===depFile.sha256,"exact stage inputs "+short+"/"+stage);
     ck(record.object_sha256===objectId.sha256&&record.object_bytes===objectId.bytes&&(si===0||record.input_object_sha256===objectId.sha256),"same original object at stage "+short+"/"+stage);
     ck(record.log_sha256===log.sha256&&sha(log.text)===log.sha256&&!/sorryAx|INTERNAL PANIC|error:/.test(log.text),"complete clean original stage log "+short+"/"+stage);
   }
   ck(file(evidence+"replay.log").text==="replaying "+m.module+"\n","official replay exact target log "+short);
   const auditLog=file(evidence+"audit.log").text,axioms={};
   for(const match of auditLog.matchAll(/'([^']+)' depends on axioms: \[([\s\S]*?)\]/g))axioms[match[1]]=match[2].split(",").map(x=>x.trim()).filter(Boolean);
   ck(same(axioms,result.axioms)&&same(Object.keys(axioms),m.endpoints),"all exact imported axiom observations "+short);
   for(const [name,x]of Object.entries(axioms))ck(x.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))&&!x.includes("sorryAx"),"standard axioms only "+name);
   const agg=aggregate.accepted_modules[index],copy={...agg};delete copy.result_path;delete copy.result_sha256;
   ck(same(copy,result)&&agg.result_path===base.slice(4)+"result.json"&&agg.result_sha256===resultFile.sha256,"aggregate bound to complete original module result "+short);
   accepted.push({status:"ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT",module:m.module,mathematical_group:result.mathematical_group,endpoints:m.endpoints,source:{bytes:source.bytes,sha256:source.sha256,git_blob:source.git_blob},audit:{bytes:audit.bytes,sha256:audit.sha256,git_blob:audit.git_blob},object:objectId,result:{bytes:resultFile.bytes,sha256:resultFile.sha256,git_blob:git(resultFile.text)},full_types:m.type_examples,axioms,original_source_packet:m.source_origin.packet_blob,independent_source_review:m.source_origin.review_blob,source_path:prefix+"run/work/"+m.module.replaceAll(".","/")+".lean",object_path:prefix+objectPath,audit_path:prefix+base+"ImportedAudit.lean",result_path:prefix+base+"result.json",candidate,run:Number(run),job:160559641987,attempt:1,native_processes:3,old_native_processes:0,records:result.records});
 }
 ck(same(aggregate.endpoints,accepted.flatMap(x=>x.endpoints))&&Object.keys(aggregate.endpoint_groups).length===1,"complete one-endpoint aggregate");
 ck(Object.keys(decoded.files).length===32&&Object.keys(decoded.statuses).length===1,"complete33-member original inventory");
 for(const [path,stat]of Object.entries(decoded.statuses))ck(path.endsWith(".trace")&&stat.status==="ABSENT","only optional trace absent "+path);
 ck(originalLog.original_log_acquisitions===1&&originalLog.original_archive_acquisitions===0,"original acquisition accounting");
 ck(originalLog.candidate===candidate&&originalLog.run===Number(run)&&originalLog.job===160559641987,"whole original log identity");
 ck(artifact.workflow_run.id===Number(run)&&artifact.workflow_run.head_sha===candidate&&artifact.workflow_run.head_branch===controller.branch,"original artifact metadata binding only");
 ck(artifact.id===17905985265&&!artifact.expired,"original artifact remains unacquired");
 return{schema:"p196-root-original-eight-six-acceptance-v1",status:"ACCEPTED_ORIGINAL_ONE_MODULE_FULL1",candidate,tree:"0cfaeedc1dbe15c7dbbe4fa1f45a24351ef9779d",run:Number(run),job:160559641987,attempt:1,accepted,accepted_increment:1,accepted_total:172,checks,check_count:checks.length,decoder_checks:decoded.checks,original_log:originalLog,original_optional_absences:decoded.statuses,artifact_metadata:artifact,old_native_processes:0,new_native_processes:3,full_endpoints:1,scope:"Only the exact conditional actual E8/A6 five-profile interface, retaining E15 and both A9 boundary constraints. Original196 SAME-history entry and an unbounded recurrence remain unresolved."};
}