function reviewRouteCompiled(p,sha256text,sha256bytes,utf8bytes){
const checks=[];
function need(ok,label){if(!ok)throw Error(label);checks.push(label);}
function canon(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return "["+v.map(canon).join(",")+"]";return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";}
function eq(a,b,label){need(canon(a)===canon(b),label);}
function safe(path){return typeof path==="string"&&path.length>0&&!path.startsWith("/")&&!path.includes("\\")&&path.split("/").every(x=>x!==""&&x!=="."&&x!=="..");}
const rb=p.publication_readback,m=p.manifest,mi=p.member_inventory;
need(p.commit.sha==="0fd1e2e86b64139574d176b8a19c0677456bb712","exact immutable result commit");
eq(p.commit.parents.map(x=>x.sha),["50d49d275b8a123de1b7d61cd5507e776181b3e9"],"single original-intake parent");
need(p.commit.tree.sha===rb.tree,"actual root tree binding");
const dir=p.parent_directory.filter(x=>x.name==="compiled_result_original_51746951618");
need(dir.length===1&&dir[0].type==="dir"&&dir[0].sha===rb.subtree,"actual result subtree binding");
need(p.tree.truncated===false,"untruncated result subtree");
const leaves=p.tree.tree.filter(x=>x.type==="blob");
need(leaves.length===122&&rb.paths.length===122,"exact 122 published files");
const rows=new Map(rb.paths.map(x=>[x.path,x]));
need(rows.size===122&&leaves.every(x=>x.mode==="100644"&&safe(x.path)),"unique regular-file tree paths");
for(const e of leaves){const r=rows.get(e.path);need(!!r&&r.git_blob===e.sha&&r.bytes===e.size,"tree identity "+e.path);}
need(m.files.length===121&&m.original_member_count===108,"manifest 121 payloads plus itself");
need(new Set(m.files.map(x=>x.path)).size===121,"unique manifest paths");
for(const r of m.files)eq(r,rows.get(r.path),"manifest row "+r.path);
need(sha256text(p.files["manifest.json"])===rb.manifest_sha256,"raw manifest binding");
for(const [path,raw]of Object.entries(p.files)){const r=rows.get(path);need(!!r&&sha256text(raw)===r.sha256&&utf8bytes(raw).length===r.bytes,"selected raw payload "+path);}
need(mi.member_count===108&&mi.files.length===108,"108 original archive members");
need(new Set(mi.files.map(x=>x.path)).size===108&&mi.files.every(x=>safe(x.path)),"unique safe original member paths");
for(const r of mi.files){const published=rows.get("original_members/"+r.path);need(!!published&&published.git_blob===r.git_blob&&published.sha256===r.sha256&&published.bytes===r.bytes,"original member preserved "+r.path);}
need(rb.paths.filter(x=>x.path.startsWith("original_members/")).length===108,"no extra original member claims");
const native="P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileRcRouteProjection";
const source="ccbc4df255d6150e4945d377ed7b5de0267ab6be5f437610a2c9dc72fb5c280b";
const object="3fbed90b141cac5de39cde96c1b16c0335405eaef5c2ef63b4143e71ee234ff8";
const prefix="original_members/workspace/scratch/41adaf5a294f/profile_rc_least_witness/route_projection_first_compile/";
const receiptPath=prefix+"compile_history/ProfileRcRouteProjection/attempt_0001/receipt.json";
const logPath=prefix+"compile_history/ProfileRcRouteProjection/attempt_0001/compiler.log";
const startedPath=prefix+"compile_history/ProfileRcRouteProjection/attempt_0001/started.json";
const sourcePath=prefix+"compile_history/ProfileRcRouteProjection/attempt_0001/source.lean.snapshot";
const reportPath=prefix+"hosted_first_compile/compiled_only_report.json";
const c=JSON.parse(p.files[receiptPath]),s=JSON.parse(p.files[startedPath]),r=JSON.parse(p.files[reportPath]);
const inputs=JSON.parse(p.prepared["harness/execution_inputs.json"]),iv=JSON.parse(p.prepared["harness/import_inventory.json"]),ep=JSON.parse(p.prepared["harness/endpoint_plan.json"]);
const targetSource="/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/"+native.replaceAll(".","/")+".lean";
need(c.module===native&&c.source_sha256===source&&c.object_sha256===object&&c.object_bytes===52368,"exact compiled target identity");
need(c.status==="COMPILER_SUCCESS"&&c.returncode===0&&c.official_replay===false&&c.old_import_build===false,"strict compile-only verdict");
need(c.timeout_seconds===60&&c.virtual_memory_limit_bytes===8589934592,"unchanged first compile limits");
const toolchain="/workspace/scratch/41adaf5a294f/anchored_successor_normalization/toolchain/lean-4.19.0-linux";
eq(c.command,[toolchain+"/bin/lean","-j1","-s262144","-DwarningAsError=true","-o","/tmp/p196_profile_rc_route_projection_compile_staging/ProfileRcRouteProjection/attempt_0001/module.olean",targetSource],"exact strict command");
need(c.LEAN_SYSROOT===toolchain&&c.LEAN_PATH==="/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean","explicit isolated sysroot and import root");
need(c.compiler_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","original pinned Lean binary");
need(c.harness_sha256===sha256text(p.prepared["harness/compile_new_module.py"]),"unchanged reviewed compile harness");

need(inputs.protected_files.length===819,"819 original protected paths");
const expected=Object.fromEntries(inputs.protected_files.map(x=>[x.path,x.sha256]));
need(Object.keys(expected).length===819&&!(targetSource in expected),"unique prior protection excluding fresh target");
expected[targetSource]=source;
eq(c.protected_inputs_before,expected,"all 819 original protections plus target source");
eq(c.protected_inputs_after,c.protected_inputs_before,"all 820 before/after protections unchanged");
need(c.protected_inputs_unchanged===true,"actual receipt unchanged flag");
need(s.status==="RUNNING","original start receipt preserved");
for(const[k,v]of Object.entries(s)){if(k!=="status")eq(v,c[k],"start-to-terminal field "+k);}
need(p.files[sourcePath]===p.prepared["ProfileRcRouteProjection.lean.txt"],"actual source snapshot equals reviewed source bytes");
need(sha256text(p.files[logPath])===c.compiler_log_sha256,"actual compiler log binding");
need(p.object_bytes.length===52368&&sha256bytes(p.object_bytes)===object,"decoded actual compiled object bytes and SHA");
eq(p.object_bytes.slice(0,5),[111,108,101,97,110],"nonempty olean header");
const objectRows=mi.files.filter(x=>x.git_blob==="f382a8624a18f047795240c453eabc1cbefc5ab3");
need(objectRows.length===3&&objectRows.every(x=>x.sha256===object&&x.bytes===52368),"stage, mirror, installed object identical");
need(iv.modules.length===79&&iv.accepted_dependency_modules===79&&iv.prospective_total_module_closure===80,"79 accepted imports and 80 closure");
const closure=Object.fromEntries(iv.modules.map(x=>[x.module,{source:x.source_sha256,object:x.object_sha256}]));
need(Object.keys(closure).length===79&&!(native in closure),"unique accepted dependency modules");
closure[native]={source,object};
eq(r.complete_closure,closure,"complete actual source-object closure");
const moduleRows=new Map(iv.modules.map(x=>[x.module,x]));
const reached=new Set();
function visit(n){if(reached.has(n))return;reached.add(n);const deps=n===native?iv.direct_imports:moduleRows.get(n)?.direct_p196_imports;need(Array.isArray(deps),"actual import graph row "+n);for(const x of deps){need(x===native||moduleRows.has(x),"complete import edge "+n+" -> "+x);visit(x);}}
visit(native);eq([...reached].sort(),Object.keys(closure).sort(),"transitive graph exactly 80 modules");
const fq=ep.endpoints.map(x=>ep.namespace+"."+x),records=[],rx=/'([^']+)' (does not depend on any axioms|depends on axioms: \[([\s\S]*?)\])/g,log=p.files[logPath];let pos=0,match;
while((match=rx.exec(log))!==null){need(log.slice(pos,match.index).trim()==="","compiler log contiguous records");const axioms=match[2].startsWith("does not")?[]:match[3].split(",").map(x=>x.trim()).filter(Boolean);need(axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"compiler print allowed axioms "+match[1]);records.push({endpoint:match[1],axioms});pos=rx.lastIndex;}
need(log.slice(pos).trim()==="","compiler log no unparsed suffix");
eq(records.map(x=>x.endpoint),fq,"four exact ordered compiler endpoint prints");
need(records.length===4&&records[0].axioms.length===0,"four compiler prints, first axiom free");
eq(r.planned_official_endpoints,fq,"future official endpoint scope unchanged");
need(r.status==="COMPILED_ONLY_OFFICIAL_PENDING"&&r.full_kernel_acceptance===false&&r.official_replays===0&&r.fresh_imported_axiom_audits===0,"no official acceptance inferred");
need(r.compile_helper_invocations===1&&r.new_target_compilations===1&&r.old_import_compiles===0&&r.old_proof_replays===0,"one new target and zero accepted-proof repetitions");
need(r.original_protected_paths===819&&r.actual_compile_protection_entries===820&&r.old_inputs_unchanged===true,"report protection accounting");
need(r.source_sha256===source&&r.object_sha256===object&&r.object_bytes===52368,"report actual source/object binding");
need(r.compile_receipt_sha256===sha256text(p.files[receiptPath])&&r.compiler_log_sha256===sha256text(log)&&r.compile_started_sha256===sha256text(p.files[startedPath]),"report original receipt/log/start binding");

const provider=p.provider,run=provider.run,job=provider.job,a=provider.artifact;
need(run.id===51746951618&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="success"&&run.head_sha==="8a310b026ba8b4d6d6d87a6bc7073946301edd83","original successful compile run identity");
need(job.id===159970734645&&job.run_id===run.id&&job.run_attempt===1&&job.head_sha===run.head_sha&&job.status==="completed"&&job.conclusion==="success","original successful compile job identity");
need(a.id===17833119720&&a.size_in_bytes===853510&&a.digest==="sha256:00453aa04a26494fa1488ccb971ed3d701c5157968fcb26145ba16200fcae81c"&&a.workflow_run.id===run.id&&a.workflow_run.head_sha===run.head_sha,"original provider artifact binding");
need(r.source_commit===run.head_sha&&r.run_id===run.id&&r.run_attempt===1,"compiled report matches provider identity");
const intake=p.intake;
need(intake.original_run===run.id&&intake.original_job===job.id&&intake.original_source===run.head_sha&&intake.original_artifact===a.id,"sole intake original provenance");
need(intake.archive_downloads===1&&intake.archive_scans===1&&intake.compiler_calls===0&&intake.checker_calls===0&&intake.proof_replays===0&&intake.full_kernel_acceptance===false,"original sole intake remains metadata only");
need(intake.hosted_run===51749220746&&intake.hosted_source==="50d49d275b8a123de1b7d61cd5507e776181b3e9","original intake hosted identity");
need(p.intake_run.id===intake.hosted_run&&p.intake_run.run_attempt===1&&p.intake_run.head_sha===intake.hosted_source&&p.intake_run.status==="completed"&&p.intake_run.conclusion==="success","actual original intake success");
need(p.intake_jobs.jobs.length===1&&p.intake_jobs.jobs[0].id===159977983377&&p.intake_jobs.jobs[0].conclusion==="success","single original intake job");
need(mi.original_artifact===a.id&&mi.original_archive_sha256===a.digest.slice(7),"member inventory bound to original provider archive");
need(rows.get("original_archive.zip").git_blob===intake.original_archive_git_blob&&rows.get("original_archive.zip").sha256===a.digest.slice(7)&&rows.get("original_archive.zip").bytes===a.size_in_bytes,"original ZIP preserved under exact published blob");
need(r.original_metadata_preparation==="EXIT_137_RETAINED_NO_TARGET_CALL","historical metadata interruption classification preserved");
const readback=p.compiled_readback;
eq(readback.complete_closure,closure,"original intake closure matches independent reconstruction");
eq(readback.planned_official_endpoints,fq,"original intake future audit list");
need(readback.full_kernel_acceptance===false&&readback.official_replay_status==="PENDING","intake does not promote compiled-only status");
return {status:"PASS_ROUTE_ORIGINAL_COMPILED_RESULT_METADATA_REVIEW",checks:checks.length,checks_log:checks,published_files:122,original_members:108,original_dependency_modules:79,complete_module_closure:80,protected_before_after_entries:820,compiler_endpoint_prints:records,original_compile_wall_seconds:c.wall_seconds,official_status:"PENDING",full_kernel_acceptance:false,review_compiler_calls:0,review_checker_calls:0,review_adapter_calls:0,review_control_calls:0,review_artifact_downloads:0,review_archive_scans:0};
}
