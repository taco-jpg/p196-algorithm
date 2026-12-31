/* Pure static successor-readiness checks. No process, network, filesystem or proof calls. */
function reviewHostedSuccessor(I,pin) {
 const rows=[];
 const need=(ok,name,detail)=>rows.push({check:name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const norm=p=>({bytes:p.bytes,sha256:p.sha256,blob:p.git_blob||p.blob||p.git_blob_sha1||p.sha});
 const exact=(body,p,name)=>need(typeof body==="string"&&same(pin(body),norm(p)),name);
 const safe=s=>typeof s==="string"&&s.length>0&&!s.startsWith("/")&&!s.includes("\\")&&!s.includes("\0")&&!s.split("/").some(x=>x===".."||x==="."||x==="");
 const m=JSON.parse(I.map),p=JSON.parse(I.files["hosted/activation_policy.json"]),mft=JSON.parse(I.files["hosted/payload_manifest.json"]),recipe=JSON.parse(I.files["review/activation_recipe.json"]);
 need(m.schema==="p196.two-independent-hosted.successor-capsule.v2","successor capsule schema");
 need(m.files.length===55&&m.review_files.length===8,"55 activation bodies and 8 review bodies");
 const names=new Set,byRepo={};
 for(const r of [...m.files,...m.review_files]){
  need(safe(r.relative_path)&&!names.has(r.relative_path),"unique safe payload "+r.relative_path);names.add(r.relative_path);
  exact(I.files[r.relative_path],r,"complete retained/readback body "+r.relative_path);
  if(r.repository_path)byRepo[r.repository_path]=r;
 }
 const policyBody=I.files["hosted/activation_policy.json"],workflow=I.files["activation/workflow.yml"],template=I.files["hosted/workflow.template.yml"];
 need((template.match(/__POLICY_SHA256__/g)||[]).length===1&&template.replace("__POLICY_SHA256__",pin(policyBody).sha256)===workflow,"exact raw template substitution");
 need(p.expected_branch_head==="2070efd879970cd4e04887d9aef4466422bb8532"&&p.branch==="research/direct196-overflow-binary-code"&&p.event==="push"&&p.run_attempt===1,"fixed one-parent branch event and run attempt");
 need(p.repository==="taco-jpg/p196-algorithm"&&p.packet_path==="research/checkpoints/direct196-5c8c/root113-hosted-pair-v2","fixed repository and owned archive prefix");
 need(recipe.expected_parent===p.expected_branch_head&&recipe.sole_parent_required===true&&recipe.root_owned_activation===true,"recipe retains sole-parent Root-only activation");
 need(recipe.entries.length===55&&new Set(recipe.entries.map(x=>x.path)).size===55,"recipe exact 55 paths");
 for(const r of recipe.entries){
  const f=byRepo[r.path];need(!!f&&r.mode==="100644"&&r.type==="blob"&&r.sha===f.git_blob&&r.bytes===f.bytes&&r.sha256===f.sha256,"recipe whole Git object "+r.path);
 }
 need(Object.keys(p.repository_files).length===54,"policy 54 packet leaves plus separate workflow");
 for(const [name,r]of Object.entries(p.repository_files)){
  need(safe(name)&&!name.endsWith(".lean"),"archived safe leaf "+name);
  if(name==="hosted/activation_policy.json")need(r.self===true,"policy self digest explicit");
  else exact(I.files[name],r,"policy exact body "+name);
 }
 const diff=I.files["review/proposed_activation.diff"];
 const sections=diff.split("diff --git ").slice(1);need(sections.length===55,"literal patch has 55 sections");
 const diffNames=[];
 for(const s of sections){
  const lines=s.split("\n"),head=/^a\/(\S+) b\/(\S+)$/.exec(lines[0]);
  const path=head&&head[2];need(!!head&&head[1]===path&&!!byRepo[path],"literal add-only diff path "+path);
  need(lines[1]==="new file mode 100644"&&lines[3]==="--- /dev/null"&&lines[4]==="+++ b/"+path,"literal file-add metadata "+path);
  const idx=/^index 0000000\.\.([0-9a-f]{40})$/.exec(lines[2]);
  const hunk=/^@@ -0,0 \+1,(\d+) @@$/.exec(lines[5]);need(!!idx&&!!hunk,"literal single addition hunk "+path);
  let added=lines.slice(6);while(added.length&&added[added.length-1]==="")added.pop();
  need(!!hunk&&added.length===Number(hunk[1])&&added.every(x=>x.startsWith("+")),"literal hunk line count "+path);
  const body=added.map(x=>x.slice(1)).join("\n")+"\n";
  if(byRepo[path]){exact(body,byRepo[path],"literal diff reconstructs body "+path);need(idx&&idx[1]===byRepo[path].git_blob,"literal diff index "+path);}
  diffNames.push(path);
 }
 need(same([...diffNames].sort(),recipe.entries.map(x=>x.path).sort()),"diff/recipe exact path equality");
 need(mft.schema===1&&mft.entries.length===34&&mft.original_referenced_files.length===78,"supported schema1 and exact owned/reference counts");
 const dest=new Set,refs=new Set,repoEntries=new Set;
 for(const r of mft.entries){
  need(safe(r.path)&&r.path.startsWith(p.packet_path+"/")&&!repoEntries.has(r.path),"root-relative distinct transport path "+r.path);repoEntries.add(r.path);
  need(safe(r.staged_relative_path)&&!dest.has(r.staged_relative_path),"distinct safe staged name "+r.staged_relative_path);dest.add(r.staged_relative_path);
  need(Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256)&&/^[0-9a-f]{40}$/.test(r.git_blob_sha1),"auditor row shape "+r.staged_relative_path);
  const fr=byRepo[r.path];need(!!fr&&same(norm(r),norm(fr)),"auditor row matches actual repository leaf "+r.staged_relative_path);
 }
 need(!repoEntries.has(p.packet_path+"/hosted/payload_manifest.json")&&!repoEntries.has(p.packet_path+"/hosted/activation_policy.json"),"manifest has no self/policy hash cycle");
 for(const r of mft.original_referenced_files){
  need(safe(r.relative_path)&&!dest.has(r.relative_path)&&!refs.has(r.relative_path),"distinct exact external staged name "+r.relative_path);refs.add(r.relative_path);
 }
 need(same(mft.original_referenced_files,m.referenced_original_source_peer_files),"78 reference records remain literal");
 need(p.archive_staging_mappings.length===4&&m.archive_staging_mappings.length===4,"four Lean archive/stage mappings");
 for(const r of p.archive_staging_mappings){
  const row=mft.entries.find(x=>x.staged_relative_path===r.relative_path);
  need(!!row&&row.path===p.packet_path+"/"+r.repository_relative_path&&r.repository_relative_path===r.relative_path+".txt"&&same(norm(row),norm(r)),"unchanged Lean bytes mapped to owned stage "+r.relative_path);
 }
 need(Object.keys(p.generated_catalog_files).length===0,"first maintenance has no fabricated generated output pins");
 const guard=I.files["hosted/guard_activation.py"],maint=I.files["hosted/maintenance_check.py"],mat=I.files["hosted/materialize.py"];
 for(const [tag,fragment]of [
 ["event before/after","event['before']==p['expected_branch_head'] and event['after']==os.environ['GITHUB_SHA']"],
 ["forced/deleted rejection","event.get('forced') is False and event.get('deleted') is False"],
 ["raw workflow","(repo/p['workflow_path']).read_bytes()==workflow"],
 ["full Git modes/type/blob","observed==expected"],
 ["single parent","git('show','-s','--format=%P','HEAD').decode().split()==[p['expected_branch_head']]"],
 ["exact changed paths","changed==set(expected)"],
 ["raw ls-tree","git('ls-tree','-rz','--full-tree','HEAD','--',*sorted(expected))"],
 ["both job names","os.environ['GITHUB_JOB'] in ('maintenance','exact-two')"],
 ["unchanged status","git('status','--porcelain')==b''"]])need(guard.includes(fragment),"guard "+tag);
 need(workflow.includes("  maintenance:\n")&&workflow.includes("    needs: maintenance\n    if: \${{ needs.maintenance.result == 'success' }}"),"native gated on actual successful maintenance");
 const maintenanceJob=workflow.split("  maintenance:\n")[1].split("  exact-two:\n")[0];
 need(!maintenanceJob.includes("sparse-checkout")&&maintenanceJob.includes("fetch-depth: 2"),"maintenance full depth-two checkout");
 need(workflow.includes("permissions:\n  contents: read\n  actions: read\n")&&!workflow.includes("workflow_dispatch")&&!workflow.includes("pull_request"),"read-only token and push-only workflow");
 need((workflow.match(/persist-credentials: false/g)||[]).length===2,"checkout credentials disabled in both jobs");
 need((workflow.match(/actions\/checkout@11d5960a326750d5838078e36cf38b85af677262/g)||[]).length===2&&(workflow.match(/actions\/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02/g)||[]).length===2,"literal reviewed checkout/upload action commits");
 need(maint.includes("import research_catalog")&&maint.includes("tuple(research_catalog.OUTPUTS)")&&maint.includes("set(p['generated_catalog_files'])<=set(output_paths)"),"actual imported catalog outputs and generated-file subset");
 for(const f of ["unittest','discover'","'tools/research_catalog.py','--write'","['research_catalog','check_references','audit_checkpoints','audit_preservation','check_documentation_language']","'tools/verify.py','--changed',base"] )need(maint.includes(f),"mandatory maintenance command "+f);
 need(!maint.includes("--report-json")&&maint.includes("building 0 module(s); auditing 0 project(s)")&&maint.includes("'[axioms] 0 endpoints checked'"),"plain verifier with explicit zero-proof markers");
 need(maint.includes("canonical=['lean','tools/verify.py','tools/lean_source.py']")&&maint.includes("git('status','--porcelain=v1','-z','--',*canonical)==b''"),"zero-proof input invariance guard");
 need(maint.includes("git','fetch','--no-tags','--depth=1','origin',commit")&&maint.includes("root.rglob('source_manifest.json')"),"bounded immutable snapshots plus literal source-manifest commits");
 need(maint.includes("all(x['exit_code']==0 and not x['wall_timeout'] for x in commands) and not errors"),"every failed command/exception blocks success");
 need(maint.includes("git('diff','--binary','--full-index')")&&maint.includes("write_new(E/'generated_files'/name,b)")&&maint.includes("if (E/'working_tree_status.nul').read_bytes():errors.append("),"actual diff/output bytes/dirty-state preserved");
 need(!/git['\", ]+(?:add|commit|push|reset|apply)\b/.test(maint),"maintenance has no stage/apply/ref commands");
 need(mat.includes("m['schema']==1")&&mat.includes("repo/row['path']")&&mat.includes("W/row['staged_relative_path']")&&mat.includes("git_blob=row['git_blob_sha1']"),"materializer matches supported root-relative manifest schema");
 need(mat.includes("exact(b,wanted)")&&mat.includes("exact(manifest_raw,p['payload_manifest'])"),"staging checks complete manifest/member pins");
 need(mat.includes("b=blob(row,cache);write_new(W/row['relative_path'],b)"),"original reference bodies remain exact content-addressed inputs");
 const oldConfig=JSON.parse(I.oldFiles["controls/config.json"]),config=JSON.parse(I.files["controls/config.json"]);
 need(same(config.targets,oldConfig.targets)&&same(config.runtime,oldConfig.runtime)&&same(config.limits,oldConfig.limits)&&same(config.retained_acceptances,oldConfig.retained_acceptances),"target/runtime/limit/accepted-record contracts literal");
 need(I.files["controls/run_pair.py"]===I.oldFiles["controls/run_pair.py"],"whole runner literal to reviewed v1");
 need(I.files["controls/common.py"].slice(I.files["controls/common.py"].indexOf("def check_inputs("))===I.oldFiles["controls/common.py"].slice(I.oldFiles["controls/common.py"].indexOf("def check_inputs(")),"whole shared check_inputs literal");
 for(const name of ["controls/source_peer.py","controls/provider_authority.py","controls/reference_gate_utility.py","hosted/restore_runtime.py","hosted/restore_providers.py","hosted/runtime_artifact_restore.py","hosted/io_exact.py","hosted/provider_custody_inventory.json"])need(I.files[name]===I.oldFiles[name],"byte-only inherited check "+name);
 need(same(config.limits,{seconds_per_action:1200,address_space_bytes:8589934592,threads:1})&&p.limits.cpu_count===1,"1200s/8GiB/thread1/CPU1 retained");
 need(same(p.unknown_execution,{session:8810,status:"HOST_LOSS_UNKNOWN",read_or_resume:false})&&m.actual_native_result===null&&m.actual_maintenance===null,"unknown8810 and no actual outcome invented");
 const frames=I.files["hosted/log_frames.py"],decode=I.files["hosted/decode_job_logs.js"],nativeExport=I.files["hosted/export_new_evidence_logs.py"];
 need(frames.includes("MAX_RAW=18*1024*1024")&&frames.includes("MAX_ENCODED=24*1024*1024")&&frames.includes("MAX_FILES=128")&&frames.includes("CHUNK=12000"),"bounded raw/Base64 transport");
 for(const fragment of ['Caller-supplied actual run identity','Complete begin/end markers required','Unique transport','No omitted or extra chunks','Exact ordered chunk sequence','Exact chunk SHA256','Complete raw member ','Exact complete transport totals','Only the two new targets and their actual gate evidence'])need(decode.includes(fragment),"decoder requires "+fragment);
 need(nativeExport.includes("assert len(files)<=22")&&nativeExport.includes("new_raw_objects/")&&!nativeExport.includes("provider_custody_inventory")&&!nativeExport.includes("GITHUB_TOKEN"),"new-target-only export allowlist");
 need(m.native_actions===0&&m.ref_mutations===0&&m.accepted_provider_compilations===0&&m.accepted_provider_replays===0,"static review boundaries");
 return {schema:"p196.hosted-v2.independent-static-checks.v1",passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,python_executions:0,proof_actions:0,ref_actions:0};
}
