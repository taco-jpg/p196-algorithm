function gate628(M,O,H,expectedCore,independentClosure,repair){
const checks=[];function ck(id,pass,detail){checks.push({id,pass:!!pass,detail});}
function normalized(x){return Array.isArray(x)?x.map(normalized):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,normalized(x[k])])):x;}
const eq=(a,b)=>JSON.stringify(normalized(a))===JSON.stringify(normalized(b));
const C=M.sections.controls.files,P=M.sections.provider.files,A=M.sections.preparation.files,OC=O.sections.controls.files,OP=O.sections.provider.files;
const plan=JSON.parse(C["target_plan.json"]),old=JSON.parse(OC["target_plan.json"]),core=JSON.parse(C["core627.json"]),closure=JSON.parse(C["accepted292_closure.json"]),selected=JSON.parse(P["selected292_pairs.json"]);
ck("exact_core627",C["core627.json"]===expectedCore&&core.pairs.length===627&&core.accepted_count===627,null);
ck("fixed26_107",plan.targets.length===26&&plan.targets.reduce((n,x)=>n+x.expected_audits.length,0)===107,null);
ck("first_repaired567c",C[plan.targets[0].source_file]===repair&&plan.targets[0].source_sha256==="567c25f926138a4eb689d61c98c3c5d0ff290ecc8dbb04ec9bd866e3f2ed651c",null);
ck("remaining25_literal_records",eq(plan.targets.slice(1),old.targets.slice(2)),null);
ck("root_independent292_closure",eq(closure.pairs,independentClosure),null);
const am=new Map(core.pairs.map((x,i)=>[x.module,{...x,ordinal:i+1}])),seen=new Set(),targetSet=new Set(plan.targets.map(x=>x.module));
for(const t of plan.targets){
 const s=C[t.source_file],scan=H.inspectLeanSource(s);
 ck("source_bytes_hash_git:"+t.module,H.utf8(s).length===t.source_bytes&&H.sha256(s)===t.source_sha256&&H.gitBlobOfText(s,H.utf8)===t.source_git_blob,null);
 ck("imports_audits_bodies:"+t.module,eq(scan.imports,t.direct_imports)&&eq(scan.audits,t.expected_audits)&&Object.keys(scan.declarations).length===t.theorem_body_count,null);
 ck("fresh_order:"+t.module,!am.has(t.module)&&!seen.has(t.module)&&t.direct_imports.every(m=>!m.startsWith("P196.")||am.has(m)||seen.has(m)),null);
 if(seen.size)ck("unchanged_source:"+t.module,s===OC[t.source_file],null);seen.add(t.module);
}
const reach=new Set();function visit(m){if(!m.startsWith("P196.")||targetSet.has(m)||reach.has(m))return;const x=am.get(m);if(!x)throw Error("Missing import:"+m);reach.add(m);x.imports.forEach(visit);}plan.targets.forEach(t=>t.direct_imports.forEach(visit));
ck("recomputed_exact292",reach.size===292&&closure.pairs.every(x=>reach.has(x.module)),null);
ck("selected584_and585_exact_bytes",selected.length===292&&selected.reduce((n,x)=>n+x.source.bytes+x.object.bytes,0)===181483281&&181483281+plan.runtime.zip_bytes===741899859,null);
for(const x of selected){const a=am.get(x.module);ck("tuple:"+x.module,a&&a.ordinal===x.ordinal&&a.source_sha256===x.source_sha256&&a.object_sha256===x.object_sha256&&eq(a.imports,x.imports),x.ordinal);ck("member_path:"+x.module,x.source.archive_suffix==="p196_native627_trailing_pairs_remaining/lean/"+x.source.relative&&x.object.archive_suffix==="p196_native627_trailing_pairs_remaining/lean/"+x.object.relative&&x.source.full_archive_member===null&&x.object.full_archive_member===null,null);}
for(const f of ["validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py","action_pins.json"])ck("unchanged_program:"+f,C[f]===OC[f],H.sha256(C[f]));
ck("provider_downloader_literal",P["historical_inventory_downloader.py"]===OP["historical_inventory_downloader.py"],null);
ck("all_native_resources_literal",eq(plan.resources,old.resources),plan.resources);
const d=JSON.parse(A["execution_delta.json"]);
function apply(s,delta,invert){const lines=s.match(/[^\n]*\n|[^\n]+$/g)||[];for(const e of delta.edits){if(lines[e.line-1]!==e[invert?"after":"before"])throw Error("Line delta:"+e.line);lines[e.line-1]=e[invert?"before":"after"];}return lines.join("");}
for(const f of ["run_new_targets.py","restore_runtime36.py"]){ck("whole_forward:"+f,apply(OC[f],d.files[f],false)===C[f],d.files[f].edits.length);ck("whole_inverse:"+f,apply(C[f],d.files[f],true)===OC[f],null);}
const pd=JSON.parse(P["source_delta.json"]).line_inverse;
ck("provider_forward",apply(OP["copy_original624_selected291.py"],pd,false)===P["copy_original627_selected292.py"],pd.edits.length);
ck("provider_inverse",apply(P["copy_original627_selected292.py"],pd,true)===OP["copy_original624_selected291.py"],null);
const wf=C["workflow.template.yml.txt"],excluded=JSON.parse(A["upload_exclusion.json"]),line=excluded.workflow_exact_exclusion_line,without=wf.replace(line,""),wd=d.files["workflow.template.yml.txt"].metadata_line_inverse_before_single_insertion;
ck("single_exact_upload_exclusion",wf.split(line).length===2&&!line.includes("*")&&line===("            !$"+"{{ runner.temp }}/p196_native628_original627_copy292/P196_Original627_52000184635.zip\n"),null);
ck("workflow_forward",apply(OC["workflow.template.yml.txt"],wd,false)===without,null);
ck("workflow_inverse",apply(without,wd,true)===OC["workflow.template.yml.txt"],null);
ck("exclusion_same_download",P["copy_original627_selected292.py"].includes(excluded.provider_code_destination)&&plan.paths.provider_work_children.original627===excluded.provider_work_child,null);
ck("exclusion_only_retention",!excluded.deletion&&!excluded.input_authentication_changes&&excluded.retained_original_artifact.id===17931748875,null);
ck("historical_runtime_suffix",plan.providers[0].runtime_archive.archive_suffix==="p196_native627_original624_copy291/runtime/P196_Completion36_Runtime_51818078399.zip"&&plan.runtime.zip_sha256===old.runtime.zip_sha256,null);
const q=plan.providers[0].receipt_expected,b=JSON.parse(P["transport_bound_authorization.json"]);
ck("exact_enclosing_artifact",q.artifact_id===17931748875&&q.artifact_run_id===52000184635&&q.expected_zip_bytes===4794640486&&q.expected_zip_sha256==="3a38b6b211b7a5e87d724cb895c703a0cec59622d2b148f441ff38f96f7e22c8",null);
ck("exact_named_transport_bounds",b.max_expanded_member_bytes===4794640486&&b.selected_member_bodies===585&&b.selected_total_bytes===741899859&&b.proof_member_max_bytes===67108864&&b.max_members===10000,null);
ck("no_accepted_replay",!plan.acceptance.automatic_catalog_append&&!plan.acceptance.recompile_accepted&&!plan.acceptance.replay_accepted&&!plan.acceptance.accepted_compile_or_checker_targets.length,null);
ck("d95_base",plan.scope_revision.proposed_parent==="d95e1b7c0e3ec1a0664f20aec93e164d81bbf1b5",null);
for(const r of M.binding.files){const s=M.sections[r.section].files[r.path];ck("packet_binding:"+r.section+"/"+r.path,H.sha256(s)===r.sha256&&H.utf8(s).length===r.bytes&&H.gitBlobOfText(s,H.utf8)===r.computed_git_blob,null);}
return {schema:"p196-native628-independent-root-gate/v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),scope:{targets:26,audits:107,accepted_pairs:292},native:0,original_endpoint:0};
}
