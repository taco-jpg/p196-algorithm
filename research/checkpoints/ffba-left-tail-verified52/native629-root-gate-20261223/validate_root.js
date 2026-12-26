function gate629(M,O,H,expectedCore,independentClosure,repair,base61){
const checks=[];function ck(id,pass,detail){checks.push({id,pass:!!pass,detail});}
function normalized(x){return Array.isArray(x)?x.map(normalized):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,normalized(x[k])])):x;}
const eq=(a,b)=>JSON.stringify(normalized(a))===JSON.stringify(normalized(b));
const C=M.sections.controls.files,P=M.sections.provider.files,A=M.sections.preparation.files,OC=O.sections.controls.files,OP=O.sections.provider.files;
const plan=JSON.parse(C["target_plan.json"]),old=JSON.parse(OC["target_plan.json"]),core=JSON.parse(C["core628.json"]),closure=JSON.parse(C["accepted293_closure.json"]),selected=JSON.parse(P["selected293_pairs.json"]);
ck("exact_core628",C["core628.json"]===expectedCore&&core.pairs.length===628&&core.accepted_count===628,null);
ck("fixed25_105",plan.targets.length===25&&plan.targets.reduce((n,x)=>n+x.expected_audits.length,0)===105,null);
ck("first_repaired2bd5",C[plan.targets[0].source_file]===repair&&plan.targets[0].source_sha256==="2bd5d0260f88e7690934cca2d164ca5a6f58c41a1aa124ad3dc2f6a778558555",null);
ck("remaining24_literal_records",eq(plan.targets.slice(1),old.targets.slice(2)),null);
ck("root_independent293_closure",eq(closure.pairs,independentClosure),null);
const am=new Map(core.pairs.map((x,i)=>[x.module,{...x,ordinal:i+1}])),seen=new Set(),targetSet=new Set(plan.targets.map(x=>x.module));
for(const t of plan.targets){
 const s=C[t.source_file],scan=H.inspectLeanSource(s);
 ck("source_bytes_hash_git:"+t.module,H.utf8(s).length===t.source_bytes&&H.sha256(s)===t.source_sha256&&H.gitBlobOfText(s,H.utf8)===t.source_git_blob,null);
 ck("imports_audits_bodies:"+t.module,eq(scan.imports,t.direct_imports)&&eq(scan.audits,t.expected_audits)&&Object.keys(scan.declarations).length===t.theorem_body_count,null);
 ck("fresh_order:"+t.module,!am.has(t.module)&&!seen.has(t.module)&&t.direct_imports.every(m=>!m.startsWith("P196.")||am.has(m)||seen.has(m)),null);
 if(seen.size)ck("unchanged_source:"+t.module,s===OC[t.source_file],null);seen.add(t.module);
}
const reach=new Set();function visit(m){if(!m.startsWith("P196.")||targetSet.has(m)||reach.has(m))return;const x=am.get(m);if(!x)throw Error("Missing import:"+m);reach.add(m);x.imports.forEach(visit);}plan.targets.forEach(t=>t.direct_imports.forEach(visit));
ck("recomputed_exact293",reach.size===293&&closure.pairs.every(x=>reach.has(x.module)),null);
ck("selected586_and587_exact_bytes",selected.length===293&&selected.reduce((n,x)=>n+x.source.bytes+x.object.bytes,0)===185330882&&185330882+plan.runtime.zip_bytes===745747460,null);
for(const x of selected){const a=am.get(x.module);ck("tuple:"+x.module,a&&a.ordinal===x.ordinal&&a.source_sha256===x.source_sha256&&a.object_sha256===x.object_sha256&&eq(a.imports,x.imports),x.ordinal);ck("member_path:"+x.module,x.source.archive_suffix==="p196_native628_target_pairs_remaining/lean/"+x.source.relative&&x.object.archive_suffix==="p196_native628_target_pairs_remaining/lean/"+x.object.relative&&x.source.full_archive_member===null&&x.object.full_archive_member===null,null);}
for(const f of ["validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py","action_pins.json"])ck("unchanged_program:"+f,C[f]===OC[f],H.sha256(C[f]));
ck("provider_downloader_literal",P["historical_inventory_downloader.py"]===OP["historical_inventory_downloader.py"],null);
ck("all_native_resources_literal",eq(plan.resources,old.resources),plan.resources);
const d=JSON.parse(A["execution_delta.json"]);
function apply(s,delta,invert){const lines=s.match(/[^\n]*\n|[^\n]+$/g)||[];for(const e of delta.edits){if(lines[e.line-1]!==e[invert?"after":"before"])throw Error("Line delta:"+e.line);lines[e.line-1]=e[invert?"before":"after"];}return lines.join("");}
for(const f of ["run_new_targets.py","restore_runtime36.py"]){ck("whole_forward:"+f,apply(OC[f],d.files[f],false)===C[f],d.files[f].edits.length);ck("whole_inverse:"+f,apply(C[f],d.files[f],true)===OC[f],null);}
const pd=JSON.parse(P["source_delta.json"]).line_inverse;
ck("provider_forward",apply(OP["copy_original627_selected292.py"],pd,false)===P["copy_original628_selected293.py"],pd.edits.length);
ck("provider_inverse",apply(P["copy_original628_selected293.py"],pd,true)===OP["copy_original627_selected292.py"],null);
const wf=C["workflow.template.yml.txt"],excluded=JSON.parse(A["upload_exclusion.json"]),line=excluded.workflow_exact_exclusion_line;
ck("single exact enclosing archive exclusion",wf.split(line).length===2&&!line.includes("*")&&line===("            !$"+"{{ runner.temp }}/p196_native629_original628_copy293/P196_Original628_52006601934.zip\n"),null);
ck("workflow full forward",apply(OC["workflow.template.yml.txt"],d.files["workflow.template.yml.txt"],false)===wf,null);
ck("workflow full inverse",apply(wf,d.files["workflow.template.yml.txt"],true)===OC["workflow.template.yml.txt"],null);
ck("exclusion actual download",P["copy_original628_selected293.py"].includes(excluded.provider_code_destination)&&plan.paths.provider_work_children.original628===excluded.provider_work_child,null);
ck("exclusion retention only",!excluded.deletion&&!excluded.input_authentication_changes&&excluded.retained_original_artifact.id===17935010808,null);
ck("runtime same historical body",plan.providers[0].runtime_archive.archive_suffix==="p196_native628_original627_copy292/runtime/P196_Completion36_Runtime_51818078399.zip"&&plan.runtime.zip_sha256===old.runtime.zip_sha256,null);
const q=plan.providers[0].receipt_expected,b=JSON.parse(P["transport_bound_authorization.json"]);
ck("exact original628 artifact",q.artifact_id===17935010808&&q.artifact_run_id===52006601934&&q.expected_zip_bytes===934934469&&q.expected_zip_sha256==="e0eaf770eb414f56177a238140c9848a76e8745b5937f3d4f5e2db005df40d18",null);
ck("transport cap exact",b.max_expanded_member_bytes===934934469&&b.selected_member_bodies===587&&b.selected_total_bytes===745747460&&b.proof_member_max_bytes===67108864&&b.max_members===10000,null);
const inv=JSON.parse(C["inherited61_workflow_inventory.json"]);
ck("actual inherited61 authority",inv.count===61&&inv.files.length===61&&base61.count===61&&inv.commit==="1a2dbb05dd62e7144a6ae48383cf6a992833db68",null);
for(const r of base61.files){const got=inv.files.find(x=>x.path===r.path);ck("live base workflow:"+r.path,got&&got.git_blob===r.git_blob&&got.bytes===r.bytes,null);}
ck("no inherited628 added",!inv.files.some(x=>x.path.includes("native628")),null);
ck("no_accepted_replay",!plan.acceptance.automatic_catalog_append&&!plan.acceptance.recompile_accepted&&!plan.acceptance.replay_accepted&&!plan.acceptance.accepted_compile_or_checker_targets.length,null);
ck("actual1a2dbb_base",plan.scope_revision.proposed_parent==="1a2dbb05dd62e7144a6ae48383cf6a992833db68",null);
for(const r of M.binding.files){const s=M.sections[r.section].files[r.path];ck("packet_binding:"+r.section+"/"+r.path,H.sha256(s)===r.sha256&&H.utf8(s).length===r.bytes&&H.gitBlobOfText(s,H.utf8)===r.computed_git_blob,null);}
return {schema:"p196-native629-independent-root-gate/v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),scope:{targets:25,audits:105,accepted_pairs:293},native:0,original_endpoint:0};
}

