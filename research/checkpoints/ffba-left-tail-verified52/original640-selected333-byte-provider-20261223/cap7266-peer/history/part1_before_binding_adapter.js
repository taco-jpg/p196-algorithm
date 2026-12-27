function(F,H,provided){
 const checks=[],evidence={};const check=(name,pass,detail)=>checks.push({name,pass:Boolean(pass),...(detail===undefined?{}:{detail})});
 const stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;
 const eq=(name,a,b)=>check(name,JSON.stringify(stable(a))===JSON.stringify(stable(b)));
 const pin=(name,t,id)=>{const got=H.id(t);eq(name+".bytes",got.bytes,id.bytes);eq(name+".sha256",got.sha256,id.sha256);eq(name+".git",got.git_blob,id.git_blob??id.git_blob_computed??id.actual_git_blob);};
 const J=p=>JSON.parse(F[p]),source=F["copy_original640_selected333.py"],oldSource=F["history/copy_original639_selected321.py"],spec=J("copy640_spec.json"),oldSpec=J("history/copy639_spec.json");
 eq("author_files",Object.keys(F).length,40);
 eq("standalone_author_report",F["author_report.json"],provided.report);
 eq("standalone_author_binding",F["AUTHOR_BINDING.json"],provided.binding);
 const manifest=J("MANIFEST.json"),binding=J("AUTHOR_BINDING.json"),inputs=J("INPUT_MANIFEST.json");
 eq("manifest_exact_paths",manifest.files.map(r=>r.path).sort(),Object.keys(F).filter(p=>!["MANIFEST.json","AUTHOR_BINDING.json"].includes(p)).sort());
 eq("binding_exact_paths",binding.files.map(r=>r.path).sort(),Object.keys(F).filter(p=>p!=="AUTHOR_BINDING.json").sort());
 for(const r of manifest.files)pin("manifest."+r.path,F[r.path],r);
 for(const r of binding.files)pin("binding."+r.path,F[r.path],r);
 for(const r of inputs.files)pin("runtime_input."+r.path,F[r.path],r);
 for(const [p,id]of Object.entries(spec.input_pins))pin("spec_input."+p,F[p],id);
 eq("input_ast_paths",inputs.python_asts,["copy_original640_selected333.py","historical_inventory_downloader.py"]);
 pin("subject_source",source,provided.source);
 pin("subject_specification",F["copy640_spec.json"],provided.specification);
 const priorProvider=J("adopted_peers/provider321_cap5021_review.json"),priorControls=J("adopted_peers/native640_cap9920_review.json");
 pin("adopted_provider_source",oldSource,priorProvider.subject.source);
 pin("adopted_provider_spec",F["history/copy639_spec.json"],priorProvider.subject.specification);
 pin("adopted_provider_report",F["adopted_peers/provider321_cap5021_review.json"],J("adopted_peers/provider321_cap5021_binding.json").report);
 pin("adopted_controls_report",F["adopted_peers/native640_cap9920_review.json"],J("adopted_peers/native640_cap9920_binding.json").report);
 for(const [name,path]of Object.entries({
  "target_plan.json":"original640_target_plan.json","provider_catalog.json":"original640_provider_catalog.json",
  "run_new_targets.py":"evidence/original_run_new_targets.py.txt","restore_runtime36.py":"evidence/original_restore_runtime36.py.txt",
  "workflow.template.yml.txt":"evidence/original_workflow.yml.txt"
 }))pin("executed640."+name,F[path],priorControls.subject.executable_pins[name]);
 const delta=J("source_delta.json");pin("delta_old",oldSource,delta.old);pin("delta_new",source,delta.current);
 let forward=oldSource;const replacements=[...delta.simultaneous_replacements].sort((a,b)=>b.offset-a.offset);
 eq("simultaneous_replacement_count",replacements.length,114);
 for(const [i,r]of replacements.entries()){
  eq("source_delta.old_span."+i,forward.slice(r.offset,r.offset+r.before.length),r.before);
  forward=forward.slice(0,r.offset)+r.after+forward.slice(r.offset+r.before.length);
 }
 const intermediate=forward;
 eq("structural_patch_count",delta.structural_patches.length,8);
 eq("structural_patch_occurrences",delta.structural_patches.reduce((n,r)=>n+r.count,0),9);
 for(const [i,r]of delta.structural_patches.entries()){
  eq("source_delta.structural_count."+i,forward.split(r.before).length-1,r.count);
  forward=forward.split(r.before).join(r.after);
 }
 eq("whole_source_forward",forward,source);
 let inverse=source;
 for(const [i,r]of [...delta.structural_patches].reverse().entries()){
  eq("source_delta.reverse_structural_count."+i,inverse.split(r.after).length-1,r.count);
  inverse=inverse.split(r.after).join(r.before);
 }
 eq("whole_source_intermediate_inverse",inverse,intermediate);
 let shift=0;const offsets=[...delta.simultaneous_replacements].sort((a,b)=>a.offset-b.offset).map(r=>{const row={...r,current_offset:r.offset+shift};shift+=r.after.length-r.before.length;return row;});
 for(const [i,r]of [...offsets].reverse().entries()){
  eq("source_delta.current_span."+i,inverse.slice(r.current_offset,r.current_offset+r.after.length),r.after);
  inverse=inverse.slice(0,r.current_offset)+r.before+inverse.slice(r.current_offset+r.after.length);
 }
 eq("whole_source_inverse",inverse,oldSource);
 evidence.source_inverse={forward_exact:forward===source,inverse_exact:inverse===oldSource,replacement_count:114,structural_patches:8,structural_occurrences:9,adjusted_offsets:offsets};
 const functions=text=>{const m=[...text.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};for(let i=0;i<m.length;i++){const z=i+1<m.length?m[i+1].index:text.indexOf('\nif __name__',m[i].index);out[m[i][1]]=text.slice(m[i].index,z<0?text.length:z).trimEnd();}return out;};
 const now=functions(source),old=functions(oldSource);
 eq("function_count",Object.keys(now).length,12);eq("function_order",Object.keys(now),["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error","verify_inputs","copy_selected_member","copy640","main"]);
 const utilities=["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"];
 for(const n of utilities)eq("literal_utility."+n,now[n],old[n]);
 eq("copy_selected_only_cap",now.copy_selected_member,old.copy_selected_member.replace('<= 643, "Selected body-open cap"','<= 667, "Selected body-open cap"'));
 eq("main_only_dispatch",now.main,old.main.replace("return copy639(packet, work)","return copy640(packet, work)"));
 evidence.function_bindings=Object.entries(now).map(([name,text])=>({name,old_name:name==="copy640"?"copy639":name,current:H.id(text),prior:H.id(old[name==="copy640"?"copy639":name]),literal:text===old[name==="copy640"?"copy639":name]}));
 check("one_download_site",(source.match(/\.download_artifact\(/g)||[]).length===1);
 check("one_selected_body_open_site",(source.match(/archive\.open\(/g)||[]).length===1);
 check("no_extraction_or_native_shell",!/\b(?:extractall|extract|subprocess|Popen|os\.system|os\.execv|eval)\s*\(/.test(source));
 check("single_zip_context",source.includes("with zipfile.ZipFile(download) as archive:"));
 check("bytecode_disabled",source.includes("sys.dont_write_bytecode = True"));
 check("exclusive_output_create",now.copy_selected_member.includes('destination.open("xb")'));
 check("all_headers_precede_body_resolution",now.copy640.indexOf('for info in infos:')<now.copy640.indexOf('expected_members ='));
 check("all_resolution_precedes_body_copy",now.copy640.indexOf('require(len(resolved) == 667')<now.copy640.indexOf('for row in selected:'));
 check("whole_expanded_cap",now.copy640.includes("expanded += info.file_size")&&now.copy640.includes("require(expanded <= MAX_ARCHIVE_EXPANDED"));
 check("one_common_observed_prefix",now.copy640.includes('current_prefix == prefix')&&now.copy640.includes('len(matches) == 1'));
 check("fresh_canonical_disjoint_work",now.main.includes("not work.exists()")&&now.main.includes("packet not in work.parents and work not in packet.parents"));
 check("partial_manifest_retained",now.copy640.includes('selected333_members.partial.json')&&now.copy640.includes("finally:"));
 check("receipt_always_after_caught_path",now.copy640.includes('(work / "copy640_receipt.json").write_bytes(encoded(receipt))'));
 check("nested_archive_not_opened",now.copy640.includes("runtime=True")&&!source.includes("ZipFile(destination"));
 check("postcopy_whole_archive_digest",now.copy640.includes('require(file_sha(download) == ARTIFACT_SHA, "Copied whole ZIP changed")'));
 check("readonly_destination_hash",now.copy_selected_member.includes("destination.chmod(0o444)")&&now.copy_selected_member.includes('file_sha(destination) == expected["sha256"]'));
 return {checks,evidence,context:{source,spec,oldSpec,priorProvider,priorControls}};
}
