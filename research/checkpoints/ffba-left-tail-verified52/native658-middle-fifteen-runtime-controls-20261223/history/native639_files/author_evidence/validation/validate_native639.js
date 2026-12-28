(function validateNative639(H,D,oldMap,files,edits,root){
 const results=[],ck=(name,ok)=>results.push({name,pass:!!ok}),J=x=>JSON.stringify(x),json=p=>JSON.parse(files[p]),old=oldMap.files;
 const p=json("target_plan.json"),op=JSON.parse(old["target_plan.json"]),core=json("core654.json"),closure=json("accepted320_closure.json"),catalog=json("provider_catalog.json"),selection=json("source_selection.json");
 ck("accepted654",core.accepted_count===654&&core.pairs.length===654&&p.accepted_catalog_unchanged===654);
 ck("authority.core.literal",files["core654.json"]===old["core654.json"]);
 for(const path of ["accepted320_closure.json","provider_catalog.json","provider_inputs/original637.json","adopted_authority/current_native_acceptance.json","audits/COMPLETE_QUALIFICATION_REVIEW.json","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py","action_pins.json"])ck("literal."+path,files[path]===old[path]);
 ck("provider.exact_same_record",J(p.providers)===J(op.providers));
 ck("runtime.exact_same_record",J(p.runtime)===J(op.runtime));
 ck("resources.exact_same_record",J(p.resources)===J(op.resources));
 ck("builder.exact_same_record",J(p.builder)===J(op.builder));
 ck("acceptance.exact_same_record",J(p.acceptance)===J(op.acceptance));
 ck("provider.catalog_reference",J(p.provider_catalog)===J(op.provider_catalog));
 ck("scope39",p.targets.length===39&&new Set(p.targets.map(t=>t.module)).size===39);
 ck("scope423",p.targets.reduce((n,t)=>n+t.theorem_body_count,0)===423);
 ck("scope239",p.targets.reduce((n,t)=>n+t.expected_audits.length,0)===239);
 ck("scope727539",p.targets.reduce((n,t)=>n+t.source_bytes,0)===727539);
 ck("selection.records",J(selection.targets)===J(p.targets)&&selection.source_bytes===727539&&selection.accepted_count===654);
 const authority=new Map(core.pairs.map((r,i)=>[r.module,{ordinal:i+1,...r}]));
 const pairs=closure.pairs,emitted=new Set(),reachable=new Set(),prior=new Set();
 ck("closure320",pairs.length===320&&new Set(pairs.map(r=>r.module)).size===320);
 for(const r of pairs){
  const a=authority.get(r.module);ck("tuple."+r.ordinal+".module",!!a);
  for(const key of ["ordinal","imports","source_sha256","object_sha256"])ck("tuple."+r.ordinal+"."+key,a&&J(r[key])===J(a[key]));
  ck("tuple."+r.ordinal+".topological",r.imports.filter(x=>x.startsWith("P196.")).every(x=>emitted.has(x)));
  emitted.add(r.module);
 }
 function visit(module){if(!module.startsWith("P196.")||reachable.has(module))return;const a=authority.get(module);if(!a)throw Error("Missing accepted dependency "+module);reachable.add(module);for(const child of a.imports)visit(child);}
 const sourceDetails=[];
 for(let i=0;i<p.targets.length;i++){
  const t=p.targets[i],o=op.targets[i],s=files[t.source_file],f=D.sourceFacts(s),h=H.id(s),of=D.sourceFacts(old[o.source_file]);
  ck("target."+i+".order",t.module===o.module&&t.source_file===o.source_file);
  ck("target."+i+".source_pin",h.bytes===t.source_bytes&&h.sha256===t.source_sha256&&h.git_blob===t.source_git_blob);
  ck("target."+i+".imports",J(f.imports)===J(t.direct_imports)&&J(t.direct_imports)===J(o.direct_imports));
  ck("target."+i+".body_count",f.bodies.length===t.theorem_body_count&&t.theorem_body_count===o.theorem_body_count);
  ck("target."+i+".audits_literal",J(t.expected_audits)===J(o.expected_audits)&&J(f.audits)===J(of.audits)&&f.audits.length===t.expected_audits.length);
  ck("target."+i+".options",J(f.settings)===J(of.settings)&&f.settings.includes("set_option maxHeartbeats 4000000"));
  ck("target."+i+".not_accepted",!authority.has(t.module)&&!prior.has(t.module));
  ck("target."+i+".no_holes_or_extra_native",!/\b(sorry|admit|axiom|native_decide)\b|^#eval\b/m.test(D.maskLean(s,true)));
  if(i){ck("target."+i+".entire_record_literal",J(t)===J(o));ck("target."+i+".source_literal",s===old[o.source_file]);}
  else{
   const delta=json("repairs/opening_rows_7f4c_exact_delta.json"),r=delta.replacement;
   ck("target0.forward",old[o.source_file].replace(r.old,r.replacement)===s);
   ck("target0.inverse",s.replace(r.replacement,r.old)===old[o.source_file]);
   ck("target0.headers26",f.declarations.length===26&&f.declarations.every((d,k)=>d.header===of.declarations[k].header));
   ck("target0.one_body",f.declarations.filter((d,k)=>d.complete!==of.declarations[k].complete).map(d=>d.name).join()==="opening_source_rows");
  }
  for(const dep of t.direct_imports)if(dep.startsWith("P196.")&&!prior.has(dep))visit(dep);
  prior.add(t.module);
  const review=t.source_review,body=files[review.path],rh=body&&H.id(body);
  ck("target."+i+".full_peer",rh&&rh.bytes===review.bytes&&rh.sha256===review.sha256&&rh.git_blob===review.git_blob);
  sourceDetails.push({position:i+1,module:t.module,...h,bodies:f.bodies.length,audits:f.audits.length});
 }
 ck("minimal320closure",reachable.size===320&&J([...reachable].sort())===J([...emitted].sort()));
 ck("catalog320",catalog.union_pairs===320&&catalog.selected_pairs===320&&catalog.excluded_superset_modules.length===0&&catalog.providers.original637.length===320);
 let proofBytes=0;
 for(const r of catalog.providers.original637){
  const a=authority.get(r.module);ck("provider_tuple."+r.ordinal,!!a&&["imports","source_sha256","object_sha256"].every(k=>J(r[k])===J(a[k])));
  for(const k of ["source","object"]){const x=r[k];proofBytes+=x.bytes;ck("provider_member."+r.ordinal+"."+k,x.sha256===r[k+"_sha256"]&&x.bytes>0&&x.mode==="0444"&&x.relative===r.module.replaceAll(".","/")+(k==="source"?".lean":".olean"));}
 }
 ck("proof_bytes",proofBytes===234989556&&p.provider_catalog.selected_bytes===proofBytes);
 ck("runtime_total",p.runtime.zip_bytes===560416578&&proofBytes+p.runtime.zip_bytes===795406134);
 ck("provider_input_manifest",H.sha256(files[p.providers[0].input_manifest_file])===p.providers[0].input_manifest_sha256);
 ck("provider_path_literal",p.providers[0].packet_directory==="original637-selected320-byte-provider-20261223"&&p.providers[0].script==="copy_original637_selected320.py");
 ck("provider_script_pin_literal",p.providers[0].script_sha256==="e37871f5c839b2bd545cf1e930b5e52cdcb83520e6c8ddc3c2621b12b67259c5");
 ck("historical_runtime_suffix_literal",p.providers[0].runtime_archive.archive_suffix==="p196_native637_original636_copy318/runtime/P196_Completion36_Runtime_51818078399.zip");
 for(const path of ["run_new_targets.py","restore_runtime36.py","validate_static.py","workflow.template.yml.txt"]){
  let forward=old[path];for(const e of edits.filter(e=>e.path===path)){ck("patch_count."+path+"."+e.before,forward.split(e.before).length-1===e.occurrences);forward=forward.split(e.before).join(e.after);}
  ck("whole_forward."+path,forward===files[path]);
  let reverse=files[path];for(const e of edits.filter(e=>e.path===path).reverse())reverse=reverse.split(e.after).join(e.before);
  ck("whole_inverse."+path,reverse===old[path]);
 }
 const planHash=H.sha256(files["target_plan.json"]);
 ck("harness_plan_pin",files["run_new_targets.py"].includes('PLAN_SHA = "'+planHash+'"'));
 ck("runtime_plan_pin",files["restore_runtime36.py"].includes('PLAN_SHA = "'+planHash+'"'));
 const workflow=files["workflow.template.yml.txt"],manifest=json("controls_manifest.json");
 ck("manifest_sha_in_workflow",workflow.includes("--manifest-sha "+H.sha256(files["controls_manifest.json"])));
 for(const r of manifest.files){const b=files[r.path];ck("manifest."+r.path,typeof b==="string"&&H.utf8(b).length===r.bytes&&H.sha256(b)===r.sha256);}
 ck("six_ast_controls",J(manifest.python_asts)===J(JSON.parse(old["controls_manifest.json"]).python_asts));
 ck("upload_exclusion",J(p.upload_only_exclusions)===J(["p196_native639_original637_copy320/P196_Original637_52046888282.zip"])&&J(manifest.upload_only_exclusions)===J(p.upload_only_exclusions));
 ck("workflow_exclusion",workflow.includes("!"+'$'+"{{ runner.temp }}/"+p.upload_only_exclusions[0]));
 ck("workflow_fresh_branch",workflow.includes("ci/ffba-opening-rows-repair639-20261223")&&!workflow.includes("repair638"));
 ck("fresh_roots",p.paths.preflight_work_child==="p196_native639_preflight"&&p.paths.provider_work_children.original637==="p196_native639_original637_copy320"&&p.paths.runtime_work_child==="p196_native639_runtime36_restore"&&p.paths.new_target_work_child==="p196_native639_opening_rows_remaining");
 ck("base_pin",p.base_authority.commit===root.commit&&p.base_authority.tree===root.tree&&p.scope_revision.proposed_parent===root.commit);
 const inv=json("inherited_workflow_inventory.json");ck("actual70base",inv.base_commit===root.commit&&inv.count===70&&inv.files.length===70&&inv.workflow639_absent===true);
 ck("old638_workflow_literal",inv.executed638_added_workflow.git_blob===H.git(old["workflow.template.yml.txt"]));
 const intake=json("root_authority/original638_terminal_checkpoint.json");
 ck("root55_intake_adopted",intake.checks.length===55&&intake.checks.every(c=>c.pass));
 ck("root_zero_prefix",intake.accepted.before===654&&intake.accepted.after===654&&intake.accepted.new_pairs===0&&intake.unattempted_targets.length===38);
 ck("root_closed_once",intake.original.console_acquisitions===1&&intake.original.candidate==="addf9497cbb266c07f12e42f901d892934988376");
 ck("root_failed_source",intake.failure.source_sha256===op.targets[0].source_sha256);
 const repairPeer=json("adopted_peers/opening_7f4c_tail102_review.json");
 ck("tail102_adopted",repairPeer.validation.static_checks===102&&repairPeer.validation.all_pass&&repairPeer.subject.sha256===p.targets[0].source_sha256);
 const cap=json("adopted_peers/native638_cap2360_review.json"),env=json("adopted_peers/native638_env6858_review.json");
 ck("prior_cap2360",cap.validation.total===2360&&cap.validation.failed===0);
 ck("prior_env6858",env.validation.total_current_checks===6858&&env.validation.all_pass===true);
 return{schema:"p196-native639-static-author-validation/v1",checks:results.length,passed:results.filter(r=>r.pass).length,all_pass:results.every(r=>r.pass),failures:results.filter(r=>!r.pass),source_details:sourceDetails,results,subject_execution:false};
})
