function checkOriginalGuard2(c,H){
  const checks=[];
  const canonical=v=>Array.isArray(v)?"["+v.map(canonical).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}":JSON.stringify(v);
  const same=(a,b)=>canonical(a)===canonical(b);
  const test=(label,pass)=>{checks.push({label,pass:!!pass});};
  const eq=(label,a,b)=>test(label,same(a,b));
  const pin=(label,raw,p)=>eq(label,H.textPin(raw),p);
  const parse=x=>JSON.parse(x.raw);
  const body=(raw,name)=>{const start=raw.indexOf("def "+name+"(");if(start<0)return null;const tail=raw.slice(start),m=/\n(?:(?:def|class) |if __name__)/.exec(tail);return tail.slice(0,m?m.index:undefined).trimEnd()+"\n";};
  for(const [name,file] of Object.entries(c.files))pin("file."+name,file.raw,file.pin);
  for(const [name,inv] of [["controller",c.controller_inverse],["workflow",c.workflow_inverse]]){
    const before=c.files["parent_"+name],after=c.files[name];
    eq(name+".before_pin",inv.before,before.pin);eq(name+".after_pin",inv.after,after.pin);
    eq(name+".whole_before",inv.full_before,before.raw);eq(name+".whole_after",inv.full_after,after.raw);
    let forward=before.raw;
    for(const [i,e] of inv.operations.entries()){eq(name+".forward_region."+i,forward.slice(e.offset,e.offset+e.before.length),e.before);forward=forward.slice(0,e.offset)+e.after+forward.slice(e.offset+e.before.length);}
    eq(name+".forward_whole",forward,after.raw);
    let backward=after.raw;
    for(const [i,e] of inv.operations.slice().reverse().entries()){eq(name+".reverse_region."+i,backward.slice(e.offset,e.offset+e.after.length),e.after);backward=backward.slice(0,e.offset)+e.before+backward.slice(e.offset+e.after.length);}
    eq(name+".reverse_whole",backward,before.raw);
  }
  const old=c.files.parent_controller.raw,now=c.files.controller.raw,w=c.files.workflow.raw;
  const oldNames=[...old.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
  const currentNames=[...now.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
  eq("no_shadowed_current_functions",currentNames.length,new Set(currentNames).size);
  eq("one_added_function",currentNames.filter(n=>!oldNames.includes(n)),["restore_original_guard1"]);
  eq("three_changed_functions",oldNames.filter(n=>body(old,n)!==body(now,n)),["activation_guard","validate_inputs","main"]);
  for(const n of c.controller_inverse.preserved_function_names)eq("preserved_function."+n,body(old,n),body(now,n));
  eq("activation_filename_only",body(now,"activation_guard"),body(old,"activation_guard").replace('"original-guard1-ACTIVATE.json"','"original-guard2-ACTIVATE.json"'));
  eq("preserved_failure_tail",now.slice(now.indexOf('if __name__')),old.slice(old.indexOf('if __name__')));
  for(const name of ["validate_inputs","restore_original_guard1","main"])eq("function_component."+name,body(now,name),c.components[name].raw.trimEnd()+"\n");
  for(const [name,file] of Object.entries(c.components))pin("component."+name,file.raw,file.pin);
  const m=parse(c.files.manifest),s=parse(c.files.selection),a=parse(c.files.authority),r=parse(c.files.restoration);
  const oldm=parse(c.files.parent_manifest),b=parse(c.files.batch),cache=parse(c.files.fresh_cache),inventory=parse(c.files.inventory);
  const bundle=parse(c.files.source_bundle),oldbundle=parse(c.files.parent_source_bundle),types=parse(c.files.types),ledger=parse(c.files.consumption);
  eq("controller_manifest_constant",JSON.parse(now.match(/^MANIFEST_PIN=(.*)$/m)[1]),c.files.manifest.pin);
  eq("controller_authority_constant",JSON.parse(now.match(/^AUTHORITY_PIN=(.*)$/m)[1]),c.files.authority.pin);
  eq("workflow_controller_constant",JSON.parse(w.match(/^\s+CONTROLLER_PIN=(.*)$/m)[1]),c.files.controller.pin);
  test("author_disabled",now.includes('PLAN_STATUS="DISABLED_PENDING_ROOT_FREEZE"')&&a.execution_authorized===false&&a.status==="DISABLED_PENDING_ROOT_FREEZE");
  eq("authority_manifest",a.manifest,c.files.manifest.pin);
  eq("selection_pin",m.selection,c.files.selection.pin);
  eq("restoration_pin",m.restoration,c.files.restoration.pin);
  eq("whole_selected_order",m.build_order,s.build_order);
  eq("all_counts",m.counts,s.counts);eq("authority_counts",m.counts,a.counts);
  eq("limits_unchanged",m.limits,oldm.limits);eq("limits_exact",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
  eq("runtime_unchanged",m.runtime,oldm.runtime);
  for(const key of ["selection","counts","historical_dependency_authority","current_consumption_context","restoration"])eq("authority_join."+key,m[key],a[key]);
  eq("review_bindings",a.source_reviews,m.source_reviews);eq("selection_review_bindings",s.source_reviews,m.source_reviews);
  test("source_peers_closed",m.source_reviews.all_selected_source_peers_closed===true);
  eq("prior_7pass_1rejected",b.results.map(x=>x.status),["PASS","PASS","PASS","PASS","PASS","PASS","PASS","REJECTED"]);
  eq("prior_8entries",b.results.map(x=>x.index),[0,1,2,3,4,5,6,7]);
  eq("prior_9uninvoked",b.uninvoked.map(x=>x.index),[8,9,10,11,12,13,14,15,16]);
  for(const u of b.uninvoked)test("prior_uninvoked."+u.index,u.status==="EXPLICIT_UNINVOKED"&&u.compiler_invocations===0);
  eq("prior_dependency_calls",b.dependency_cache_compiler_invocations,8);eq("prior_guard_calls",b.new_guard_source_compiler_invocations,0);eq("prior_type_calls",b.imported_type_audit_compiler_invocations,0);
  eq("prior_head",b.head,"56565d7b06b2dcefe605af6047f0139a7272a8fd");eq("prior_run",b.run_id,52932851288);
  eq("prior_manifest",b.manifest,c.files.parent_manifest.pin);eq("prior_selection",b.selection,c.files.parent_selection.pin);
  eq("restoration_original_manifest",r.original_manifest,c.files.parent_manifest.pin);
  eq("restoration_original_selection",r.original_selection,c.files.parent_selection.pin);
  eq("restoration_batch",r.batch,c.files.batch.pin);
  eq("restoration_inventory",r.original_cloud_inventory,c.files.inventory.pin);
  eq("original_cloud_count",inventory.members.length,81);test("original_cloud_verified",inventory.all_byte_verified===true);
  const memberByPath=new Map(inventory.members.map(x=>[x.path,{git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}]));
  eq("original_cloud_unique",memberByPath.size,81);
  const originalText=new Map(c.receipts.map(x=>[x.path,x]));
  for(const t of c.receipts){pin("original_text_pin."+t.path,t.raw,t.pin);eq("original_text_inventory."+t.path,t.pin,memberByPath.get(t.path));}
  eq("restored_count",r.rows.length,7);eq("original_cache_count",cache.rows.length,7);
  let originalAuditCount=0,objectBytes=0;
  for(const [i,row] of r.rows.entries()){
    eq("restore_index."+i,row.index,i);eq("restore_target."+i,row.original_target,oldm.build_order[i]);
    eq("restore_receipt."+i,row.original_receipt,b.results[i].original);eq("restore_qualification."+i,row.qualified_receipt,b.results[i]);eq("restore_cache_row."+i,row.fresh_cache_row,cache.rows[i]);
    eq("restore_object."+i,row.object,b.results[i].original.candidate_object);eq("restore_cache_object."+i,row.object,cache.rows[i].fresh.object);
    eq("restore_source."+i,row.source,oldm.build_order[i].source);eq("restore_imports."+i,row.imports,oldm.build_order[i].imports);eq("restore_audits."+i,row.audits,oldm.build_order[i].audits);
    test("restore_native_pass."+i,row.original_receipt.status==="PASS"&&row.original_receipt.exit_code===0&&row.qualified_receipt.usable_fresh_object===true);
    eq("restore_original_limits."+i,row.original_receipt.limits,m.limits);
    eq("restore_no_stderr."+i,row.original_receipt.stderr,{bytes:0,sha256:"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"});
    const source=oldbundle.rows.find(x=>x.module===row.module);pin("restore_whole_source."+i,source.full_source,row.source);
    for(const [kind,path] of Object.entries(row.archive_members))eq("restore_member."+i+"."+kind,row.member_pins[kind],memberByPath.get(path));
    const receipt=parse(originalText.get(row.archive_members.receipt)),qualified=parse(originalText.get(row.archive_members.qualified_receipt)),consumed=parse(originalText.get(row.archive_members.consumed)),started=parse(originalText.get(row.archive_members.process_started));
    eq("raw_receipt_projection."+i,receipt,row.original_receipt);eq("raw_qualified_projection."+i,qualified,row.qualified_receipt);
    eq("raw_consumption_target."+i,consumed.target,row.original_target);
    test("raw_entry."+i,consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&consumed.reentry_allowed===false&&started.pid>0&&started.dependency_cache_compiler_invocations===1&&started.new_guard_source_compiler_invocations===0);
    eq("raw_command_options."+i,consumed.command.slice(1,4),["-j","1","-o"]);eq("raw_command_count."+i,consumed.command.length,6);eq("raw_command_source."+i,consumed.command[5],row.original_target.relative_source);
    eq("raw_start_source."+i,started.source,row.source);eq("raw_start_module."+i,started.module,row.module);
    objectBytes+=row.object.bytes;originalAuditCount+=row.audits.length;
  }
  eq("restored_bytes",objectBytes,18150808);eq("original_audits",originalAuditCount,156);
  for(const [key,item] of Object.entries(r.archive_control_members)){eq("control_member."+key,item.pin,memberByPath.get(item.path));eq("control_file."+key,item.pin,c.files[{batch:"batch",fresh_cache:"fresh_cache",manifest:"parent_manifest",selection:"parent_selection"}[key]].pin);}
  eq("artifact_identity",[r.artifact.id,r.artifact.bytes,r.artifact.sha256],[18316990341,6116180,"45fe6f6dafffefaa5e46591d8364ad33c945b9dfcbffa65add228bbf0cfe0c01"]);
  const seen=new Set(r.rows.map(x=>x.module)),entered=new Set(b.results.map(x=>x.source.git_blob)),consumed=new Set(ledger.consumed_source_ids);
  eq("consumed_context_count",consumed.size,803);eq("target_count",m.build_order.length,8);eq("source_bundle_count",bundle.rows.length,8);
  eq("target_ids",a.source_ids,m.build_order.map(x=>x.source.git_blob));eq("dep_ids",a.dependency_cache_source_ids,a.source_ids.slice(0,2));eq("guard_ids",a.new_guard_source_ids,a.source_ids.slice(2));
  let sourceBytes=0,auditCount=0;
  for(const [i,t] of m.build_order.entries()){
    const row=bundle.rows[i],raw=row.full_source;
    pin("source_pin."+i,raw,t.source);eq("source_module."+i,row.module,t.module);eq("source_role."+i,row.role,t.role);
    eq("source_index."+i,t.index,i);eq("source_path."+i,t.relative_source,t.module.replace(/\./g,"/")+".lean");
    const imports=raw.split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).split(/\s+/));
    eq("source_imports."+i,imports,t.imports);test("source_import_closure."+i,imports.every(n=>seen.has(n)||["Lean","Std"].includes(n)));
    eq("source_options."+i,raw.split("\n").filter(x=>x.startsWith("set_option ")),t.options);
    eq("source_audit_commands."+i,raw.split("\n").filter(x=>x.startsWith("#print axioms ")),t.literal_ordered_audits);
    test("no_original_entry_repeat."+i,!entered.has(t.source.git_blob));if(i>=2)test("no_consumed_guard."+i,!consumed.has(t.source.git_blob));
    if(i<6){const u=b.uninvoked.find(x=>x.index===t.original_guard1_index);eq("same_uninvoked_module."+i,u.module,t.module);eq("same_uninvoked_source."+i,u.source,i===0?t.original_uninvoked_source:t.source);}
    seen.add(t.module);sourceBytes+=t.source.bytes;auditCount+=t.audits.length;
  }
  eq("source_bytes",sourceBytes,57454);eq("source_audits",auditCount,68);eq("closed_modules",seen.size,15);
  const inv=c.dfa_inverse,oldDFA=oldbundle.rows.find(x=>x.source.git_blob===inv.before.git_blob).full_source;
  eq("exact_DFA_import_only",bundle.rows[0].full_source,inv.new_imports+oldDFA.slice(inv.old_import.length));
  test("DFA_original_prefix",oldDFA.startsWith(inv.old_import));eq("DFA_full_unchanged_tail",bundle.rows[0].full_source.slice(inv.new_imports.length),oldDFA.slice(inv.old_import.length));
  eq("new_type_counts",types.new_modules.map(x=>x.rows.length),[15,18,18,9,6,10]);eq("core_type_count",types.core.rows.length,19);
  eq("driver_descriptors",c.drivers.map(x=>x.descriptor),types.drivers);
  eq("driver_by_module",m.public_type_audits_by_module,Object.fromEntries([m.build_order[1],...m.build_order.slice(2)].map((x,i)=>[x.module,types.drivers[i]])));
  for(const [i,d] of c.drivers.entries()){
    pin("driver_pin."+i,d.raw,d.descriptor.source);
    eq("driver_audit_order."+i,d.raw.split("\n").filter(x=>x.startsWith("#print axioms ")),d.descriptor.audits.map(n=>"#print axioms "+n));
    test("driver_no_bypass."+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(d.raw));
  }
  for(const [i,g] of types.new_modules.entries()){
    const source=bundle.rows[i+2].full_source,driver=c.drivers[i+1].raw;
    for(const row of g.rows){test("whole_public_header."+row.name,source.includes(row.full_type));test("imported_type_reference."+row.name,driver.includes("@"+row.name));}
  }
  test("no_table_checks_target",m.build_order.every(x=>!x.module.endsWith("TablesChecks")));
  test("strict_audit_decode",now.includes('audits(raw["stdout"].decode("utf-8"),row["audits"])'));
  test("restore_before_runtime",body(now,"main").indexOf("restore_original_guard1(m,imports)")<body(now,"main").indexOf("install_runtime(m)"));
  test("isolated_archive_copy_only",body(now,"restore_original_guard1").includes("dest.chmod(0o444)")&&!body(now,"restore_original_guard1").includes("subprocess"));
  test("one_archive_download",body(now,"restore_original_guard1").match(/^\s*download\(/gm).length===1);
  test("workflow_no_checkout",!w.includes("actions/checkout"));
  test("workflow_read_permissions",w.includes("  contents: read\n  actions: read"));
  test("workflow_limits",w.includes("timeout-minutes: 360")&&w.includes("github.run_attempt == 1"));
  test("workflow_separate_route",w.includes("research/checkpoints/494839-original-guard2/ACTIVATE.json")&&!w.includes("original-guard1"));
  eq("template_manifest",c.template.manifest,c.files.manifest.pin);eq("template_selection",c.template.selection,c.files.selection.pin);
  eq("template_controller",c.template.controller,c.files.controller.pin);eq("template_authority",c.template.authority,c.files.authority.pin);eq("template_workflow",c.template.workflow,c.files.workflow.pin);
  return {schema:"P196_ORIGINAL_GUARD2_AUTHOR_STATIC_CHECKS_V1",check_count:checks.length,failed:checks.filter(x=>!x.pass),checks,source_controller_archive_execution:false};
}
