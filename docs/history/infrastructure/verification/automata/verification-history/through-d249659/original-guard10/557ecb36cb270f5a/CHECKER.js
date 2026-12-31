function checkGuard10Current(ctx,H,whole) {
 const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=H.equal;
 const parse=p=>{const raw=ctx.raw[p.git_blob];if(typeof raw!=="string")throw Error("Missing exact text "+p.git_blob);ck("Input "+p.git_blob+" identity",eq(H.textPin(raw),p));return JSON.parse(raw);};
 const m=ctx.manifest,s=ctx.selection,a=ctx.authority,t=ctx.types,g=ctx.graph,b=ctx.bundle;
 const prior=ctx.parent_manifest,b9=ctx.batch9,rd=ctx.restore_descriptor;
 for(const [name,file] of Object.entries(ctx.current_files)) ck(name+" complete byte identity",eq(H.textPin(file.raw),file.pin));
 ck("Fixed source order",eq(m.build_order.map(x=>x.source.git_blob),["9d6181b7885b0123d2bbbade133e694aed82087e","ddcd6139c32ca65a79cdd91fd2dc4b13e18fce7b","f32dadaaa9b63f9090a7bcf48881f3d9d0f19e2f","66f8db29dc1d9e1df550a6edc524579dd02169da"]));
 ck("Manifest and authority current pins",eq(a.manifest,ctx.current_files.manifest.pin)&&eq(a.selection,ctx.current_files.selection.pin)&&eq(m.selection,ctx.current_files.selection.pin));
 for(const key of ["selection","counts","limits","historical_dependency_authority","current_consumption_context","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_reviews","computational_probe"])ck("Manifest/authority "+key,eq(m[key],a[key]));
 for(const key of ["build_order","counts","limits","restoration","guard2_restoration","guard3_restoration","guard4_restoration","guard5_quarantine","guard6_restoration","guard7_restoration","guard8_restoration","guard8_quarantine","guard9_restoration","historical_guard9_quarantined_public_type_audit","current_dependency_bindings","source_bundle","public_types","source_reviews"])ck("Selection/manifest "+key,eq(s[key],m[key]));
 ck("Exact1200 seconds6GiB1 job",eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 ck("Same exact Lean4.19 runtime",eq(m.runtime,prior.runtime));
 ck("Disabled author authority",a.status==="PREPARED_DISABLED"&&a.execution_authorized===false);
 ck("No source/provider replay authorization",a.dependency_cache_rebuild_authorized===false&&a.source_invocations_per_identity_in_this_run===1&&a.restored_provider_compiler_invocations===0&&a.prior_imported_type_audit_reexecutions===0&&a.automatic_retry_allowed===false&&a.separate_official_object_checker===false);
 ck("Current generation roots",m.task===a.task&&m.task==="root494839-original-guard10"&&m.workflow_path===a.workflow_path&&m.activation_path===a.activation_path);
 const providers=g.providers;
 ck("Exact31 unique provider modules",providers.length===31&&new Set(providers.map(x=>x.module)).size===31);
 ck("Exact copied object bytes",providers.reduce((n,x)=>n+x.object.bytes,0)===33188632);
 ck("Original27 provider identities preserved",eq(providers.slice(0,27),ctx.parent_graph.providers));
 for(let i=0;i<4;i++)ck("Added provider"+i+" matches Root admission",eq(providers[27+i].source,rd.rows[i].source)&&eq(providers[27+i].object,rd.rows[i].object)&&providers[27+i].module===rd.rows[i].module);
 ck("Finite21 separate source/type origins retained",providers[30].original_source_run===52959955222&&providers[30].original_type_run===52964289516);
 ck("No active quarantine",g.quarantined.length===0&&m.counts.quarantined_original_objects===0&&m.counts.quarantined_imported_type_audits_max===0&&!Object.hasOwn(m,"quarantined_public_type_audit"));
 ck("Qualified finite original descriptor preserved historically",eq(m.historical_guard9_quarantined_public_type_audit,prior.quarantined_public_type_audit));
 ck("Actual Guard9 result order",eq(b9.results.map(x=>[x.index,x.status]),[[0,"PASS"],[1,"PASS"],[2,"PASS"],[3,"REJECTED"]])&&eq(b9.uninvoked.map(x=>[x.index,x.status,x.compiler_invocations]),[[4,"EXPLICIT_UNINVOKED",0]]));
 ck("Actual Guard9 same-object PASS",b9.quarantined_object_qualification.status==="PASS"&&b9.quarantined_object_qualification.ready===true&&b9.quarantined_original_proof_recompilations===0);
 ck("Prior Guard9 exact type receipt order",eq(m.prior_guard9_public_type_audits.map(x=>x.receipt),b9.imported_type_audit_results));
 const priorTypeKeys=["core","prior_guard3_passed_modules","prior_guard4_passed_modules","prior_guard6_passed_modules","prior_guard7_passed_modules","prior_guard8_passed_modules"];
 for(const key of priorTypeKeys)ck("Preserved prior type dictionaries "+key,eq(t[key],ctx.parent_types[key]));
 ck("New prior type rows14/5/10/8",eq(t.prior_guard9_passed_modules.map(x=>x.rows.length),[14,5,10,8]));
 ck("Current29 public types11/3/11/4",eq(t.new_modules.map(x=>x.rows.length),[11,3,11,4])&&t.counts.current_public_types===29&&t.counts.prior_passed_public_types===275);
 ck("Current21 audit counts9/3/9/0",eq(m.build_order.map(x=>x.audits.length),[9,3,9,0]));
 ck("Current22259 source bytes",b.source_byte_total===22259&&m.build_order.reduce((n,x)=>n+x.source.bytes,0)===22259);
 ck("Current source/driver counts exact",m.counts.new_guard_sources===4&&m.counts.source_processes_max===4&&m.counts.imported_type_audits_max===4&&m.counts.new_public_types===29&&m.counts.new_guard_ordered_axioms===21);
 const seen=new Set(providers.map(x=>x.module));
 for(let i=0;i<4;i++){
  const x=m.build_order[i],row=b.rows[i],text=row.full_source,driver=ctx.raw[x.public_type_audit.source.git_blob],tr=t.new_modules[i];
  ck("Subject"+i+" whole source identity",eq(H.textPin(text),x.source)&&eq(row.source,x.source)&&row.module===x.module);
  ck("Subject"+i+" exact topological imports",eq([...text.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),x.imports)&&x.imports.every(n=>seen.has(n)||["Std","Lean"].includes(n)));
  ck("Subject"+i+" no provider identity collision",!providers.some(p=>p.module===x.module||eq(p.source,x.source)));
  ck("Subject"+i+" exact options and audit commands",eq(text.split("\n").filter(x=>x.startsWith("set_option ")),x.options)&&eq(text.split("\n").filter(x=>x.startsWith("#print axioms ")),x.literal_ordered_audits));
  ck("Subject"+i+" no proof bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(text));
  ck("Subject"+i+" new index/path",x.index===i&&x.new_subject_index===i&&x.relative_source===x.module.replaceAll(".","/")+".lean"&&x.role==="new_guard_source");
  const api=parse(x.author_api),peer=parse(x.independent_peer),binding=x.source_authority_binding;
  ck("Subject"+i+" complete API source binding",eq(binding.api_source_path.reduce((o,k)=>o[k],api),x.source));
  ck("Subject"+i+" independent source peer",eq(binding.peer_source_path.reduce((o,k)=>o[k],peer),x.source)&&peer.status===binding.peer_status);
  ck("Subject"+i+" whole public driver identity",typeof driver==="string"&&eq(H.textPin(driver),x.public_type_audit.source));
  ck("Subject"+i+" public type count",tr.module===x.module&&eq(tr.source,x.source)&&tr.rows.length===x.public_type_count&&(driver.match(/^example\b/gm)||[]).length===x.public_type_count);
  ck("Subject"+i+" exact driver audits",eq(driver.split("\n").filter(x=>x.startsWith("#print axioms ")),x.audits.map(n=>"#print axioms "+n))&&eq(x.public_type_audit.audits,x.audits));
  ck("Subject"+i+" driver has no eval or bypass",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(driver));
  for(const r of tr.rows){
   ck(r.name+" complete public type in driver",typeof r.example==="string"&&driver.includes(r.example.trim()));
   const hd=r.author_declaration.full_header;
   ck(r.name+" original full header",typeof hd==="string"&&text.includes(hd)&&r.full_type===hd);
   if(r.author_declaration.header_identity)ck(r.name+" header byte identity",eq(H.textPin(hd),r.author_declaration.header_identity));
  }
  if(i<2){
   const old=prior.build_order[i+3];
   for(const key of ["imports","options","audits","literal_ordered_audits","public_type_audit"])ck("Subject"+i+" retained original "+key,eq(x[key],old[key]));
   ck("Subject"+i+" literal old descriptor retained",eq(x.historical_guard9_descriptor,old));
  }
  if(i===0){
   const iv=parse(x.measured_repair.inverse),op=iv.changes[0],old=ctx.raw[prior.build_order[3].source.git_blob];
   ck("Third repair original consumed identity",eq(b9.results[3].source,prior.build_order[3].source)&&x.original_guard9_disposition==="REJECTED"&&x.partition==="measured_guard9_repair");
   ck("Third whole original/current source inverse",iv.changes.length===1&&iv.before.source_text===old&&iv.after.source_text===text&&old.replace(op.before,op.after)===text&&text.replace(op.after,op.before)===old);
   ck("Third same public driver",eq(iv.public_type_driver_unchanged,x.public_type_audit.source));
  }
  if(i===1)ck("Transfer exact no-entry original source",eq(x.source,prior.build_order[4].source)&&x.original_guard9_disposition==="EXPLICIT_UNINVOKED"&&x.partition==="guard9_explicit_uninvoked");
  if(i===3){
   ck("Probe exact single bounded eval command",eq(text.split("\n").filter(x=>x.startsWith("#eval ")),["#eval rows"])&&x.audits.length===0&&tr.rows.every(r=>r.kind==="def"));
   ck("Probe computational receipt role",x.evidence_kind==="BOUNDED_COMPUTATIONAL_EVIDENCE_NO_THEOREM"&&m.computational_probe.cases===56&&m.computational_probe.further_transitions===60&&m.computational_probe.theorem_count===0&&m.computational_probe.raw_stdout_must_be_preserved===true);
  }
  seen.add(x.module);
 }
 ck("Graph35 complete modules/four edges",seen.size===35&&eq(g.counts,{providers:31,selected:4,modules:35,selected_import_edges:4,missing:0,cycles:0}));
 ck("Graph exact selected projection",eq(g.selected,m.build_order.map(x=>({index:x.index,module:x.module,source:x.source,imports:x.imports,role:x.role,partition:x.partition,evidence_kind:x.evidence_kind}))));
 const oldFunctions=[...ctx.parent_controller.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)].map(x=>x[1]);
 const newFunctions=[...ctx.controller.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)].map(x=>x[1]);
 ck("Exactly31 parent and32 current functions",oldFunctions.length===31&&newFunctions.length===32&&new Set(newFunctions).size===32);
 for(const name of oldFunctions.filter(x=>!["activation_guard","validate_inputs","main"].includes(x)))ck("Literal inherited function "+name,whole(ctx.parent_controller,"def",name)===whole(ctx.controller,"def",name));
 ck("Literal redirect class",whole(ctx.parent_controller,"class","SafeRedirect")===whole(ctx.controller,"class","SafeRedirect"));
 ck("Current helper embedded exactly",whole(ctx.controller,"def","restore_original_guard9_passes")===ctx.helper.trimEnd()+"\n");
 const main=whole(ctx.controller,"def","main"),audit=whole(ctx.controller,"def","audits"),invoke=whole(ctx.controller,"def","invoke_original_guard");
 ck("Main does not call old quarantine helpers",!/\brestore_original_guard[58]_quarantine\s*\(/.test(main));
 ck("Main restores31 before runtime/source entry",main.indexOf("restore_original_guard9_passes(")<main.indexOf("lean=install_runtime(m)")&&main.indexOf("len(ready)==len(restored)==31")<main.indexOf("lean=install_runtime(m)"));
 ck("Main one original source invocation site",main.split("receipt=invoke_original_guard(").length===2);
 ck("Main one current imported audit site",main.split("audit=import_type_audit(").length===2&&main.includes("results=[];uninvoked=[];type_results=[]"));
 ck("Main readiness requires current imported PASS",main.includes('if audit["status"]!="PASS":')&&main.includes('final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()')&&main.includes('if final["status"]=="PASS":'));
 ck("Raw stdout remains original writer",invoke.includes('STDOUT.txt')&&invoke.includes('STDERR.txt')&&whole(ctx.parent_controller,"def","invoke_original_guard")===invoke);
 ck("Empty audit interface unchanged",audit===whole(ctx.parent_controller,"def","audits")&&m.build_order[3].audits.length===0);
 ck("No probe-dependent guard or source alteration",main.includes('"evidence_kind":target["evidence_kind"]')&&!main.includes("fd521e49"));
 for(const [label,iv] of [["controller",ctx.controller_inverse],["workflow",ctx.workflow_inverse],["helper",ctx.helper_inverse]]){
  const before=iv.complete_before||iv.parent_complete_source,after=iv.complete_after||iv.current_complete_source;
  let v=before;
  for(const op of iv.operations){ck(label+" forward region "+op.at_utf16,v.slice(op.at_utf16,op.at_utf16+op.before.length)===op.before);v=v.slice(0,op.at_utf16)+op.after+v.slice(op.at_utf16+op.before.length);}
  ck(label+" whole forward exact",v===after);
  for(const op of iv.operations.slice().reverse()){ck(label+" reverse region "+op.at_utf16,v.slice(op.at_utf16,op.at_utf16+op.after.length)===op.after);v=v.slice(0,op.at_utf16)+op.before+v.slice(op.at_utf16+op.after.length);}
  ck(label+" whole reverse exact",v===before);
 }
 const fa=JSON.parse(ctx.root.authority.raw),expectedA=JSON.parse(JSON.stringify(a));
 expectedA.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";expectedA.execution_authorized=true;
 ck("Root authority exact two fields",eq(fa,expectedA));
 const expectedC=ctx.controller.replace('PLAN_STATUS="PREPARED_DISABLED"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace("AUTHORITY_PIN="+JSON.stringify(ctx.current_files.authority.pin),"AUTHORITY_PIN="+JSON.stringify(ctx.root.authority.pin));
 ck("Root controller exact two assignments",expectedC===ctx.root.controller.raw);
 const expectedW=ctx.workflow.replace("CONTROLLER_PIN="+JSON.stringify(ctx.current_files.controller.pin),"CONTROLLER_PIN="+JSON.stringify(ctx.root.controller.pin));
 ck("Root workflow exact one assignment",expectedW===ctx.root.workflow.raw);
 for(const name of newFunctions)ck("Frozen function unchanged "+name,whole(ctx.root.controller.raw,"def",name)===whole(ctx.controller,"def",name));
 ck("Root inverse five changes",ctx.root.inverse.changes.length===5&&ctx.root.inverse.subjects.length===3);
 for(const sub of ctx.root.inverse.subjects){const r=ctx.root[sub.role];ck("Root inverse complete "+sub.role,sub.before.source_text===ctx.current_files[sub.role].raw&&sub.after.source_text===r.raw&&eq(sub.after.source,r.pin));}
 ck("Activation template remains disabled",ctx.template.status==="DISABLED_TEMPLATE_NOT_AN_ACTIVATION"&&eq(ctx.template.controller,ctx.current_files.controller.pin)&&eq(ctx.template.authority,ctx.current_files.authority.pin)&&eq(ctx.template.workflow,ctx.current_files.workflow.pin));
 ck("Exact workflow path trigger and once-only attempt",ctx.workflow.includes("      - "+m.activation_path)&&ctx.workflow.includes("if: github.run_attempt == 1")&&!ctx.workflow.includes("actions/checkout")&&a.workflow_run_number===1&&a.run_attempt===1);
 ck("No evaluated guarded code or original endpoint request",ctx.author_invocations===0&&ctx.original_endpoint_requests===0);
 return {schema:"P196_ORIGINAL_GUARD10_CURRENT_STATIC_CHECKS_V1",comparisons:checks.length,checks,failed:checks.filter(x=>!x.pass),scope:"Static JS text/JSON/identity comparisons only; no Python, Lean, runtime, provider, workflow or bounded trajectory evaluation."};
}