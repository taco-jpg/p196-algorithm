function verifyGuard28(x,H) {
 const checks=[],eq=H.equal,ok=(label,pass)=>checks.push({label,pass:!!pass}),same=(label,a,b)=>ok(label,eq(a,b));
 const m=x.manifest,a=x.authority,s=x.selection,g=x.graph,b=x.bundle,T=x.types;
 const omit=(v,ks)=>Object.fromEntries(Object.entries(v).filter(([k])=>!ks.includes(k)));
 const at=(v,path)=>path.reduce((r,k)=>r[k],v),pin3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 same("manifest/selection",omit(s,["schema","status"]),omit(m,["schema","selection"]));
 same("authority manifest pin",a.manifest,H.textPin(x.manifestRaw));same("manifest selection pin",m.selection,H.textPin(x.selectionRaw));
 ok("disabled authority and retained activation schema",a.execution_authorized===false&&a.status==="DISABLED_AWAITING_ROOT_FREEZE"&&a.schema==="P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1");
 for(const k of Object.keys(m).filter(k=>!["schema","result_scope","build_order","public_type_audits_by_module"].includes(k)))same("Root-shared "+k,a[k],m[k]);
 same("exact selected counts",{sources:m.build_order.length,source_bytes:m.build_order.reduce((n,t)=>n+t.source.bytes,0),driver_bytes:m.build_order.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),types:m.build_order.reduce((n,t)=>n+t.public_type_count,0),audits:m.build_order.reduce((n,t)=>n+t.audits.length,0)},{sources:6,source_bytes:94027,driver_bytes:34556,types:67,audits:40});
 same("provider41 counts",g.counts,{providers:41,native:16,external:25,saved_git_providers:41,first_carrier_providers:0,selected:6,modules:47,missing:0,cycles:0,unnecessary:0});
 same("provider object bytes",g.providers.reduce((n,r)=>n+r.object.bytes,0),31745776);same("literal inherited40",g.providers.slice(0,40),x.parentGraph.providers);
 same("added admitted source",g.providers[40].source,x.adoption.source_and_type_admissions[0].source);same("added admitted object",g.providers[40].object,x.adoption.source_and_type_admissions[0].object);
 const all=new Map([...g.providers,...g.selected].map(r=>[r.module,r])),seen=new Set(["Std","Lean"]),reach=new Set();
 for(const name of g.module_order){const r=all.get(name);ok(name+" unique",!!r&&!seen.has(name));ok(name+" dependency order",r.imports.every(d=>seen.has(d)));seen.add(name);}
 function visit(n){if(["Std","Lean"].includes(n)||reach.has(n))return;const r=all.get(n);if(!r)throw Error(n);reach.add(n);r.imports.forEach(visit);}m.build_order.forEach(t=>visit(t.module));ok("exact47 necessary modules",reach.size===47&&reach.size===all.size);
 same("owner41 projection",x.owner.current_owners.slice(0,41).map(r=>Object.fromEntries(["module","source","object","imports","kind","transport_kind"].map(k=>[k,r[k]]))),g.providers);
 ok("no invented provider credit",x.owner.current_owners.slice(0,41).every(r=>r.status==="QUALIFIED_ORIGINAL_SCOPE_COPIED_ONLY"&&r.new_full_type_credit===0));
 same("exact previous936 context",x.context.prior_context,H.textPin(x.priorContextRaw));
 same("exact sorted938 union",x.context.excluded_source_ids,x.priorContext.excluded_source_ids.concat(x.adoption.consumed.map(r=>r.source.git_blob)).sort());
 ok("938 unique",x.context.count===938&&new Set(x.context.excluded_source_ids).size===938&&x.priorContext.count===936);
 same("exact entered27",x.context.entered_guard27,x.adoption.consumed);same("exact uninvoked27",x.context.guard27_uninvoked,x.adoption.uninvoked);
 same("original27 partition",x.batch.results.map(r=>r.status),["PASS","REJECTED"]);same("original27 blocked indices",x.batch.uninvoked.map(r=>r.index),[2,3,4,5,6]);
 ok("no consumed current identity",m.build_order.every(t=>!x.context.excluded_source_ids.includes(t.source.git_blob)));
 for(const r of x.adoption.uninvoked)same("literal uninvoked eligible "+r.index,r.source,m.build_order[r.index-1].source);
 const members=new Map(x.inventory.files.map(r=>[r.path,r.pin]));
 same("batch original member",members.get("control_evidence/BATCH_RECEIPT.json"),m.guard27_consumption_snapshot.batch);
 same("cache original member",members.get("control_evidence/FRESH_CACHE_MANIFEST.json"),m.guard27_consumption_snapshot.cache);
 for(const r of x.context.entered_guard27)same("consumed marker "+r.index,members.get("source_"+r.index+"/SOURCE_CONSUMED.json"),r.marker);
 for(const r of x.context.guard27_uninvoked){same("uninvoked marker "+r.index,members.get("source_"+r.index+"/UNINVOKED.json"),r.evidence.uninvoked);ok("uninvoked lacks entry "+r.index,!members.has("source_"+r.index+"/SOURCE_CONSUMED.json"));}
 for(const k of Object.keys(x.bindings.preserve_manifest_fields))same("retained component field "+k,m[k],x.bindings.preserve_manifest_fields[k]);
 for(const [k,v] of Object.entries(x.bindings.manifest_additions))same("new component field "+k,m[k],v);
 const audit=s=>s.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>l.slice(14));
 for(let i=0;i<6;i++){const t=m.build_order[i],r=b.rows[i],peer=x.peers[i];
  same(t.module+" source pin",H.textPin(r.full_source),t.source);same(t.module+" driver pin",H.textPin(r.full_driver),t.public_type_audit.source);
  same(t.module+" source audit labels",audit(r.full_source),t.literal_ordered_audits);same(t.module+" driver labels",audit(r.full_driver),t.public_type_audit.literal_ordered_audits);
  same(t.module+" source peer",pin3(at(peer,t.source_authority_binding.peer_source_path)),t.source);same(t.module+" peer status",peer.status,t.source_authority_binding.peer_status);
  same(t.module+" source imports",r.full_source.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/)),t.imports);
  ok(t.module+" no bypass",!/(?:^|\s)(?:sorry|admit|native_decide|unsafe)(?:\s|$)|^\s*(?:axiom|#eval)\b/m.test(r.full_source));
  if(i>0){same(t.module+" retained whole source/driver",{...r,index:i+1},x.parentBundle.rows[i+1]);same(t.module+" retained target contract",omit(t,["index","new_subject_index"]),omit(x.parentManifest.build_order[i+1],["index","new_subject_index"]));}
  const rows=T.rows.filter(q=>q.source_index===i);same(t.module+" type coverage",rows.length,t.public_type_count);
  same(t.module+" module source",T.modules[i].source,t.source);same(t.module+" module API",T.modules[i].api,t.author_api);
  for(const q of rows){
   same(q.qualified_name+" full header span",r.full_source.slice(q.source_header_start_utf16,q.source_header_end_utf16),q.complete_source_header);
   same(q.qualified_name+" full imported span",r.full_driver.slice(q.driver_example_start_utf16,q.driver_example_end_utf16),q.complete_imported_example);
   same(q.qualified_name+" header hash",H.textPin(q.complete_source_header),q.source_header_identity);
   same(q.qualified_name+" imported hash",H.textPin(q.complete_imported_example),q.imported_example_identity);
   ok(q.qualified_name+" declaration",r.full_source.includes(q.complete_source_declaration)&&q.complete_source_declaration.startsWith(q.complete_source_header));
   if(i===0){same(q.qualified_name+" current API",at(x.repairApi,q.source_declaration_path)[q.source_declaration_text_key],q.complete_source_declaration);same(q.qualified_name+" old complete type",at(x.driverApi,q.type_contract_path).full_type,q.complete_source_type);}
   else same(q.qualified_name+" unchanged binding",{...q,source_index:i+1},x.parentTypes.rows.find(o=>o.source_index===i+1&&o.type_index===q.type_index));
  }
 }
 const defs=s=>{const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*/gm)];return Object.fromEntries(ms.map((r,i)=>[r[1],s.slice(r.index,i+1<ms.length?ms[i+1].index:s.length).trimEnd()]));};
 const pd=defs(x.parentController),cd=defs(x.controller);for(const name of x.immutableFunctions)same("inherited function "+name,cd[name],pd[name]);
 same("saved41 helper literal",cd.restore_adopted_guard27,x.addedHelper.trimEnd());same("activation filename only",cd.activation_guard,pd.activation_guard.replaceAll("guard27","guard28"));
 const loop=s=>s.slice(s.indexOf("    for index,target in enumerate"),s.indexOf("    dependency_calls=")).replaceAll("ORIGINAL_GUARD28_SOURCE_BUILD","ORIGINAL_GUARD27_SOURCE_BUILD");
 same("entire source/type/disposition loop",loop(x.main),loop(x.parentMain));same("entire exception/finally tail",x.main.slice(x.main.indexOf("if __name__")),x.parentMain.slice(x.parentMain.indexOf("if __name__")));
 for(const inv of x.inverses){let f=inv.before;for(const r of inv.regions){ok(inv.label+" old span",f.slice(r.offset_utf16,r.offset_utf16+r.before.length)===r.before);f=f.slice(0,r.offset_utf16)+r.after+f.slice(r.offset_utf16+r.before.length);}same(inv.label+" whole forward",f,inv.after);let z=inv.after;for(const r of inv.regions.slice().reverse()){ok(inv.label+" new span",z.slice(r.offset_utf16,r.offset_utf16+r.after.length)===r.after);z=z.slice(0,r.offset_utf16)+r.before+z.slice(r.offset_utf16+r.after.length);}same(inv.label+" whole reverse",z,inv.before);}
 ok("old38-only omission",x.finalizer.includes('"scope":"PRIOR38_PROVIDER_PAYLOADS_ONLY"'));for(const n of ["adopted","adopted26","adopted27"])ok("all added copy completion "+n,x.finalizer.includes(n+'["complete"]'));
 ok("validator exact counts",x.validation.includes("expected_counts="+JSON.stringify(m.counts)));
 ok("sorted consumption predicate",x.validation.includes('consumed["excluded_source_ids"]==sorted(previous["excluded_source_ids"]+'));
 ok("disabled exact controller bindings",x.controller.includes('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"')&&x.controller.includes("MANIFEST_PIN="+JSON.stringify(H.textPin(x.manifestRaw)))&&x.controller.includes("AUTHORITY_PIN="+JSON.stringify(H.textPin(x.authorityRaw))));
 ok("workflow exact current controller",x.workflow.includes("CONTROLLER_PIN="+JSON.stringify(H.textPin(x.controller))));
 ok("matching live activation paths",x.workflow.includes('root/"original-guard28-ACTIVATE.json"')&&x.controller.includes('/"original-guard28-ACTIVATE.json"')&&!x.controller.includes("original-guard27-ACTIVATE"));
 ok("first attempt and retention",x.workflow.includes("github.run_attempt == 1")&&x.workflow.includes("if: always()")&&x.workflow.includes("actions/upload-artifact@v4"));
 ok("inert template",x.template.stage_commit===null&&eq(x.template.controller,H.textPin(x.controller))&&eq(x.template.workflow,H.textPin(x.workflow)));
 return {schema:"P196_GUARD28_AUTHOR_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,source_provider_type_controller_helper_endpoint_or_ref_execution:0};
}