function check(q,H){
 const a=[];const C=(n,v)=>a.push({name:n,pass:!!v});
 const P=(s,p)=>{const h=H.textPin(s);return h.git_blob===p.git_blob&&h.bytes===p.bytes&&h.sha256===p.sha256;};
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const clean=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 const names=[...q.source.raw.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]);
 const audits=[...q.source.raw.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]);
 C("source_hash",P(q.source.raw,q.source.pin));C("driver_hash",P(q.driver.raw,q.driver.pin));
 C("source_only",q.status==="SOURCE_ONLY_UNCOMPILED");
 C("two_imports",JSON.stringify(imports(q.source.raw))===JSON.stringify(q.dependencies.roots));
 C("four_public_theorems",names.length===4);
 C("exact_decl_order",JSON.stringify(names)===JSON.stringify(q.declarations.map(x=>x.local_name)));
 C("ordered_four_audits",JSON.stringify(audits)===JSON.stringify(names));
 C("four_imported_types",[...q.driver.raw.matchAll(/^example\b/gm)].length===4);
 C("driver_audits",JSON.stringify([...q.driver.raw.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]))===JSON.stringify(q.declarations.map(x=>x.name)));
 C("no_bare_Word_type",!/\(\w+\s*:\s*Word\b/.test(q.driver.raw));
 C("noncomputable_driver_scope",q.driver.raw.includes("\nnoncomputable section\n"));
 C("no_holes_or_unsafe",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean(q.source.raw)));
 C("no_private_import_name",!/\b(full_fold|width_foldPrefix|columns_foldPrefix)\b|_private\./.test(clean(q.source.raw)));
 for(const d of q.declarations){
  C("complete_decl:"+d.name,q.source.raw.slice(d.source_start_utf16).startsWith(d.declaration));
  const i=d.declaration.indexOf(":= by");
  C("complete_type:"+d.name,i>0&&d.declaration.slice(("theorem "+d.local_name).length,i).trim()===d.full_type);
 }
 C("complete_geometry_term",q.declarations[0].declaration===q.geometry.private_declaration.replace("private theorem full_fold ","theorem fullCoefficients_foldPrefix ").trimEnd());
 C("geometry_origin",P(q.numeric.raw,q.numeric.pin)&&q.numeric.raw.includes(q.geometry.private_declaration));
 C("Ready_retained",q.declarations[1].full_type.includes("(hr : Ready w)"));
 C("Admissible_retained",q.declarations.filter((_,i)=>i!==1).every(x=>x.full_type.includes("(ha : Admissible L q)")));
 C("literal_list_target",q.declarations[1].full_type.includes("Agent8.stepWord (fullCoefficients w)"));
 C("no_numeric_equality_shortcut",!/\b(value_stepWord|value_injective|V_foldPrefix)\b/.test(clean(q.source.raw)));
 C("next_admissible",q.source.raw.includes("NormalizationBridge.admissible_next (columns w) (width w) ha"));
 C("list_extensionality",q.declarations[1].declaration.includes("apply List.ext_getElem"));
 C("public_length_basis",q.source.raw.includes("Agent1.Periodic.stepWord_length_nextWidth (fullCoefficients w)"));
 C("public_entry_basis",q.source.raw.includes("Agent1.Periodic.stepWord_getD_nextColumns"));
 C("public_Numeric_step",q.source.raw.includes("P196.OriginalArithmeticGuard.stepWord_foldPrefix ha"));
 C("public_Numeric_Ready",q.source.raw.includes("P196.OriginalArithmeticGuard.ready_foldPrefix ha"));
 for(const c of q.direct_contracts){
  const n=q.nodes[c.module];C("basis_hash:"+c.name,!!n&&P(n.raw,c.source));
  C("basis_complete_public_body:"+c.name,n?.raw.includes(c.declaration)&&c.declaration.startsWith("theorem "));
  C("basis_proof_separator:"+c.name,c.declaration.includes(":= by"));
 }
 C("26_parents",Object.keys(q.nodes).length===26&&q.dependencies.rows.length===26);
 C("no_missing_parents",q.dependencies.counts.missing===0);
 const pos=Object.fromEntries(q.dependencies.topological_order.map((x,i)=>[x,i]));
 C("complete_topological_order",Object.keys(pos).length===26);
 let ready=0,unknown=0;
 for(const row of q.dependencies.rows){
  const n=q.nodes[row.module];C("parent_hash:"+row.module,!!n&&P(n.raw,row.source));
  C("parent_readback:"+row.module,n?.readback===true);
  C("parent_imports:"+row.module,JSON.stringify(imports(n?.raw??""))===JSON.stringify(row.imports));
  for(const imp of row.imports){
   if(imp.startsWith("P196.")){C("edge_resolved:"+row.module+"->"+imp,!!q.nodes[imp]);C("edge_order:"+row.module+"->"+imp,pos[imp]<pos[row.module]);}
   else C("SDK:"+row.module+"->"+imp,imp==="Std");
  }
  const p=q.actual_providers.find(x=>x.module===row.module&&x.source.git_blob===row.source.git_blob);
  const r=q.registry_module_sources.find(x=>x.module===row.module&&x.source===row.source.git_blob);
  if(row.object){ready++;C("actual_object:"+row.module,!!p&&JSON.stringify(p.object)===JSON.stringify(row.object));C("actual_status:"+row.module,row.status==="ACTUAL_ORIGINAL_GUARD_PASS_OBJECT_BOUND");}
  else{unknown++;C("no_guard_authority:"+row.module,!p);C("no_1104_authority:"+row.module,!r);C("unqualified_status:"+row.module,row.status==="SOURCE_READ_ONLY_OBJECT_AUTHORITY_NOT_ESTABLISHED_IN_THIS_LANE");}
 }
 C("eight_actual",ready===8);C("eighteen_unqualified",unknown===18);C("1104_registry",q.registry_module_sources.length===1104);
 C("two_additions",q.inverse.files.length===2);
 q.inverse.files.forEach((f,i)=>{C("no_replacement:"+i,f.before===null);C("added_identity:"+i,P(f.after.text,f.after.pin));C("added_whole_text:"+i,f.after.text===(i===0?q.source.raw:q.driver.raw));});
 C("ownership_scope",q.ownership.reservation_comment===8253994777&&q.ownership.root361_comment===8253031752);
 C("source_execution_zero",q.operations.source_invocations===0);C("provider_execution_zero",q.operations.provider_invocations===0);
 C("original_endpoint_zero",q.operations.original_endpoint_requests===0);C("activation_zero",q.operations.activation===false);
 return {schema:"P196_LITERAL_AGENT8_BRIDGE_AUTHOR_STATIC_CHECKS_V1",count:a.length,passed:a.filter(x=>x.pass).length,failed:a.filter(x=>!x.pass).length,checks:a};
}
