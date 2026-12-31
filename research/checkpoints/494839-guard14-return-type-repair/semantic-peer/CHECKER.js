function checkReturnDriver(api,closure,oldDriver,newDriver,source,inverse,sourceReceipt,typeReceipt,qualifiedReceipt,stdout,adoption,cache,H){
 const checks=[],C=(name,ok)=>checks.push({name,pass:!!ok});
 const id=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),eq=H.equal,pin=H.textPin;
 const module="P196.OriginalArithmeticGuard.SaturatedCanonicalReturn";
 C("source_api_exact",api.subjects[0].source_text===source&&eq(id(api.subjects[0].source),pin(source)));
 C("source_original_receipt_exact",eq(id(sourceReceipt.source),pin(source)));
 C("original_source_pass",sourceReceipt.status==="PASS"&&sourceReceipt.exit_code===0&&sourceReceipt.original_invocations===1);
 C("original_source_eight_clean_audits",sourceReceipt.printed_axioms.length===8&&sourceReceipt.printed_axioms.every(a=>a.axioms.every(x=>["propext","Quot.sound","Classical.choice"].includes(x))));
 C("original_type_rejected",typeReceipt.status==="REJECTED"&&typeReceipt.exit_code===1);
 C("original_type_driver_exact",eq(id(typeReceipt.source),pin(oldDriver)));
 C("original_type_stdout_exact",eq(id(typeReceipt.stdout),pin(stdout)));
 C("only_one_original_error",(stdout.match(/error:/g)||[]).length===1&&stdout.includes("PublicTypeAudit.lean:56:17: error: unexpected token ':='; expected term"));
 C("final_original_object_unready",qualifiedReceipt.status==="IMPORT_TYPE_AUDIT_REJECTED"&&qualifiedReceipt.usable_fresh_object===false);
 C("held_same_source",eq(id(api.held_object.source),pin(source)));
 C("held_same_object",eq(api.held_object.object,sourceReceipt.candidate_object)&&eq(api.audit_only_protocol.restore_exact_original_object,sourceReceipt.candidate_object));
 C("held_not_adopted",!adoption.accepted.some(r=>r.module===module)&&adoption.held.some(r=>r.module===module&&eq(r.object,sourceReceipt.candidate_object)));
 C("new_driver_api_exact",api.public_type_drivers[0].source_text===newDriver&&eq(id(api.public_type_drivers[0].source),pin(newDriver)));
 C("inverse_before_whole",inverse.before_source===oldDriver&&eq(inverse.before,pin(oldDriver)));
 C("inverse_after_whole",inverse.after_source===newDriver&&eq(inverse.after,pin(newDriver)));
 C("single_inverse_operation",inverse.operations.length===1);
 const op=inverse.operations[0];
 C("exact_old_region",oldDriver.slice(op.before_start_utf16,op.before_start_utf16+op.before.length)===op.before);
 C("exact_new_region",newDriver.slice(op.after_start_utf16,op.after_start_utf16+op.after.length)===op.after);
 C("whole_forward_inverse",oldDriver.slice(0,op.before_start_utf16)+op.after+oldDriver.slice(op.before_start_utf16+op.before.length)===newDriver);
 C("whole_reverse_inverse",newDriver.slice(0,op.after_start_utf16)+op.before+newDriver.slice(op.after_start_utf16+op.after.length)===oldDriver);
 C("one_semicolon_only",op.after===op.before.replace(/\n$/,";\n")&&pin(newDriver).bytes===pin(oldDriver).bytes+1);
 const ex=r=>[...r.matchAll(/example\s*:\s*([\s\S]*?)\s*:=\s*@?(P196\.[A-Za-z0-9_.]+)\s*(?=\n)/g)].map(m=>({type:m[1].trim(),target:m[2]}));
 const oldE=ex(oldDriver),newE=ex(newDriver),render=api.public_type_drivers[0].type_renderings;
 C("ten_examples_retained",oldE.length===10&&newE.length===10&&render.length===10);
 for(let i=0;i<10;i++){
  const d=api.own_declarations[i],r=render[i];
  C(d.name+".literal_source_header",source.startsWith(d.header,d.source_start_utf16));
  C(d.name+".literal_source_declaration",source.slice(d.source_start_utf16,d.source_end_utf16)===d.complete_declaration);
  C(d.name+".source_header_identity",eq(pin(d.header),d.header_identity));
  C(d.name+".source_body_identity",eq(pin(d.complete_declaration),d.declaration_identity));
  C(d.name+".driver_target",newE[i]?.target===d.qualified_name&&oldE[i]?.target===d.qualified_name);
  C(d.name+".complete_source_type_retained",r.source_full_type===d.full_type);
  C(d.name+".exact_driver_render",newE[i]?.type===r.driver_full_type.trim());
  C(d.name+".only_layout_change",newE[i]?.type.replace(/;\n/g,"\n")===oldE[i]?.type);
  C(d.name+".nonempty_type",d.full_type.length>0);
  C(d.name+".header_render_binding",r.source_header===d.header&&eq(r.source_header_identity,d.header_identity));
 }
 C("only_canonical_restart_override",render.filter(r=>r.layout_override).length===1&&render.find(r=>r.layout_override)?.name==="canonical_restart");
 const labels=r=>[...r.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 C("eight_ordered_driver_audits",eq(labels(oldDriver),labels(newDriver))&&eq(labels(newDriver),api.ordered_audits)&&labels(newDriver).length===8);
 const sourceLabels=labels(source).map(n=>n.startsWith(module+".")?n:module+"."+n);
 C("eight_source_audits_retained",eq(sourceLabels,api.ordered_audits)&&eq(sourceLabels,sourceReceipt.printed_axioms.map(a=>a.declaration)));
 C("noncomputable_scope_preserved",oldDriver.includes("noncomputable section")&&newDriver.includes("noncomputable section"));
 C("no_new_execution_constructs",!/#eval|\b(native_decide|sorry|admit|unsafe)\b/.test(newDriver));
 C("audit_only_protocol",api.audit_only_protocol.original_proof_recompilations===0&&api.audit_only_protocol.accepted_provider_recompilations===0&&api.audit_only_protocol.currently_usable===false&&api.audit_only_protocol.admit_only_after_fresh_type_audit_pass===true);
 const ms=new Map(closure.modules.map(m=>[m.module,m]));
 C("complete_37_source_cone",ms.size===37);
 for(const m of closure.modules){
  C(m.module+".full_source_identity",eq(pin(m.source_text),id(m.source)));
  const imports=[...m.source_text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
  C(m.module+".literal_imports",eq(imports,m.imports));
  for(const p of imports.filter(p=>p.startsWith("P196.")))C(m.module+".dependency."+p,ms.has(p));
  if(m.module!==module){
   const r=adoption.accepted.find(r=>r.module===m.module)||cache.restored_rows.find(r=>r.module===m.module);
   C(m.module+".qualified_actual_source",!!r&&eq(id(r.source),id(m.source)));
   C(m.module+".qualified_actual_object",!!r&&eq(r.object,m.actual_object));
  }
 }
 C("36_actual_dependency_bindings",api.current_provider_bindings.length===36&&api.counts.admitted_dependency_modules===36);
 for(const d of api.direct_defining_contracts){
  const m=ms.get(d.module);
  C(d.qualified_name+".direct_source",!!m&&eq(id(m.source),id(d.source)));
  C(d.qualified_name+".direct_header",!!m&&m.source_text.startsWith(d.full_header,d.source_start_utf16));
  C(d.qualified_name+".direct_body",!!m&&m.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 }
 return {schema:"p196-return-driver-measured-peer-checks-v1",scope:"Static immutable source/driver/metadata/evidence comparison only. The original compiled source and held object are not replayed.",comparison_count:checks.length,findings:checks.filter(x=>!x.pass),checks};
}