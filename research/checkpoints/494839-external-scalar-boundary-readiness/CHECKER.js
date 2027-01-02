function checkExternalScalarReadiness(I,P,M,O,S,H) {
  const checks=[];
  const eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)});
  const ok=(name,x)=>checks.push({name,pass:!!x});
  eq("inventory_status",I.status,"INVENTORY_ONLY_NOT_A_SOURCE_PEER_NOT_SELECTED_NATIVE44");
  eq("subject_count",I.subjects.length,2);
  eq("authority_provider_count",P.providers.length,221);
  for (const [si,s] of I.subjects.entries()) {
    const pre="subject_"+si+"_";
    eq(pre+"source_identity",H.textPin(s.full_source_utf8),s.source);
    eq(pre+"driver_identity",H.textPin(s.full_driver_utf8),s.driver);
    const ds=H.contractDeclarations(s.full_source_utf8);
    eq(pre+"declaration_count",ds.length,s.declarations);
    eq(pre+"private_count",ds.filter(d=>d.private).length,s.private_declarations);
    eq(pre+"public_count",ds.filter(d=>!d.private).length,s.public_type_count);
    eq(pre+"header_count",s.complete_public_headers.length,s.public_type_count);
    const sourceAudits=[...s.full_source_utf8.matchAll(/^#print axioms .+$/gm)].map(m=>m[0]);
    const driverAudits=[...s.full_driver_utf8.matchAll(/^#print axioms .+$/gm)].map(m=>m[0]);
    eq(pre+"source_audits",sourceAudits,s.source_audit_commands);
    eq(pre+"driver_audits",driverAudits,s.driver_audit_commands);
    eq(pre+"audit_order",sourceAudits,driverAudits);
    eq(pre+"source_audit_count",sourceAudits.length,s.public_type_count);
    eq(pre+"driver_audit_count",driverAudits.length,s.public_type_count);
    const checkNames=[...s.full_driver_utf8.matchAll(/^#check \(([A-Za-z0-9_]+)\s*:/gm)].map(m=>m[1]);
    eq(pre+"explicit_typed_check_names",checkNames,s.complete_public_headers.map(h=>h.name));
    ok(pre+"driver_import",s.full_driver_utf8.includes("import "+s.module));
    const imports=[...s.full_source_utf8.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
    eq(pre+"imports",imports,s.explicit_imports.map(r=>r.module));
    for (const [hi,h] of s.complete_public_headers.entries()) {
      const d=ds.find(d=>d.name===h.name);
      ok(pre+"header_"+hi+"_declaration_found",!!d);
      if(!d) continue;
      const boundary=d.full_declaration.indexOf(" := by");
      ok(pre+"header_"+hi+"_proof_boundary",boundary>=0);
      const full=d.full_declaration.slice(0,boundary).trimEnd();
      eq(pre+"header_"+hi+"_literal",full,h.complete_source_header);
      eq(pre+"header_"+hi+"_hash",H.textPin(full),h.header_identity);
      eq(pre+"header_"+hi+"_type_let",/\blet\s/.test(full),h.has_type_level_let);
    }
    for(const [ii,r] of s.explicit_imports.entries()) {
      const ix=P.providers.findIndex(p=>p.module===r.module);
      if(r.status==="QUALIFIED_ACTUAL221") {
        eq(pre+"import_"+ii+"_index",ix,r.provider_index);
        eq(pre+"import_"+ii+"_path",r.path,["providers",ix]);
        eq(pre+"import_"+ii+"_whole_row",P.providers[ix],r.record);
      } else {
        eq(pre+"import_"+ii+"_absent",ix,-1);
        eq(pre+"import_"+ii+"_status",r.status,"NOT_IN_ACTUAL221_PROVIDER_SET");
      }
    }
    const sdk=[...new Set((s.full_source_utf8.match(/\b(?:Nat|Int|List|Fin|Option)\.[A-Za-z0-9_']+/g)||[]))].sort();
    eq(pre+"explicit_sdk_identifiers",sdk,s.explicit_qualified_SDK_identifiers);
    eq(pre+"not_adopted_subject",P.providers.findIndex(r=>r.module===s.module),-1);
  }
  const b=I.subjects[0],s=I.subjects[1];
  ok("ReturnBudget_preserves_full_let_G_header",b.complete_public_headers[0].complete_source_header.includes("let G := grownMiddle g 3 p-3")&&b.complete_public_headers[0].complete_source_header.endsWith("(p=2*G → p%8=0)"));
  eq("ReturnBudget_owner_source",O.sources.budgetSource.sha,b.source.git_blob);
  eq("ReturnBudget_owner_driver",O.sources.budgetDriver.sha,b.driver.git_blob);
  eq("ReturnBudget_owner_whole_source",O.sources.budgetSource.whole,b.full_source_utf8);
  eq("ReturnBudget_owner_whole_driver",O.sources.budgetDriver.whole,b.full_driver_utf8);
  eq("SixClock_owner_source",S.source.sha,s.source.git_blob);
  eq("SixClock_owner_driver",S.driver.sha,s.driver.git_blob);
  eq("SixClock_owner_whole_source",S.sourceBody,s.full_source_utf8);
  eq("SixClock_owner_whole_driver",S.driverBody,s.full_driver_utf8);
  eq("owner_status",O.status,"SOURCE_ONLY_UNCOMPILED");
  eq("SixClock_owner_status",S.status,"SOURCE_ONLY_UNCOMPILED");
  const m=I.necessary_additional_parent;
  eq("ModEleven_source_identity",H.textPin(M),m.source);
  eq("ModEleven_not_adopted",P.providers.findIndex(r=>r.module===m.module),-1);
  const md=H.contractDeclarations(M);
  eq("ModEleven_declarations",md.length,m.declarations);
  eq("ModEleven_private",md.filter(d=>d.private).length,m.private_declarations);
  eq("ModEleven_audits",[...M.matchAll(/^#print axioms (.+)$/gm)].map(a=>a[1]),m.source_audit_names);
  eq("ModEleven_imports",[...M.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(a=>a[1]),m.imports);
  const sdkNote=[...new Set(S.sdk.match(/\bNat\.[A-Za-z0-9_]+/g)||[])].sort();
  eq("SixClock_owner_sdk_note_count",sdkNote.length,8);
  eq("SixClock_explicit_sdk_count",s.explicit_qualified_SDK_identifiers.length,11);
  eq("SixClock_note_missing_explicit_names",s.explicit_qualified_SDK_identifiers.filter(n=>!sdkNote.includes(n)),["Nat.add_succ","Nat.mod_mod","Nat.one_mul"]);
  for(const [k,v] of Object.entries(I.execution)) eq("zero_"+k,v,0);
  return {schema:"P196_EXTERNAL_SCALAR_READINESS_STATIC_CHECKS_V1",status:"INVENTORY_STATIC_CHECKS_ONLY",comparison_count:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:I.execution};
}