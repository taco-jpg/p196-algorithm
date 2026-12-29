function verify231DiagnosticData(original, diagnostic, alternative, audit, design, scalarDelta, declarations, H) {
  const rows=[]; const ck=(id,pass)=>rows.push({id,pass:!!pass});
  const fp=x=>H.fingerprint(x);
  ck("original_source_pin",fp(original).git_blob_sha1==="4ff695d9dcdc9a012815426849537d570baa3fd9");
  ck("immutable_full_audit_pin",fp(audit).git_blob_sha1==="65c19c0485990942bab6c94a4d57dda036647a63");
  ck("exact_marker_count39",design.insertions.length===39);
  ck("first_marker_after_import",design.insertions[0].phase==="AFTER_IMPORTS"&&design.insertions[0].position===original.indexOf("\n")+1);
  let stripped=diagnostic;
  for(const x of design.insertions) {
    ck("unique_marker_"+x.sequence,stripped.split(x.text).length===2);
    ck("bounded_file_only_"+x.sequence,x.text.includes('IO.FS.withFile "'+design.marker_filename+'" IO.FS.Mode.append')&&x.text.includes("handle.putStrLn ")&&x.text.includes("handle.flush")&&!x.text.includes("IO.Process")&&!x.text.includes("sorry")&&!x.text.includes("axiom "));
    stripped=stripped.replace(x.text,"");
  }
  ck("exact_whole_stripping_inverse",stripped===original);
  ck("original_import_line_unchanged",diagnostic.split("\n")[0]===original.split("\n")[0]);
  ck("async_false_retained",diagnostic.includes("set_option Elab.async false\n"));
  for(const d of declarations) {
    ck("before_after_"+d.name,design.insertions.filter(x=>x.name===d.name&&x.phase==="BEFORE_DECLARATION").length===1&&design.insertions.filter(x=>x.name===d.name&&x.phase==="AFTER_DECLARATION").length===1);
  }
  const queries=x=>[...x.matchAll(/^#(?:check|print axioms) .+$/gm)].map(m=>m[0]);
  ck("six_original_queries_exact",JSON.stringify(queries(diagnostic))===JSON.stringify(queries(original))&&queries(original).length===6);
  ck("isolation_whole_inverse",alternative.replace(scalarDelta.changes[0].after,"").replace(scalarDelta.changes[1].after,scalarDelta.changes[1].before)===original);
  ck("isolation_helper_only_four_cases",scalarDelta.changes[0].after.includes("rcases uChoices with rfl | rfl")&&scalarDelta.changes[0].after.includes("rcases qChoices with rfl | rfl"));
  ck("isolation_selected_call_unique",alternative.split(scalarDelta.changes[1].after).length===2);
  ck("isolation_no_new_import",alternative.split("\n")[0]===original.split("\n")[0]);
  ck("isolation_original_queries_exact",JSON.stringify(queries(alternative))===JSON.stringify(queries(original)));
  for(const d of declarations.filter(x=>x.kind==="theorem")) {
    const h=original.slice(d.start,d.end).split(":= by")[0];
    ck("unchanged_public_header_"+d.name,alternative.includes(h)&&diagnostic.includes(h));
  }
  ck("no_axiom_or_sorry_added",!/^axiom\b|\bsorry\b/m.test(scalarDelta.changes[0].after));
  return {schema:"p196-small-four231-diagnostic-author-data-v1",status:rows.every(x=>x.pass)?"PASS_SOURCE_ONLY_STATIC_BINDINGS":"FAILED",checks:rows,total:rows.length,passed:rows.filter(x=>x.pass).length,old_suites_rerun:0,native:0,provider:0,root_diagnostic_authority:false};
}