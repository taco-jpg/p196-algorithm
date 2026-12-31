function checkAcceptedTemplateCurrent(c,H) {
  const checks=[]; const ck=(id,pass)=>checks.push({id,pass:!!pass});
  const eq=H.equal, pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
  ck("root.acceptance.status",c.acceptance.status==="THREE_QUALIFIED_ORIGINAL_OBJECTS");
  ck("root.review.status",c.root_review.status==="PASS");
  ck("root.review.findings",c.root_review.counts.findings===0);
  ck("root.review.all_checks",c.root_review.checks.every(x=>x.pass===true));
  ck("root.review.binding",eq(c.acceptance.root_review,c.root_review_pin));
  for(const k of ["inventory","batch","cache"])ck("root."+k,eq(c.acceptance[k],c.root_review[k]));
  ck("root.exact_run",c.root_review.run===52973407259);
  ck("root.no_replay",c.root_review.source_or_provider_reexecution===0&&c.acceptance.provider_or_source_replay===0);
  ck("root.three_rows",c.acceptance.accepted.length===3);
  const selected=c.closure.nodes.filter(x=>x.status==="SELECTED_GUARD11_UNCOMPILED");
  ck("closure.selected_three",selected.length===3);
  ck("closure.module_union",eq(selected.map(x=>x.module).sort(),c.acceptance.accepted.map(x=>x.module).sort()));
  const deltas=[];
  for(const before of selected) {
    const a=c.acceptance.accepted.find(x=>x.module===before.module);
    const s=c.selected_subjects.find(x=>x.module===before.module);
    const p=before.module;
    ck(p+".source_old",eq(a.source,before.source));
    ck(p+".source_selected",eq(a.source,s.source));
    ck(p+".status",a.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS");
    ck(p+".object",a.object.bytes>0&&/^[0-9a-f]{40}$/.test(a.object.git_blob)&&/^[0-9a-f]{64}$/.test(a.object.sha256));
    ck(p+".source_member",eq(a.member_pins.source,a.source));
    ck(p+".object_member",eq(a.member_pins.object,a.object));
    ck(p+".source_audits",eq(a.source_audits.map(x=>x.declaration),s.audits));
    ck(p+".type_status",a.public_types.status==="PASS");
    ck(p+".type_source",eq(a.public_types.source,s.public_type_audit.source));
    ck(p+".type_count",a.public_types.count===s.public_type_count);
    ck(p+".source_entry_once",a.source_compiler_invocations===1);
    ck(p+".provider_entry_zero",a.provider_compiler_invocations===0);
    for(const k of ["receipt","qualified_receipt","consumed","process_started","stdout","stderr"])
      ck(p+"."+k,!!a.member_pins[k]&&/^[0-9a-f]{40}$/.test(a.member_pins[k].git_blob));
    const after={...before,status:"ACTUAL_ORIGINAL_GUARD_PASS_PROVIDER",object:a.object,
      original_actual_admission:c.acceptance_pin,original_actual_row:a};
    deltas.push({module:p,before,after,changed_authority_only:true});
  }
  ck("root.new_source_audits",c.acceptance.accepted.reduce((n,x)=>n+x.source_audits.length,0)===25);
  ck("root.new_types",c.acceptance.accepted.reduce((n,x)=>n+x.public_types.count,0)===30);
  ck("root.new_object_bytes",c.acceptance.accepted.reduce((n,x)=>n+x.object.bytes,0)===1764928);
  ck("root.total_objects",c.acceptance.counts.total_qualified_objects===37);
  ck("peer.source",eq(c.peer.source,pin(c.source)));
  ck("peer.driver",eq(c.peer.driver,pin(c.driver)));
  ck("peer.api",eq(c.peer.api,pin(c.author_api)));
  ck("peer.closed",c.peer.status==="CLOSED_SOURCE_ONLY_UNCOMPILED_NO_SOURCE_AMENDMENT");
  ck("peer.no_findings",c.peer.source_findings.length===0);
  ck("peer.no_execution",c.peer.source_execution===0&&c.peer.provider_execution===0);
  ck("peer.index_review",eq(c.peer_index.review,c.peer_review_pin));
  const counts=JSON.parse(JSON.stringify(c.closure.counts));
  counts.statuses.ACTUAL_ORIGINAL_GUARD_PASS_PROVIDER+=3;
  counts.statuses.SELECTED_GUARD11_UNCOMPILED-=3;
  ck("overlay.count31",counts.statuses.ACTUAL_ORIGINAL_GUARD_PASS_PROVIDER===31);
  ck("overlay.pending0",counts.statuses.SELECTED_GUARD11_UNCOMPILED===0);
  ck("overlay.unresolved37",counts.statuses.EXACT_SOURCE_AVAILABLE_OBJECT_AUTHORITY_UNRESOLVED===37);
  ck("overlay.total71",Object.values(counts.statuses).reduce((a,b)=>a+b,0)===71);
  return {schema:"P196_ACCEPTED_GROWING_TEMPLATE_GUARD11_STATUS_CHECKS_V1",
    comparisons:checks.length,open_findings:checks.filter(x=>!x.pass),checks,deltas,counts};
}
