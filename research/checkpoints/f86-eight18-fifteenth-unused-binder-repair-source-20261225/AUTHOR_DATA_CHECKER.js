function verifyFifteenthBinderRepair(F, inherited, H) {
  const checks = [];
  const check = (name, passed) => { checks.push({name, passed: !!passed}); if (!passed) throw Error(name); };
  const parse = p => JSON.parse(F[p]);
  const old = F["original/Source.lean.txt"], T = parse("PUBLIC_TYPES.json"), D = parse("EXACT_SOURCE_DELTA.json");
  const now = F[T.source.file], audit = F[T.audit.file], oldT = parse("original/PUBLIC_TYPES.json");
  const g = D.groups[0];
  check("one_header_span", D.groups.length === 1);
  check("two_inserted_underscores", H.utf8(now).length - H.utf8(old).length === 2);
  check("unique_original_header", old.split(g.before).length === 2);
  check("unique_current_header", now.split(g.after).length === 2);
  check("complete_forward", old.replace(g.before,g.after) === now);
  check("complete_inverse", now.replace(g.after,g.before) === old);
  check("exact_two_name_transform", g.before.replace("(hLW : L = W + 1)","(_hLW : L = W + 1)").replace("(hU : Admissible L U)","(_hU : Admissible L U)") === g.after);
  for (const k of ["bytes","sha256","git_blob_sha1"]) {
    check("original_source_"+k, H.fingerprint(old)[k] === D.original[k]);
    check("current_source_"+k, H.fingerprint(now)[k] === T.source[k] && T.source[k] === D.current[k]);
    check("audit_"+k, H.fingerprint(audit)[k] === T.audit[k]);
  }
  check("audit_all_bytes", audit === F["original/FullTypeAudit.lean.txt"]);
  for (const k of ["module","endpoint","original_binders","original_premises","conclusion_implications","new_premises","public_telescope","complete_source_type","complete_literal_audit_type","retained_source_type","retained_literal_type","new_conditional"])
    check("unchanged_contract_"+k, JSON.stringify(T[k]) === JSON.stringify(oldT[k]));
  check("seventeen_fourteen_five", T.original_binders === 17 && T.original_premises === 14 && T.conclusion_implications === 5 && T.new_premises === 0);
  const starts = s => [...s.matchAll(/^(?:private )?(?:theorem|def)\s+([A-Za-z_][A-Za-z0-9_]*)/gm)];
  const a = starts(old), b = starts(now);
  check("declaration_count", a.length === b.length);
  for (let i=0;i<a.length;i++) {
    const p=old.slice(a[i].index,i+1<a.length?a[i+1].index:old.length), q=now.slice(b[i].index,i+1<b.length?b[i+1].index:now.length);
    check("declaration_name_"+i,a[i][1]===b[i][1]);
    check("declaration_exact_or_label_only_"+a[i][1], a[i][1] === "incoming_prefix" ? p.replace(g.before,g.after) === q : p === q);
    if(a[i][1] === "incoming_prefix") {
      check("incoming_proof_body_exact",p.slice(p.indexOf(":= by")) === q.slice(q.indexOf(":= by")));
      const proof=p.slice(p.indexOf(":= by")+5);
      check("hLW_absent_from_proof",!(/\bhLW\b/.test(proof)));
      check("hU_absent_from_proof",!(/\bhU\b/.test(proof)));
    }
  }
  const publicName = T.endpoint.split(".").pop(), po=old.indexOf("theorem "+publicName), pn=now.indexOf("theorem "+publicName);
  check("full_public_suffix_exact",po>=0 && pn>=0 && old.slice(po) === now.slice(pn));
  check("imports_options_preamble_exact",old.slice(0,a[0].index) === now.slice(0,b[0].index));
  const originalG=parse("historical/f404/EXACT_SOURCE_CLOSURE.json"), currentG=parse("EXACT_SOURCE_CLOSURE.json");
  const originalI=parse("historical/f404/INPUT_BINDINGS.json"), currentI=parse("INPUT_BINDINGS.json");
  check("all_accepted_records_exact",JSON.stringify(originalI.accepted_records)===JSON.stringify(currentI.accepted_records));
  check("all_provider_maps_exact",JSON.stringify(originalI.accepted_provider_maps)===JSON.stringify(currentI.accepted_provider_maps));
  check("original47",originalI.accepted_records.length===47 && currentI.accepted_inputs===47);
  check("graph_exact",JSON.stringify(originalG.graph)===JSON.stringify(currentG.graph));
  check("edges_exact",JSON.stringify(originalG.edges)===JSON.stringify(currentG.edges));
  check("closure54_90_5",currentG.nodes===54 && currentG.project_edges===90 && currentG.standard_edges===5);
  const rows=new Map(inherited.map(r=>["historical/f404/"+r.path,{...r,path:"historical/f404/"+r.path}]));
  for(const [p,s] of Object.entries(F)) rows.set(p,{path:p,...H.fingerprint(s)});
  const bind=(name,r)=>{
    const actual=rows.get(r.file);
    check(name+"_present",!!actual);
    for(const k of ["bytes","sha256","git_blob_sha1","mode"]) check(name+"_"+k,actual[k]===r[k]);
  };
  for(const [m,r] of Object.entries(currentG.accepted_source_bindings)) bind("accepted_"+m,r);
  for(let i=0;i<currentG.pending_source_bindings.length;i++){
    const r=currentG.pending_source_bindings[i];bind("pending_source_"+i,r.source);bind("pending_audit_"+i,r.audit);
    check("pending_object_null_"+i,r.object===null && r.admission===null && r.native_receipt===null);
    check("pending_type_path_"+i,rows.has(r.contract));check("pending_delta_path_"+i,rows.has(r.delta));
    const review=parse(r.current_source_review.file);bind("current_review_"+i,r.current_source_review);
    check("genuine_review_status_"+i,review.status==="PASS_UNCOMPILED");
    check("genuine_review_source_"+i,review.source.sha256===r.source.sha256);
    check("genuine_review_audit_"+i,review.audit.sha256===r.audit.sha256);
  }
  check("five_pending",currentG.pending_source_bindings.length===5);
  for(const r of currentG.targets) {bind("target_source_"+r.id,r.source);bind("target_audit_"+r.id,r.audit);check("target_pending_"+r.id,r.object===null&&r.admission===null&&r.native_receipt===null);}
  check("unchanged_seventeenth",JSON.stringify(currentG.targets[1].source)===JSON.stringify(parse("CURRENT_TARGET_SELECTION.json").unchanged_companion.source)&&currentG.targets[1].source.sha256==="67dba823bb8d86716d180fb81204600a11b8070cc719c456e0ab9040cf3d5406");
  check("complete_historical_packet",inherited.length===125&&new Set(inherited.map(r=>r.path)).size===125);
  for(const r of inherited) {
    const p="historical/f404/"+r.path;
    if(F[p]!==undefined) for(const k of ["bytes","sha256","git_blob_sha1"]) check("historical_exact_"+r.path+"_"+k,H.fingerprint(F[p])[k]===r[k]);
  }
  check("native_zero",parse("ROOT_SCOPE.json").native_execution===false);
  check("no_genuine_self_approval",parse("ROOT_SCOPE.json").independent_source_review===null);
  return {schema:1,status:"PASS_SOURCE_DATA_ONLY",check_count:checks.length,checks,execution:{lean:0,models:0,controllers:0,providers:0,refs:0},qualification:"String/hash/graph checks only; no compilation or independent source approval."};
}
