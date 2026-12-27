"use strict";
function build(input) {
  const P=new Function(input.parser_code+";return {decl,prop,spine,afterArrows,topAt,compact,closeAt};")();
  const H=new Function(input.hash_helper_code+";return {utf8,sha256,gitBlob};")();
  const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
  const ok=(x,m)=>{if(!x)throw Error(m);};
  for(const [key,x] of Object.entries(input.dependencies))
    ok(JSON.stringify(pin(x.raw))===JSON.stringify(x.pin),"input pin "+key);
  const source=input.dependencies.parentSource.raw;
  const audit=input.dependencies.parentAudit.raw;
  const d=P.decl(source,"theorem "+input.parent_endpoint);
  ok(d.names.length===24,"whole24 domain");
  const auditStart=audit.indexOf("example : ");
  const auditEnd=audit.lastIndexOf(" := @");
  ok(auditStart>=0&&auditEnd>auditStart,"literal term audit");
  const oldAuditType=audit.slice(auditStart+"example : ".length,auditEnd).trim();
  const auditComma=P.topAt(oldAuditType,",");
  ok(P.compact(oldAuditType.slice(1,auditComma))===P.compact(d.domain),"whole audit domain");
  function extend(type) {
    const needle="13≤matchedStop →";
    const at=type.lastIndexOf(needle);
    ok(at>=0,"retained selected conditional");
    const start=type.lastIndexOf("(",at);
    ok(type.slice(start+1,at).trim()==="","exact conditional opener");
    const end=P.closeAt(type,start)+1;
    ok(type.slice(end)==="))","same terminal existential boundary");
    const before=type.slice(start,end);
    const after="("+before+" ∧\n          (Palindrome (orbit 196 (t+7)) → matchedStop < 13))";
    const result=type.slice(0,start)+after+type.slice(end);
    ok(result.slice(0,start)+before+result.slice(start+after.length)===type,"exact type inverse");
    P.prop(result);
    return {result,delta:{start,end,before,after,original_pin:pin(type),successor_pin:pin(result)}};
  }
  const st=extend(d.result),au=extend(oldAuditType);
  const opens=source.slice(source.indexOf("open DecimalDigits"),source.indexOf("\nnamespace "));
  ok(!opens.includes("private"),"no hidden copied private declarations");
  const proof="  have hParent :=\n    ActualElevenOlderThirdSelectedExitPorts.actual196_older_third_selected_exit_ports\n      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent\n  refine ⟨hParent.1, ?_⟩\n  intro hr6 hD5 hThird\n  obtain ⟨j, k, m, w, J, K, N, Q, hj, hk, hm, hw,\n    hJN, hKN, hCN, hBN, hUN, hLN, hFPrefix, hExtra⟩ :=\n    hParent.2 hr6 hD5 hThird\n  refine ⟨j, k, m, w, J, K, N, Q, hj, hk, hm, hw,\n    hJN, hKN, hCN, hBN, hUN, hLN, hFPrefix, ?_⟩\n  intro hM11 hGroup hF6\n  obtain ⟨matchedStop, hRich, hMid, hAdmF, hPrefixSix,\n    hNine, hRoomF, hSelected⟩ := hExtra hM11 hGroup hF6\n  refine ⟨matchedStop, hRich, hMid, hAdmF, hPrefixSix,\n    hNine, hRoomF, hSelected, ?_⟩\n  intro hPal\n  obtain ⟨z, Z, hz, _hLower, hUpper⟩ :=\n    DecimalWidthGrowth.numeric196_width_bounds t\n  have hLZ : L = Z :=\n    (DecimalPrefixObstruction.canonical_columns_agree\n      (orbit 196 t) d z L Z hd hz).1\n  have ht : 3 ≤ t := by omega\n  have h0 := List.cons.inj hPrefixSix\n  have h1 := List.cons.inj h0.2\n  have h2 := List.cons.inj h1.2\n  have h3 := List.cons.inj h2.2\n  have h4 := List.cons.inj h3.2\n  have h5 := List.cons.inj h4.2\n  exact GroupThreeLongNineExclusion.actual_precenter_six_palindrome_cut_lt_thirteen\n    t U matchedStop f ht hf hRoomF\n    h0.1 h1.1 h2.1 h3.1 h4.1 h5.1 hNine hPal\n";
  const lean="import "+input.parent_module+"\nimport "+input.core_module+"\n\n"+
    opens+"\n\nnamespace "+input.module+"\n\n"+
    "/-- The existing selected stop is retained. A future palindrome bounds that same stop. -/\n"+
    "theorem "+input.endpoint+"\n    "+d.domain+" :\n    "+st.result+" := by\n"+
    proof+"\n#print axioms "+input.endpoint+"\nend "+input.module+"\n";
  const importedAudit=audit.slice(0,auditStart)
    .replace("import "+input.parent_module,"import "+input.module)+
    "example : "+au.result+" := @"+input.module+"."+input.endpoint+"\n\n"+
    "#print axioms "+input.module+"."+input.endpoint+"\n";
  const endpoint=P.decl(lean,"theorem "+input.endpoint);
  ok(endpoint.domain===d.domain,"literal source domain retained");
  const meta={
    schema:"p196-full-endpoint-metadata-v1",status:"SOURCE_ONLY_UNCOMPILED",
    module:input.module,imports:[input.parent_module,input.core_module],
    full_endpoints:1,arguments:[24],
    endpoints:[{name:input.endpoint,fully_qualified_name:input.module+"."+input.endpoint,
      arguments:24,argument_names:endpoint.names,complete_type:"∀ "+endpoint.domain+", "+endpoint.result,
      complete_imported_audit_type:au.result}],
    source:pin(lean),audit:pin(importedAudit),
    retained_parent_source:input.dependencies.parentSource.pin,
    retained_parent_audit:input.dependencies.parentAudit.pin,
    supplier_full15:input.dependencies.coreSource.pin,
    native_stages:0,requested_axiom_audit:"print axioms only; no audit executed"
  };
  const delta={
    schema:"p196-same-matched-stop-type-delta-v1",
    parent_source:input.dependencies.parentSource.pin,parent_audit:input.dependencies.parentAudit.pin,
    original_source_result:st.delta.original_pin,new_source_result:st.delta.successor_pin,
    source_type_edit:st.delta,audit_type_edit:au.delta,
    exact_public_domain_unchanged:true,
    same_witnesses:["j","k","m","w","J","K","N","Q","matchedStop"],
    retained_stop_fields:["complete hRich","midpoint upper bound","F admissibility","literal F prefix6","all previous F nines","strict F room","whole selected-frame implication"],
    addition:"Palindrome (orbit 196 (t+7)) → matchedStop < 13",
    premise_additions:[],
    proof_calls:{parent_arguments:endpoint.names,
      final_supplier_arguments:["t","U","matchedStop","f","ht","hf","hRoomF","h0.1","h1.1","h2.1","h3.1","h4.1","h5.1","hNine","hPal"]},
    internal_time:"numeric196_width_bounds and canonical_columns_agree give 2*L <= t+7; hL gives t>=5, hence 3<=t.",
    historical_status:"All imported new research remains source-only until separately compiled and admitted.",
    native_stages:0
  };
  const note=[
    "# SAME matched-stop palindrome bound","",
    "This source retains the entire original 24-input selected-exit contract and strengthens only the existing matchedStop record.",
    "Under the existing third-family/group3/F5=6 guards, a palindrome at time t+7 implies matchedStop<13.",
    "The new implication is outside the older selected-frame and cut>=13 conditional. No late-time, selected-frame, shape, carry or room premise was added.",
    "The same caller F at time t-3, its six exact coefficients, its complete preceding-nine interval and its strict room come from the retained parent.",
    "The time guard 3<=t is derived from the unchanged current canonical row, L>=6 and accepted numeric width bounds.",
    "The complete literal imported audit expands precisely the same parent definitions as before and appends the same implication.",
    "Status: SOURCE_ONLY_UNCOMPILED. This is a composition, with no new scalar classification, native run, provider-original acquisition, ref update or unconditional P196 conclusion.",""
  ].join("\n");
  const files={
    source:{raw:lean,pin:pin(lean)},
    audit:{raw:importedAudit,pin:pin(importedAudit)},
    endpoints:{raw:JSON.stringify(meta,null,2)+"\n"},
    delta:{raw:JSON.stringify(delta,null,2)+"\n"},
    note:{raw:note}
  };
  for(const x of Object.values(files))if(!x.pin)x.pin=pin(x.raw);
  return files;
}
