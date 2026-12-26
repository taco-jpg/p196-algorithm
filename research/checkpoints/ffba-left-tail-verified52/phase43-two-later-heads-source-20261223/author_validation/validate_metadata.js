function validateK2Later(input,H) {
  const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const s=input.source,p=input.source_pin,ins=H.inspectLeanSource(s);
  check("source SHA",H.sha256(s)===p.sha256);
  check("source Git",H.gitBlobOfText(s,H.utf8)===p.git_blob);
  check("source bytes",H.utf8(s).length===p.bytes);
  check("exact two direct imports",same(ins.imports,input.dependencies.direct_imports)&&ins.imports.length===2);
  check("three proof bodies",Object.keys(ins.declarations).length===3);
  check("two audits",ins.audits.length===2);
  check("no placeholder proof",!(/\b(?:sorry|admit|axiom)\b/.test(s)));
  check("no known bad reducer rewrite",!(/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/.test(s)));
  check("no unavailable by_contra",!s.includes("by_contra"));
  check("same resource options",s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 10000")&&s.includes("set_option Elab.async false"));
  check("no conditional K6 physical call",!s.includes("returning_phase43_six_later_heads")&&!s.includes("returning_phase43_six_following_sources"));
  check("raw phase46 call at actual 1 0",s.includes("phase46_six_seven_complete W V (Q 47) 1 0"));
  check("raw phase48 call at actual 1 0",s.includes("phase48_six_seven_complete Z (Q 48) (Q 49) 1 0"));
  check("22 full supplier sources",Object.keys(input.supports).length===22);
  const accepted=Object.values(input.supports).filter(x=>x.native_status==="ACCEPTED");
  const pending=Object.values(input.supports).filter(x=>x.native_status==="PENDING");
  check("21 accepted sources",accepted.length===21);
  check("one explicitly pending K2 source",pending.length===1&&pending[0].module===input.dependencies.pending_supplier.module);
  for(const [m,r] of Object.entries(input.supports)) {
    check(m+" source hash",H.sha256(r.text)===r.sha256);
    check(m+" Git identity",H.gitBlobOfText(r.text,H.utf8)===r.git_blob);
    check(m+" exact bytes",H.utf8(r.text).length===r.bytes);
    if(r.native_status==="ACCEPTED") {
      check(m+" accepted tuple",r.accepted_tuple?.module===m&&r.accepted_tuple?.source_sha256===r.sha256&&/^[0-9a-f]{64}$/.test(r.accepted_tuple?.object_sha256||""));
      check(m+" imports",same(H.inspectLeanSource(r.text).imports,r.accepted_tuple.imports));
    } else {
      check(m+" no accepted object invented",r.accepted_tuple===null);
      check(m+" exact current pending source",r.sha256===input.dependencies.pending_supplier.sha256);
    }
  }
  check("48 full API contracts",input.apis.length===48);
  for(const a of input.apis) {
    const r=input.supports[a.module];
    check(a.name+" exact source occurrence",!!r&&r.text.includes(a.text));
    check(a.name+" header or definition hash",H.sha256(a.text)===a.sha256);
    check(a.name+" supplier identity",r&&a.source_sha256===r.sha256&&a.source_git_blob===r.git_blob);
  }
  for(const h of input.headers){
    check(h.name+" complete header",ins.declarations[h.name]?.header===h.header);
    check(h.name+" complete header hash",H.sha256(h.header)===h.sha256);
    check(h.name+" audit status",ins.audits.includes(h.name)===h.audited);
  }
  check("two full new definitions",input.definitions.length===2);
  for(const d of input.definitions){
    check(d.name+" full definition",s.includes(d.text));
    check(d.name+" hash",H.sha256(d.text)===d.sha256);
  }
  check("registry names match audits",same(input.registry.endpoints.map(x=>x.name),ins.audits));
  for(const e of input.registry.endpoints)check(e.name+" registry header",ins.declarations[e.name].header===e.complete_header);
  check("all six priors literal",input.preservation.literal_prefix&&input.preservation.new_conclusion.startsWith(input.preservation.original_conclusion)&&s.includes(input.preservation.original_conclusion));
  check("same existing K2 U/W",s.includes("have hFollowingSaved := hFollowing")&&s.includes("hAligned,hUword,hW,hWne,hWf,hWr,hres44"));
  check("complete terminal14",s.includes("Q 46=V++[14]"));
  check("complete raw phase46 retained",s.includes("SixPhase46Sources W V (Q 47) 1 0"));
  check("complete raw phase48 retained",s.includes("SixPhase48Sources (Q 47).tail (Q 48) (Q 49) 1 0"));
  check("actual phase47 port",s.includes("TwoLaterRows (exitCarry (Q 47).tail.reverse 1)"));
  check("actual phase49 port",s.includes("(exitCarry (Q 49).tail.reverse 0)"));
  const rows=input.definitions.find(x=>x.name==="TwoLaterRows").text;
  for(const row of ["(r=0 ∧ a=12 ∧ b=5 ∧ z=7 ∧ k=0)","(r=0 ∧ a=12 ∧ b=5 ∧ z=7 ∧ k=1)","(r=1 ∧ a=12 ∧ b=6 ∧ z=8 ∧ k=0)"])check("actual row "+row,rows.includes(row));
  check("exact three alternatives",rows.split("∨").length===3);
  check("original604 result hash",H.sha256(input.original604_text)===input.dependencies.accepted_raw_supplier.original_result_sha256);
  check("original604 receipt hash",H.sha256(input.receipt604_text)===input.dependencies.accepted_raw_supplier.receipt_sha256);
  const receipt=input.receipt604,supplier=input.dependencies.accepted_raw_supplier;
  check("original604 source",receipt.source_sha256===supplier.sha256&&input.original604.source_sha256===supplier.sha256);
  check("original604 object",receipt.olean_sha256===supplier.accepted_tuple.object_sha256&&input.original604.object_sha256===supplier.accepted_tuple.object_sha256);
  check("original604 successful original steps",receipt.passed===true&&receipt.axiom_audit_passed===true&&receipt.steps.every(x=>x.exit_code===0));
  check("original603 context disclosed",input.original604.accepted_context.count===603&&supplier.original_context===603);
  check("raw Root full peer hash",H.sha256(input.root_raw_peer_text)===supplier.root_raw_peer_sha256);
  check("Cap additions full peer hash",H.sha256(input.cap_additions_peer_text)===supplier.cap_additions_peer_sha256);
  check("new source and prerequisite remain pending",p.status==="SOURCE_ONLY_OWN_AND_K2_DEPENDENCY_NATIVE_PENDING"&&input.dependencies.pending_supplier.native_status==="PENDING");
  return {schema:"p196-k2-later-author-data-validation/v1",execution_context:"CLOUD_V8_TEXT_ONLY",source:p,
    status:checks.every(x=>x.pass)?"PASS_SOURCE_TEXT_HASH_API_DATA":"FAIL",check_count:checks.length,
    failed:checks.filter(x=>!x.pass),checks,compiler_calls:0,checker_calls:0,object_reads:0,accepted_replays:0,numerical_census:false};
}
