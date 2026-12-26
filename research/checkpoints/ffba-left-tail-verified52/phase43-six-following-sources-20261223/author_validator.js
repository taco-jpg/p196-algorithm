function validateK6(input,H) {
  const checks=[], check=(name,ok)=>checks.push({name,pass:!!ok});
  const src=input.source, ins=H.inspectLeanSource(src);
  check("source SHA256",H.sha256(src)===input.pin.sha256);
  check("source byte count",H.utf8(src).length===input.pin.bytes);
  check("exact imports",JSON.stringify(ins.imports)===JSON.stringify(input.expectedImports));
  check("three public audits",ins.audits.length===3);
  check("nine complete theorem headers",Object.keys(ins.declarations).length===9);
  check("no proof placeholders",!(/\bsorry\b|\badmit\b|\bnative_decide\b|^axiom\s/m.test(src)));
  check("explicit Accounting namespace",src.includes("open N76UniformCapAccounting"));
  check("explicit bounded namespace",src.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge"));
  check("unchanged resource profile",src.includes("set_option maxRecDepth 10000\nset_option maxHeartbeats 4000000"));
  check("audits resolve to complete declarations",ins.audits.every(x=>ins.declarations[x]));
  for(const [module,e]of Object.entries(input.support)){
    check(module+" full source hash",H.sha256(e.text)===e.sha256);
    check(module+" source size",H.utf8(e.text).length===e.utf8_bytes);
    check(module+" accepted source",e.accepted_tuple?.source_sha256===e.sha256);
    check(module+" exact imports",JSON.stringify(H.inspectLeanSource(e.text).imports)===JSON.stringify(e.accepted_tuple?.imports));
    check(module+" object pin",/^[0-9a-f]{64}$/.test(e.accepted_tuple?.object_sha256||""));
    if(module===input.original.module){
      check(module+" original585",input.original.accepted_number===585&&input.original.source_sha256===e.sha256&&input.original.object_sha256===e.accepted_tuple.object_sha256);
      check(module+" original compile/replay",input.original.original_steps.length===2&&input.original.original_steps.every(s=>s.exit_code===0));
      check(module+" original two audits",Object.keys(input.original.axioms).length===2);
    }else check(module+" exact core583 tuple",JSON.stringify(input.core.pairs[e.ordered_index])===JSON.stringify(e.accepted_tuple));
  }
  for(const c of input.apis){
    const e=input.support[c.module];
    check(c.module+"."+c.name+" exact contract",e&&e.text.includes(c.text));
    check(c.module+"."+c.name+" contract hash",H.sha256(c.text)===c.sha256&&c.source_sha256===e.sha256&&c.source_git_blob===e.git_blob);
  }
  for(const m of input.macros){
    check(m.name+" exact alias",input.support[m.module].text.includes(m.text)&&H.sha256(m.text)===m.sha256);
    check(m.name+" complete target",input.support[m.target.module].text.includes(m.target.text));
  }
  for(const [n,t]of Object.entries(input.definitions))check(n+" complete definition",src.includes(t));
  const oldIns=H.inspectLeanSource(input.parentSource);
  const oldHead=oldIns.declarations["UniformCapLeftTailDynamics.PhaseThirtyNineFiveSixSources.returning_phase39_five_six_second_sources"].header;
  const newHead=ins.declarations["UniformCapLeftTailDynamics.PhaseFortyThreeSixFollowingSources.returning_phase43_six_following_sources"].header;
  const oldResult=oldHead.slice(oldHead.indexOf("    Head12CompleteTrace Q ∧")).replace(/\s*:=\s*$/,"");
  check("entire prior result literal prefix",newHead.includes(oldResult+" ∧"));
  for(const [name,snippet]of input.requiredSlices)check(name,src.includes(snippet));
  check("no unstable subst-u",!src.includes("subst u"));
  check("no ambiguous factor placeholder",!src.includes("(12+_)"));
  return {schema:"p196-k43-six-author-static-validation/v1",
    status:checks.every(x=>x.pass)?"PASS_SOURCE_DATA_ONLY":"FAIL_SOURCE_DATA_ONLY",
    count:checks.length,failed:checks.filter(x=>!x.pass),checks,
    native_calls:0,compiler_calls:0,checker_calls:0,proof_replays:0,
    numeric_enumeration_calls:0,accepted_object_reads:0};
}

