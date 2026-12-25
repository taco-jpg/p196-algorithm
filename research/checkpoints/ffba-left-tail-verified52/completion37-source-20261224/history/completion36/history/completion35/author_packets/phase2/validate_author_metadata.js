function validatePhaseTwoThree(x,H) {
  const rows=[];
  function check(name,ok,evidence){rows.push({name,pass:!!ok,evidence});if(!ok)throw new Error(name);}
  const p=H.inspectLeanSource(x.source);
  check("exact source hash",H.sha256(x.source)===x.manifest.source_sha256,x.manifest.source_sha256);
  check("exact UTF8 bytes",H.utf8(x.source).length===x.manifest.source_utf8_bytes,x.manifest.source_utf8_bytes);
  check("one direct accepted import",JSON.stringify(p.imports)===JSON.stringify(x.manifest.imports)&&p.imports.length===1,p.imports);
  check("three exact audit names",JSON.stringify(p.audits)===JSON.stringify(x.manifest.endpoints)&&p.audits.length===3,p.audits);
  for(const e of x.statements.endpoints){
    check("complete header "+e.name,p.declarations[e.name].header===e.header,e.header_sha256);
    check("header digest "+e.name,H.sha256(e.header)===e.header_sha256,e.header_sha256);
    check("registry owner "+e.name,x.registry.PhaseTwoThreeComplete.endpoint_modules[e.name]===x.manifest.module,x.manifest.module);
  }
  for(const s of x.supports){
    check("accepted source "+s.module,H.sha256(s.text)===s.accepted_pair.source_sha256,s.accepted_pair);
    check("accepted import tuple "+s.module,JSON.stringify(H.inspectLeanSource(s.text).imports)===JSON.stringify(s.accepted_pair.imports),s.accepted_pair.imports);
  }
  const prefix=x.prefix.prior_header.replace("returning_phase3_four_five_six_seven_complete_cut","returning_phase2_three_four_five_six_seven_complete_cut").replace("∃ U a A b B v C u D,","∃ U a A b B v C u D x E,");
  check("entire prior physical conclusion retained",p.declarations[p.audits[2]].header.startsWith(prefix+" ∧"),H.sha256(prefix));
  check("original producer selected once",x.source.split("returning_phase3_four_five_six_seven_complete_cut Q h").length-1===1,true);
  check("both actual zero-inlet exit equations",x.source.includes("exitCarry (Q 2) 0=exitCarry E (x/10)")&&x.source.includes("exitCarry (Q 2).reverse 0=(x+exitCarry E.reverse 0)/10"),true);
  check("complete source and target collars",x.source.includes("(Q 2++[8,8]) (Q 3++[16,16]) at h2"),true);
  check("actual pad alternatives",x.source.includes("(tableFrame 2).highLeft0=[4]")&&x.source.includes("(tableFrame 2).highLeft1=[5]"),true);
  check("complete terminal16 map",x.source.includes("PhaseTwoThreeComplete.phase2Prefix (Q 2)=Q 3++[16]")&&x.source.includes("PhaseTwoThreeComplete.phase2Residual E x=D++[16]"),true);
  check("empty source uses complete terminal",x.source.includes("change 12=((u::D)++[16]).getLastD 0 at he"),true);
  check("actual new tail nonempty",x.source.includes("exact hDne (List.length_eq_zero_iff.mp (by omega))"),true);
  check("existing preimage term macro reused twice",x.source.split("ffba_phase4_digit_preimage x c").length-1===2,true);
  check("no new numeric enumeration",!(/Fin |interval_cases|fin_cases|native_decide/.test(x.source)),true);
  check("no admitted declaration",!(/\bsorry\b|\badmit\b|^\s*axiom\s/m.test(x.source)),true);
  check("Accounting namespace is explicit",x.source.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"),true);
  check("resource options retain accepted physical template",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(s=>x.source.includes(s)),true);
  check("new module absent from accepted486",!x.core.pairs.some(r=>r.module===x.manifest.module),true);
  check("all execution counters zero",Object.values(x.manifest.execution).every(v=>v===0),x.manifest.execution);
  return {schema:"p196-phase2-three-author-text-validation/v1",status:"PASS_SOURCE_TEXT_AND_PROVENANCE_ONLY",checks:rows.length,all_pass:true,rows,compiler_called:false,mathematical_proof_execution:false};
}
