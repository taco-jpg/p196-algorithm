function checkTwoNineSource(i,pin,decls) {
  const out=[],add=(name,pass)=>out.push({name,pass:!!pass});
  const C=i.candidate,S=C.source,A=C.audit,ds=decls(S),pub=ds.filter(x=>!x.private);
  const sourcePin=pin(S),auditPin=pin(A);
  add("twenty-one declarations",ds.length===21);
  add("nineteen private declarations",ds.filter(x=>x.private).length===19);
  add("two ordered public endpoints",pub.map(x=>x.name).join("|")==="actual196_two_nine_affine_thirteen_incoming_profile|actual196_two_nine_affine_fourteen_sub_incoming_profile");
  add("exact two accepted direct imports",(S.match(/^import .+$/gm)||[]).join("\n")==="import P196.Foundations.LychrelDigitSums\nimport P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal");
  add("source namespace exact",(S.match(/^namespace .+$/gm)||[]).join("\n")==="namespace "+C.module);
  add("source closes namespace",S.endsWith("end "+C.module+"\n"));
  add("audit imports current module only",(A.match(/^import .+$/gm)||[]).join("\n")==="import "+C.module);
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){
    add("source option "+option,S.includes("set_option "+option));
    add("audit option "+option,A.includes("set_option "+option));
  }
  add("source no escape",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bnative_decide\b|sorryAx/.test(S));
  add("audit no escape",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bnative_decide\b|sorryAx/.test(A));
  add("eleven full donor declarations",C.donors.length===11);
  const dd=decls(i.donor.content);
  for(const d of C.donors){
    add("actual donor body "+d.name,dd.some(x=>x.name===d.name&&x.text===d.text));
    add("current exact donor body "+d.name,ds.some(x=>x.name===d.name&&x.private&&x.text===d.text));
  }
  const dp=pin(i.donor.content);
  add("accepted donor source size",dp.bytes===23451);
  add("accepted donor source SHA",dp.sha256==="0d1ff5715c3b430d768df201d792bf209168f5fdd10e9a82e0df29fbc63453ef");
  add("accepted donor source Git",dp.git_blob==="ffdd21cd9082da4a95adecf66e97215d4d9b4292"&&dp.git_blob===i.donor.sha);
  const saved=JSON.parse(i.donor_intake.content),dm=saved.modules.find(x=>x.module==="P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile");
  add("saved donor intake has no failures",saved.checks_failed===0&&saved.blockers.length===0);
  add("saved donor actual source binding",dm.source.sha256===dp.sha256&&dm.source.bytes===dp.bytes&&dm.source.git_blob===dp.git_blob);
  add("saved donor exactly three successful stages",saved.status==="ORIGINAL_BYTES_AND_THREE_ACCEPTED_RECEIPTS_VERIFIED"&&dm.stage_receipts.map(x=>x.member).join("|")==="stages/01-compile.json|stages/01-replay.json|stages/01-audit.json");
  add("saved donor original partial partition retained",saved.original_cohort_status==="FAILED_FIRST_MODULE_ACCEPTED"&&saved.original.conclusion==="failure"&&saved.original_partition.accepted.length===1&&saved.original_partition.failed.length===1&&saved.original_partition.unattempted.length===2);
  const gp=pin(i.global_source.content),gi=JSON.parse(i.global_intake.content),gm=gi.modules.find(x=>x.module==="P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal");
  add("Global source exact size",gp.bytes===3700);
  add("Global source exact SHA",gp.sha256==="e66e4e7a630bc1c04b75a97d46e5d2015cda7763109ef114f685743d0bd9a699");
  add("Global source exact Git",gp.git_blob==="6fa560c3a352be635de2120f401c02814e53c0a3"&&gp.git_blob===i.global_source.sha);
  add("saved Global intake succeeded",gi.status==="ORIGINAL_BYTES_AND_SIX_NATIVE_RECEIPTS_VERIFIED"&&gi.checks_failed===0&&gi.blockers.length===0);
  add("saved Global exact source",gm.source.sha256===gp.sha256&&gm.source.bytes===gp.bytes&&gm.source.git_blob===gp.git_blob);
  const gh=decls(i.global_source.content).find(x=>x.name==="actual196_outer_one_tail");
  add("Global exact used full type",gh.raw_type.trim()===gm.full_public_types["P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal.actual196_outer_one_tail"]);
  add("Global same actual witness call",S.includes("t r L hr hp0"));
  add("Global required positive-tail bound",S.includes("have hcap := (hglobal.2.2.2 hpositive).2"));

  const gip=pin(i.global_intake.content),gib=i.global_intake_binding,dip=pin(i.donor_intake.content);
  add("Global intake entire size",gip.bytes===gib.bytes);
  add("Global intake entire SHA",gip.sha256===gib.sha256);
  add("Global intake entire Git",gip.git_blob===gib.git_blob&&gip.git_blob===i.global_intake.sha);
  add("donor intake entire size",dip.bytes===i.donor_intake_pin.bytes);
  add("donor intake entire SHA",dip.sha256===i.donor_intake_pin.sha256);
  add("donor intake entire Git",dip.git_blob===i.donor_intake_pin.git_blob&&dip.git_blob===i.donor_intake.sha);

  const examples=[...A.matchAll(/^example\b/gm)].map(x=>x.index);
  add("two full audit examples",examples.length===2);
  const api=[];
  for(let n=0;n<pub.length;n++){
    const p=pub[n],fqn=C.module+"."+p.name,raw=p.raw_type;
    const ar=A.slice(examples[n]+7,A.indexOf(":=",examples[n]));
    add("full raw audit equality "+p.name,raw===ar);
    add("full literal eleven-argument audit "+p.name,A.includes(fqn+" k W a d hk hcanon hW ha h0 h1 h2"));
    add("positive time input "+p.name,raw.includes("(hk : 0 < k)"));
    add("original width input "+p.name,raw.includes("(hW : 5 ≤ W)"));
    add("original bit input "+p.name,raw.includes("(ha : a ≤ 1)"));
    add("same canonical predecessor "+p.name,raw.includes("Canonical (orbit 196 (k-1)) r L"));
    add("complete column join "+p.name,raw.includes("∀ i : Nat, i < W → nextColumns (columnSum r L) L i = columnSum d W i"));
    add("NG same-width link "+p.name,raw.includes("L = W ∧ 7 ≤ L"));
    add("G width link "+p.name,raw.includes("L+1 = W"));
    add("actual low NG cuts "+p.name,raw.includes("= [0,0,0,0]"));
    add("actual reflected NG cuts "+p.name,raw.includes("= [0,0,0,1]"));
    add("actual low G cuts "+p.name,raw.includes("= [0,1,b,c]"));
    add("actual reflected G cuts "+p.name,raw.includes("= [1,b,c,h]"));
    add("retained G bit bounds "+p.name,raw.includes("b ≤ 1 ∧ c ≤ 1 ∧ h ≤ 1"));
    add("source FQN axiom print "+p.name,S.includes("#print axioms "+fqn));
    add("audit FQN axiom print "+p.name,A.includes("#print axioms "+fqn));
    api.push({fqn,name:p.name,type_raw:raw,type_trimmed:raw.trim(),audit_type_raw:ar,audit_type_trimmed:ar.trim(),argument_count:11,arguments:"k W a d hk hcanon hW ha h0 h1 h2".split(" "),type_raw_pin:pin(raw),type_trimmed_pin:pin(raw.trim())});
  }
  add("tail13 derived width6",pub[0].raw_type.includes("6 ≤ W ∧"));
  add("tail13 G width5",pub[0].raw_type.includes("L+1 = W ∧ 5 ≤ L"));
  add("tail13 width5 bit condition",pub[0].raw_type.includes("(L = 5 → c = 0 ∧ h = b)"));
  add("tail8 width4 survives with exact cuts",pub[1].raw_type.includes("(L = 4 → b = c ∧ h = 1)"));
  add("tail8 width5 bit condition",pub[1].raw_type.includes("(L = 5 → c = 1 ∧ h = b)"));
  add("both width6 cut equalities",pub.every(x=>x.raw_type.includes("(L = 6 → h = c)")));
  add("no width substitution in new declarations",ds.filter(x=>!C.donors.some(d=>d.name===x.name)).every(x=>!/\bsubst\b/.test(x.text)));
  add("no broad new fallback",ds.filter(x=>!C.donors.some(d=>d.name===x.name)).every(x=>!/\bsimp_all\b|\bfirst\s*\|/.test(x.text)));
  add("new scalar conjunctions explicitly constructed",["ng_second_nine_affine","ng_zero_one_thirteen_plus_bit","ng_zero_zero_thirteen","growing_second_nine_affine"].every(name=>ds.find(x=>x.name===name).text.includes("refine ⟨?_,?")));
  add("source assembly exact",S===C.header+C.donors.map(x=>x.text).join("\n\n")+"\n\n"+i.scalar_profiles+i.actual_helper+i.public_declarations.join("")+C.end);
  add("one new-only scalar diagnostic",i.scalar_diagnostic_invocations===1&&i.diagnostic.scope.includes("Five new scalar implications only"));
  add("five exact scalar implications",i.diagnostic.checks.length===5&&i.diagnostic.assignments===836&&i.diagnostic.antecedents===25&&i.diagnostic.failures===0);
  add("no repeated census",i.old_census_invocations===0);
  add("fixed native cohort unchanged",i.current_native_scope_modified===false);
  return {schema:"p196-two-nine-affine-upper-author-static-checks-v1",status:out.every(x=>x.pass)?"PASS":"FAIL",checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out,source_pin:sourcePin,audit_pin:auditPin,api,native_acceptance:false};
}

