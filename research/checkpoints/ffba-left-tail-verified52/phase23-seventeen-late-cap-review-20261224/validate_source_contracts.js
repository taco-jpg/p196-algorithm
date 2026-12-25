function validateSourceContracts(I,H) {
  const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
  const s=I.source,a=I.api,p=I.support,ins=H.inspectLeanSource(s);
  check("exact current source hash",H.sha256(s)==="6cbf6e974b9fab1208982a308a03771ce64e67e5b56fcc1e73de985c8726fde2");
  check("exact current UTF8 size",H.utf8(s).length===17151);
  check("exact two direct imports",JSON.stringify(ins.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseNineteenSeventeenSecondThree","P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenNineNineSecond"]));
  check("four complete private/public headers",Object.keys(ins.declarations).length===4&&JSON.stringify(ins.declarations)===JSON.stringify(a.source_headers));
  check("three exact endpoint audits",JSON.stringify(ins.audits)===JSON.stringify(["UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenLate.phase23_three_next_second","UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenLate.phase27_two_five_head31","UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenLate.returning_nine_nine_seventeen_head31"]));
  check("explicit accounting namespace",s.includes("open N76UniformCapAccounting\n"));
  check("unchanged standard resource options",s.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000"));
  check("no admission or alternate proof evaluator",!/\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bunsafe\b|\brun_tac\b|\bby_contra\b/.test(s));
  for(const [name,row]of Object.entries(a.maps))check("exact full map "+name,H.sha256(p[row.path])===row.source_sha256&&p[row.path].includes(row.text));
  for(const [name,row]of Object.entries(a.called_declarations))check("complete called API "+name,H.sha256(p[row.path])===row.source_sha256&&H.inspectLeanSource(p[row.path]).declarations[name]?.header===row.header);
  for(const row of a.trace_definitions)check("exact physical definition "+row.text.split("\n")[0],H.sha256(p[row.path])===row.source_sha256&&p[row.path].includes(row.text));
  for(const row of a.macro_bindings){const txt=row.path==="RootEightPhaseTwentyThreeSeventeenLate.lean"?s:p[row.path];check("exact inherited private macro "+row.macro,H.sha256(txt)===row.source_sha256&&txt.includes(row.definition)&&row.definition.includes(String.fromCharCode(96)+row.target_module)&&row.definition.includes(String.fromCharCode(96)+row.target_declaration));}
  check("private reverse-digit target complete header",H.sha256(p[a.private_reverse_digits.path])===a.private_reverse_digits.source_sha256&&H.inspectLeanSource(p[a.private_reverse_digits.path]).declarations["UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons"].header===a.private_reverse_digits.header);
  for(const [name,row]of Object.entries(a.core_carry_headers))check("exact carry API "+name,H.sha256(p[row.path])===row.source_sha256&&H.inspectLeanSource(p[row.path]).declarations[name]?.header===row.header);
  const prior=H.inspectLeanSource(I.prior21012).declarations["UniformCapLeftTailDynamics.PhaseNineteenSeventeenSecondThree.returning_nine_nine_seventeen_second_three"].header;
  const oldResult=prior.slice(prior.lastIndexOf(" :\n")+3).replace(/ :=$/,"");
  const cur=ins.declarations["UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenLate.returning_nine_nine_seventeen_head31"].header;
  check("current corrected direct source",H.sha256(I.prior21012)==="21012dad1dab0087492122293d4b6483579afaa5fd2d57056a6d4b7df38cfacf");
  check("literal entire prior physical conclusion",cur.includes(oldResult+" ∧\n"));
  const tokens=[
    ["actual phase24 suffix outlet","(hZtail : exitCarry Z.tail.reverse 0=1)"],
    ["full phase24 terminal4","(hmap : phase24Prefix E=Z++[4])"],
    ["actual C following carry","let k := exitCarry X.reverse 1"],
    ["bounded C following carry","have hk : k≤1 := exit_bound X.reverse 1"],
    ["true low inlet after second3","let R := N152CarrySeparation.NeutralRunInverse.aligned X 0 1"],
    ["complete aligned C word","have hEword : E=13::t::R"],
    ["both short phase24 targets handled","cases Z with\n      | nil =>\n        change (0:Nat)=1 at hZtail"],
    ["short phase24 singleton handled","cases Y1 with\n        | nil =>\n          change (0:Nat)=1 at hZtail"],
    ["phase24 reverse expansion staged","simp only [phase24Prefix,hhi,htr] at hh"],
    ["phase24 actual second relation","have hy : y=10+k"],
    ["actual P following alternatives","(P.tail.headD 0=5 ∧ exitCarry P.tail.tail.reverse 1=1)"],
    ["full phase28 terminal10","(hm28 : phase28Prefix W=A++[10])"],
    ["full consumed phase30 head6","(hm30 : phase30Prefix D=6::Z)"],
    ["true actual P reverse outlet","(hPtail : exitCarry P.tail.reverse 1=0)"],
    ["true actual A reverse outlet","(hAtail : exitCarry A.tail.reverse 1=0)"],
    ["short actual P tail handled","change (1:Nat)=0 at hPtail"],
    ["short actual A and tail handled","cases A1 with\n        | nil =>\n          change (1:Nat)=0 at hAtail"],
    ["actual aligned P coefficient","let t := 2*u+k"],
    ["complete aligned P word","have hWword : W=3::t::R"],
    ["phase28 reverse expansion staged","simp only [phase28Prefix,hhi] at hh"],
    ["actual phase28 second formula","have hvform : v=t%10+3+(t+e)/10"],
    ["complete phase28 second set","have hvals : v=5 ∨ v=7 ∨ v=8"],
    ["actual A following carry","let c := exitCarry V.reverse 1"],
    ["true low inlet after A second","let M := N152CarrySeparation.NeutralRunInverse.aligned V 0 1"],
    ["complete aligned A word","have hDword : D=0::s::M"],
    ["actual phase30 coefficient","let s := 2*v+1+c"],
    ["phase30 reverse expansion staged","simp only [phase30Prefix,hhiD,hsr,hsdiv] at hh"],
    ["actual phase30 head formula","have hz : s%10+1=Z.headD 0"],
    ["existing head set retained","(hZhead : Head31Set (Z.headD 0))"],
    ["only bounded explicit head cases","rcases hvals with hv|hv|hv <;>\n            rcases hZhead with h2|h3|h4|h7|h8"],
    ["actual original B unchanged","(hBword : B=12::9::9::17::J)"],
    ["original B bound projection","have hB := htrace.2.1.1"],
    ["same original source endpoint call","Q V B J htrace hlater hBword h23 h25tail"],
    ["same-Q auxiliary support producer","returning_phase12_two_phase29_ten_trace Q h P hrow12"],
    ["same-Q earlier result retained","⟨_,_,_,_,hCsecond,s,R,hSword,hR,hs9,hScarry⟩"],
    ["same-Q correlated later ports","same_trace_late_second_ports Q h23 h27 hheads.1 h25tail"],
    ["actual Q23 carry","let k := exitCarry (Q 23).tail.tail.reverse 1"],
    ["actual carry0 disjunct","exact Or.inl ⟨hk0,hp.1,hp.2⟩"],
    ["actual carry1 disjunct","exact Or.inr ⟨hk1,hp.1,hp.2.1,hp.2.2⟩"],
    ["physical phase28/30 projection","⟨hP27,_,_,_,h28form,h28,hm28,hA,h30form,_,_,hD,hm30,_,hcases⟩"],
    ["same actual Q29 reverse-zero branch","have h29tail : exitCarry (Q 29).tail.reverse 1=0"],
    ["exact original constructor prefix","exact ⟨htrace,hlater,h23,hBword,hCsecond,s,R,hSword,hR,hs9,hScarry,"],
    ["new complete actual data constructor","h27,hstates,hheads.1,hheads.2.1,h29ten,hk,hy,hrows,hnew.1,hnew.2,hne4⟩"]
  ];
  for(const [name,token]of tokens)check("source contract "+name,s.includes(token));
  const physical=s.slice(s.indexOf("theorem returning_nine_nine_seventeen_head31"));
  check("auxiliary B0 not used as returned witness",(physical.match(/\bB0\b/g)||[]).length===1);
  return {schema:"p196-phase23-seventeen-late-cap-source-contract-validation/v1",status:checks.every(x=>x.pass)?"PASS_STATIC_SOURCE_CONTRACTS":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,scope:"Source text and exact API checks only. No Lean, replay, compiler, scalar census, intake, object, archive, or ref action."};
}
