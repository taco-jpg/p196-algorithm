function reviewScalarFinitePeriodBodies(I,H) {
  const rows={finite:[],period12:[]};
  const ck=(g,label,ok)=>rows[g].push({label,pass:!!ok});
  const same=(a,b)=>H.equal(a,b);
  const norm=s=>s.replace(/\s+/g,"").trim();
  const audit=s=>Array.from(s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);
  function checks(s) {
    const out=[],m=H.maskLean(s);let pos=0;
    while(true) {
      const at=m.indexOf("#check",pos);if(at<0)break;
      const start=m.indexOf("(",at);if(start<0)break;
      let depth=0,end=-1;
      for(let i=start;i<m.length;i++){if(m[i]==="(")depth++;if(m[i]===")"&&--depth===0){end=i+1;break;}}
      if(end<0)break;
      out.push(s.slice(at,end));pos=end;
    }
    return out;
  }
  function wrapper(g,k,sha) {
    const w=I[k];ck(g,k+" whole identity",same(H.textPin(w.raw),w.pin));
    if(sha)ck(g,k+" expected immutable source",w.pin.git_blob===sha);
  }
  const finiteNames=["scalar_legal_finite_return_periodic","grownMiddle_periodic_prefix","scalar_legal_finite_return_orbit"];
  const finiteDriverTypes=[
    "∀ (S p : Nat) (x y d g : Nat → Nat), 0 < p → (∀ j, j < p → LegalScalarBoundary S (x j) (y j) (d j) (x (j+1)) (y (j+1)) (d (j+1)) (g j)) → x p = x 0 → y p = y 0 → d p = d 0 → ∀ t, LegalScalarBoundary S (x (t%p)) (y (t%p)) (d (t%p)) (x ((t+1)%p)) (y ((t+1)%p)) (d ((t+1)%p)) (g (t%p))",
    "∀ (g : Nat → Nat) (L p t : Nat), t ≤ p → grownMiddle (fun j => g (j%p)) L t = grownMiddle g L t",
    "∀ (S L p t : Nat) (x y d g : Nat → Nat), 0 < S → 0 < p → (∀ j, j < p → LegalScalarBoundary S (x j) (y j) (d j) (x (j+1)) (y (j+1)) (d (j+1)) (g j)) → x p = x 0 → y p = y 0 → d p = d 0 → Lychrel196.orbit (scalarPacked S L (x 0) (y 0) (d 0)) t = scalarPacked S (grownMiddle (fun j => g (j%p)) L t) (x (t%p)) (y (t%p)) (d (t%p))"
  ];
  wrapper("finite","finiteSource","bda833bf189400e82a75c75a95940e6f5204b44a");
  wrapper("finite","finiteDriver","4eb9dc85c93238799f166c42d5e1be91508e67ee");
  for(const k of ["finiteContracts","finiteSDK","finiteWork","liftSource","foundationSource","providers"])wrapper("finite",k);
  const F=I.finiteSource.raw,D=I.finiteDriver.raw,C=JSON.parse(I.finiteContracts.raw),SDK=JSON.parse(I.finiteSDK.raw),W=JSON.parse(I.finiteWork.raw);
  const ds=H.contractDeclarations(F),dc=checks(D),names=ds.map(d=>d.name);
  ck("finite","three complete declarations",same(names,finiteNames));
  ck("finite","all declarations public",ds.every(d=>!d.private));
  ck("finite","three complete driver checks",dc.length===3);
  const audits=finiteNames.map(n=>"P196.OriginalMotifScalarFiniteReturn."+n);
  ck("finite","source ordered audits",same(audit(F),audits));ck("finite","driver ordered audits",same(audit(D),audits));
  ck("finite","Root source audit rows",same(C.source_axiom_audits,audits));ck("finite","Root driver audit rows",same(C.ordered_axiom_audits,audits));
  ck("finite","only repaired Lift import",same(F.match(/^import .+$/gm),["import P196.OriginalMotifScalarBoundaryLift"]));
  ck("finite","driver own import",D.includes("import P196.OriginalMotifScalarFiniteReturn\n"));
  ck("finite","source explicit option guards",F.includes("set_option autoImplicit false")&&F.includes("set_option Elab.async false"));
  ck("finite","no unchecked proof token",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(H.maskLean(F)));
  ck("finite","contract own source",same(C.source,I.finiteSource.pin));ck("finite","contract own driver",same(C.driver,I.finiteDriver.pin));
  ck("finite","work own source",same(W.source,I.finiteSource.pin));ck("finite","work own driver",same(W.driver,I.finiteDriver.pin));
  ck("finite","work uncompiled status",W.status==="SOURCE_ONLY_UNCOMPILED"&&W.source_compiler_invocations===0&&W.driver_compiler_invocations===0);
  ck("finite","Root complete declaration count",C.complete_declarations.length===3);
  for(let i=0;i<ds.length;i++){
    const d=ds[i],r=C.complete_declarations[i],p="declaration "+d.name;
    ck("finite",p+" complete body",r.full_declaration===d.full_declaration);
    ck("finite",p+" complete header",r.full_header===d.full_header);
    ck("finite",p+" current source",same(r.source,I.finiteSource.pin));
    ck("finite",p+" UTF16 source slice",F.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
    ck("finite",p+" UTF8 start",H.utf8(F.slice(0,r.source_start_utf16)).length===r.source_start_byte);
    ck("finite",p+" UTF8 end",H.utf8(F.slice(0,r.source_end_utf16)).length===r.source_end_byte);
    ck("finite",p+" header digest",same(H.textPin(r.full_header),r.header_identity));
    ck("finite",p+" body digest",same(H.textPin(r.full_declaration),r.declaration_identity));
    ck("finite",p+" complete quantified type",H.typeFromHeader(d.full_header)===r.complete_quantified_type);
    ck("finite",p+" independently read driver type",norm(dc[i])===norm("#check ("+d.name+" : "+finiteDriverTypes[i]+")"));
  }
  const ownerMap=new Map([[I.liftSource.pin.git_blob,I.liftSource.raw],[I.foundationSource.pin.git_blob,I.foundationSource.raw]]);
  const used=C.used_defining_contracts.concat([C.literal_modulo_argument_donor]);
  ck("finite","six complete used and donor contracts",used.length===6);
  for(const r of used) {
    const raw=ownerMap.get(r.source.git_blob),p="parent "+r.qualified_name;
    ck("finite",p+" owner present",typeof raw==="string");
    ck("finite",p+" owner identity",raw!==undefined&&same(H.textPin(raw),r.source));
    ck("finite",p+" exact declaration slice",raw!==undefined&&raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
    ck("finite",p+" exact header prefix",r.full_declaration.startsWith(r.full_header));
    ck("finite",p+" byte start",raw!==undefined&&H.utf8(raw.slice(0,r.source_start_utf16)).length===r.source_start_byte);
    ck("finite",p+" byte end",raw!==undefined&&H.utf8(raw.slice(0,r.source_end_utf16)).length===r.source_end_byte);
    ck("finite",p+" header identity",same(H.textPin(r.full_header),r.header_identity));
    ck("finite",p+" declaration identity",same(H.textPin(r.full_declaration),r.declaration_identity));
  }
  ck("finite","existing modulo donor exact argument",C.literal_modulo_argument_donor.full_declaration.includes("rw [Nat.mod_add_mod] at hh"));
  const sdkNames=["Nat.mod_eq_of_lt","Nat.mod_self","Nat.mod_lt","Nat.mod_add_mod","Nat.zero_mod"];
  ck("finite","five exact SDK names",same(SDK.contracts.map(r=>r.qualified_name),sdkNames));
  for(const s of SDK.whole_sources)ck("finite","whole official SDK "+s.module,same(H.textPin(s.full_source_utf8),s.source));
  for(const r of SDK.contracts) {
    const s=SDK.whole_sources.find(s=>s.source.git_blob===r.source.git_blob),raw=s?.full_source_utf8,p="SDK "+r.qualified_name;
    ck("finite",p+" whole owner",raw!==undefined&&same(H.textPin(raw),r.source));
    ck("finite",p+" full declaration slice",raw!==undefined&&raw.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
    ck("finite",p+" full header prefix",r.full_declaration.startsWith(r.full_header));
    ck("finite",p+" exact byte start",raw!==undefined&&H.utf8(raw.slice(0,r.source_start_utf16)).length===r.source_start_byte);
    ck("finite",p+" exact byte end",raw!==undefined&&H.utf8(raw.slice(0,r.source_end_utf16)).length===r.source_end_byte);
    ck("finite",p+" header hash",same(H.textPin(r.full_header),r.header_identity));
    ck("finite",p+" declaration hash",same(H.textPin(r.full_declaration),r.declaration_identity));
    ck("finite",p+" official owner URL",r.official_url===s?.official_url);
  }
  const providers=JSON.parse(I.providers.raw).providers;
  ck("finite","actual225 owner count",providers.length===225);
  ck("finite","qualified Foundation exact source",same(providers.find(r=>r.module==="P196.Foundations.LychrelDigitSums").source,I.foundationSource.pin));
  ck("finite","repaired Lift still outside admitted pool",!providers.some(r=>r.source.git_blob===I.liftSource.pin.git_blob));
  const fragments=[
    ["finite bound seam","by_cases hn : j+1 < p"],
    ["end seam equality","have he : j+1 = p := by omega"],
    ["all three endpoints","simpa only [he, Nat.mod_self, hx, hy, hd] using h j hj"],
    ["actual reduced index bound","hmod (t%p) (Nat.mod_lt t hp)"],
    ["existing modulo transport","rw [Nat.mod_add_mod] at ht"],
    ["finite prefix induction","have htp : t < p := by omega"],
    ["exact prefix modulo identity","simp only [grownMiddle, ih (by omega), Nat.mod_eq_of_lt htp]"],
    ["original orbit supplier","have ho := scalar_legal_path_orbit S L"],
    ["initial numeral seam","simpa only [Nat.zero_mod] using ho"]
  ];
  for(const [n,s]of fragments)ck("finite",n,F.includes(s));

  wrapper("period12","periodSource","600b74028611f7579c28241a74b936a8e73f9b80");
  wrapper("period12","periodDriver","6c3d658633cbd046fb9d8391714a74e79fc85de9");
  for(const k of ["periodWork","finiteSource","sixClockSource","growthCalendarSource","cycleBudgetSource","providers"])wrapper("period12",k);
  const P=I.periodSource.raw,PD=I.periodDriver.raw,PW=JSON.parse(I.periodWork.raw),ps=H.contractDeclarations(P),pc=checks(PD);
  const pn=["scalar_legal_finite_even_growth_ne_twelve","returned_scalar_core_period_ne_twelve"];
  const pt=[
    "∀ (S p A : Nat) (x y d g : Nat → Nat), 0 < S → 0 < p → (∀ j, j < p → LegalScalarBoundary S (x j) (y j) (d j) (x (j+1)) (y (j+1)) (d (j+1)) (g j)) → x p = x 0 → y p = y 0 → d p = d 0 → budgetSum g p = 2*A → p ≠ 12",
    "∀ (p : Nat), 0 < p → ∀ (f : Nat → Frame) (e : ∀ j, j < p → MotifEdge (f j) (f (j+1))), f p = f 0 → ((f 0).motif = [6] ∨ (f 0).motif = [12]) → p ≠ 12"
  ];
  ck("period12","three declarations exact names",same(ps.map(d=>d.name),["grownMiddle_budgetSum",...pn]));
  ck("period12","one private helper",ps[0].private&&!ps[1].private&&!ps[2].private);
  ck("period12","two complete driver checks",pc.length===2);
  for(let i=0;i<2;i++)ck("period12","complete independently read driver "+pn[i],norm(pc[i])===norm("#check ("+pn[i]+" : "+pt[i]+")"));
  const pa=pn.map(n=>"P196.OriginalMotifScalarTwelveReturnObstruction."+n);
  ck("period12","source exact audits",same(audit(P),pa));ck("period12","driver exact audits",same(audit(PD),pa));
  ck("period12","exact three imports",same(P.match(/^import .+$/gm),["import P196.OriginalMotifScalarFiniteReturn","import P196.OriginalMotifScalarBoundarySixClock","import P196.OriginalMotifReturnedScalarGrowthCalendar"]));
  ck("period12","no unchecked proof token",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(H.maskLean(P)));
  ck("period12","work own source",same(PW.source,I.periodSource.pin));ck("period12","work own driver",same(PW.driver,I.periodDriver.pin));
  ck("period12","work uncompiled status",PW.status==="SOURCE_ONLY_UNCOMPILED"&&PW.source_compiler_invocations===0&&PW.driver_compiler_invocations===0);
  const parentNames=[
    ["P196.OriginalMotifScalarFiniteReturn","finiteSource"],
    ["P196.OriginalMotifScalarBoundarySixClock","sixClockSource"],
    ["P196.OriginalMotifReturnedScalarGrowthCalendar","growthCalendarSource"],
    ["P196.OriginalMotifCycleBudget","cycleBudgetSource"]
  ];
  for(const [m,k]of parentNames)ck("period12","exact used parent "+m,same(PW.direct_suppliers.find(r=>r.module===m)?.source,I[k].pin));
  const budget=H.contractDeclarations(I.cycleBudgetSource.raw).find(d=>d.name==="budgetSum");
  ck("period12","qualified budgetSum whole defining equation",budget.full_declaration==="def budgetSum (g : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | n+1 => budgetSum g n + g n");
  ck("period12","qualified CycleBudget225 exact row",same(providers.find(r=>r.module==="P196.OriginalMotifCycleBudget").source,I.cycleBudgetSource.pin));
  const gm=H.contractDeclarations(I.liftSource.raw).find(d=>d.name==="grownMiddle");
  ck("period12","exact grownMiddle defining equation",gm.full_declaration==="def grownMiddle (g : Nat → Nat) (L : Nat) : Nat → Nat\n  | 0 => L\n  | t+1 => grownMiddle g L t+g t");
  const six=H.contractDeclarations(I.sixClockSource.raw).find(d=>d.name==="scalar_legal_six_multiple_short_budget");
  ck("period12","six-clock exact needed full result",norm(six.full_header).endsWith(norm("p≠6 ∧ (p=12 → grownMiddle g 3 p=6) ∧ (p=18 → grownMiddle g 3 p=9)")));
  ck("period12","six-clock requires full global legal path",six.full_header.includes("(h : ∀ t, LegalScalarBoundary"));
  const cal=H.contractDeclarations(I.growthCalendarSource.raw).find(d=>d.name==="returned_scalar_core_legal_calendar_budget");
  const calHeader=cal.full_declaration.slice(0,cal.full_declaration.indexOf(" := by")).trimEnd();
  ck("period12","complete six-let calendar header preserved",(calHeader.match(/\blet /g)||[]).length===6);
  ck("period12","calendar literal full Frame return",calHeader.includes("(hreturn : f p = f 0)"));
  ck("period12","calendar original dependent gain",calHeader.includes("if hj : j < p then (e j hj).added else 0"));
  ck("period12","calendar twice original gain",calHeader.includes("budgetSum grow p = 2 * budgetSum originalGain p"));
  ck("period12","calendar exact next-edge overflow retained",calHeader.includes("grow j = (e ((j+1) % p) (Nat.mod_lt (j+1) hp)).overflow"));
  for(const [n,s]of [
    ["helper prefix induction","simp only [grownMiddle, budgetSum, ih, Nat.add_assoc]"],
    ["finite seam reuse","scalar_legal_finite_return_periodic S p x y d g hp h hx hy hd"],
    ["six-clock exact conjunct","have hthree := hb.2.1 hp12"],
    ["same finite clock prefix","grownMiddle_periodic_prefix g 3 p p (Nat.le_refl p)"],
    ["even budget exact rewrite","grownMiddle_budgetSum, hEven] at hthree"],
    ["calendar source exact hypotheses","p hp f e hreturn hinitial"],
    ["complete conjunction decomposition","obtain ⟨hS,hx,hy,hd,grow,_,hLegal,hBudget⟩ := hcal"],
    ["same original-edge gain","(budgetSum (fun j => if hj : j < p then (e j hj).added else 0) p)"],
    ["actual budget final argument","_ _ _ grow hS hp hLegal hx hy hd hBudget"]
  ])ck("period12",n,P.includes(s));
  ck("period12","finite legal theorem retains even premise",ps[1].full_header.includes("(hEven : budgetSum g p = 2*A)"));
  ck("period12","Frame theorem retains complete e",ps[2].full_header.includes("(e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))"));
  ck("period12","Frame theorem retains arbitrary caps and center",!/\b(right|center|Safe|FiniteBad|centralDefect)\b/.test(ps[2].full_header));
  const finish=g=>({comparisons:rows[g].length,failures:rows[g].filter(r=>!r.pass),checks:rows[g]});
  return {schema:"frontier-scalar-finite-and-twelve-body-review-checks-v1",finite:finish("finite"),period12:finish("period12"),compiler_invocations:0,helper_invocations:0};
}