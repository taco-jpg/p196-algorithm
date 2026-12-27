function checkWidthSeven(I,H,P){
 const checks=[],C=(name,p)=>checks.push({name,pass:!!p}),S=I.source,A=I.audit,ds=P.declarations(S),as=P.auditExamples(A),r1=JSON.parse(I.provider1),r2=JSON.parse(I.provider2);
 const M="P196.Actual196NongrowthAdjacency.ThirteenSixteenNineWidthSeven",E=M+".actual196_thirteen_sixteen_nine_width",N=["k","W","d","hk","hcanon","hW","h0","h1","h2"],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 C("exact source pin",eq(H(S),I.pins.source));C("exact audit pin",eq(H(A),I.pins.audit));
 C("exact two imports",eq(S.split("\n").filter(x=>x.startsWith("import ")),["import P196.Actual196NongrowthAdjacency.ThirteenSixteenNineIncomingProfile","import P196.Actual196NongrowthAdjacency.ThreeNineTwoSixEighteenFourIncomingProfile"]));
 C("one theorem no private copies",ds.length===1&&!ds[0].private&&ds[0].kind==="theorem");
 C("single full standalone audit",as.length===1&&as[0].raw_type===ds[0].raw_type);
 C("all nine caller hypotheses",eq(P.explicitArguments(ds[0].raw_type),N));
 C("exact full result type",ds[0].raw_type===I.full_type&&I.full_type.endsWith("7 ≤ W "));
 C("explicit exact imported application",as[0].body.trim().replace(/^by\s+exact\s+/,"").replace(/\s+/g," ")===E+" "+N.join(" "));
 C("actual orbit premise retained",I.full_type.includes("Canonical (orbit 196 k) d W"));
 C("positive present time retained",I.full_type.includes("(hk : 0 < k)"));
 C("width-four premise retained",I.full_type.includes("(hW : 4 ≤ W)"));
 C("prefix13 retained",I.full_type.includes("(h0 : columnSum d W 0 = 13)"));
 C("prefix16 retained",I.full_type.includes("(h1 : columnSum d W 1 = 16)"));
 C("prefix9 retained",I.full_type.includes("(h2 : columnSum d W 2 = 9)"));
 for(const [role,text,r,pin]of[["13169",I.provider1,r1,I.provider_pins.one],["6184",I.provider2,r2,I.provider_pins.two]]){
  C(role+" exact genuine report pin",eq(H(text),pin));
  C(role+" genuine source review pending native",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.checks_failed===0&&r.native_acceptance===false&&r.blockers.length===0);
 }
 const e1="P196.Actual196NongrowthAdjacency.ThirteenSixteenNineIncomingProfile.actual196_thirteen_sixteen_nine_incoming_profile",e2="P196.Actual196NongrowthAdjacency.ThreeNineTwoSixEighteenFourIncomingProfile.actual196_six_eighteen_four_two_predecessor_profile";
 const t1=r1.raw_public_types[e1],t2=r2.raw_public_types[e2];
 C("provider1 exact nine argument order",eq(P.explicitArguments(t1),N));
 C("provider2 exact nine argument order",eq(P.explicitArguments(t2),N));
 C("provider1 supplied same predecessor",t1.includes("Canonical (orbit 196 (k-1)) r L"));
 C("provider1 six-width lower and equality",t1.includes("6 ≤ L ∧ L = W"));
 C("provider1 exact corner",t1.includes("(L = 6 → z = 0)"));
 C("provider1 both wraps retained",t1.includes("[6,18,4+5*z]")&&t1.includes("z ≤ 1"));
 C("provider2 exact six/eighteen/four premises",t2.includes("columnSum d W 0 = 6")&&t2.includes("columnSum d W 1 = 18")&&t2.includes("columnSum d W 2 = 4"));
 C("provider2 width-seven conclusion",t2.includes("7 ≤ W ∧ ∃ r s : Nat → Nat"));
 C("first complete call unchanged hypotheses",S.includes("k W d hk hcanon hW h0 h1 h2"));
 C("same exact predecessor supplied to second call",S.includes("(k-1) L r htime hprev (by omega) hp0 hp1 hp2"));
 C("only width-six corner selected",S.includes("have hsix : L = 6 := by omega")&&S.includes("have hz0 : z = 0 := hcorner hsix"));
 C("positive earlier time derived internally",S.includes("have htime : 0 < k-1 := by")&&S.includes("DecimalWidthGrowth.numeric196_width_bounds (k-1)"));
 C("same canonical width identified",S.includes("(orbit 196 (k-1)) r L hprev")&&S.includes("(orbit 196 (k-1)) e Q he"));
 C("three exact columns extracted",["xs[0]!","xs[1]!","xs[2]!"].every(s=>S.includes(s)));
 C("third wrap specialized only under corner",S.includes("simpa only [hz0, Nat.mul_zero, Nat.add_zero] using hthird"));
 C("native proof escape absent",!/\b(?:sorry|admit|native_decide|unsafe|axiom)\b/.test(S.replace(/--[^\n]*/g,"")));
 C("single resolved source axiom audit",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),["actual196_thirteen_sixteen_nine_width"]));
 C("single exact imported axiom audit",eq([...A.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[E]));
 C("strict source options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
 C("strict imported audit scope",A.slice(0,A.indexOf("example")).includes("open DecimalDigits FoldedDecimal Lychrel196")&&A.includes("set_option autoImplicit false")&&A.includes("set_option Elab.async false"));
 C("complete retained Foundation text pin",eq(H(I.foundation),I.foundation_pin));
 const fd=P.declarations(I.foundation);const clock=fd.filter(d=>d.name==="numeric196_width_bounds"),length=fd.filter(d=>d.name==="decimalLength_of_canonical");
 C("Foundation exact width/clock API",clock.length===1&&clock[0].raw_type.includes("2*W ≤ K+7"));
 C("Foundation exact canonical length API",length.length===1&&length[0].raw_type.includes("(hc : Canonical n d L) : decimalLength n = L"));
 C("source-only status explicit",I.native_acceptance===false&&I.scalar_census===0&&I.accepted_proof_replays===0);
 return{schema:"p196-root95-thirteen-sixteen-nine-width-seven-author-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
}
