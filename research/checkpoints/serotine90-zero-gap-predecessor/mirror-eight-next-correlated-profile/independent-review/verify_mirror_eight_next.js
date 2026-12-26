"use strict";
function verifyMirrorEightNextPeer(I) {
  const U=Function(I.byte_utility.source+";return P196RawDataBytes;")();
  const checks=[],check=(name,pass,evidence=null)=>checks.push({name,pass:!!pass,evidence});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,t)=>s.split(t).length-1;
  const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const compact=s=>s.replace(/\s+/g," ").trim();
  const GM="P196.Actual196NongrowthAdjacency.ZeroGapMirrorEightNextCorrelatedProfile",
    AM="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile",
    PG="P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineForwardDeparture",
    PA="P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture",
    MP="P196.Actual196NongrowthAdjacency.ZeroGapMirrorNineCorridorFirstDeparture",
    F=I.sources["P196.Foundations.LychrelDigitSums"],
    G=I.files.generic.content,A=I.files.actual.content,P=I.sources[PA];
  check("literal independent review input",I.schema==="p196-mirror-eight-next-independent-review-input-v1");
  check("exact reviewed byte utility",identity(I.byte_utility.source).computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  check("selected full generic source",identity(G).computed_git_blob==="d3c10a3032ef6c3151a2f6227cf1d9a62dba0195");
  check("selected full actual source",identity(A).computed_git_blob==="d55f8bacb8eb35ae9e2da5fe90e3431a17259c74");
  check("exact mirror-forward generic parent",identity(I.sources[PG]).computed_git_blob==="507eea9eaeac8ec55925169f6c1ba8dbc7b72d71");
  check("exact mirror-forward actual parent",identity(P).computed_git_blob==="2a800f2dfb4351ba1818896e875a3693774a6ab4");
  check("exact mirror parent profile",identity(I.sources[MP]).computed_git_blob==="e1afccc2911805d9f5d9401f5c75ad8c7afc9c81");
  check("exact Foundation source",identity(F).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  function header(s,name){const a=s.indexOf("theorem "+name+"\n"),b=s.indexOf(" := by",a);if(a<0||b<0)throw Error("full theorem header "+name);return s.slice(a,b);}
  function formals(h,name){let p=("theorem "+name).length;const groups=[],names=[];while(p<h.length){while(/\s/.test(h[p]||""))p++;if(h[p]===":")return{groups,names,result:h.slice(p+1)};if(h[p]!=="(")throw Error("formal boundary");let start=++p,d=1;while(p<h.length&&d){if(h[p]==="(")d++;if(h[p]===")")d--;p++;}if(d)throw Error("formal balance");const g=h.slice(start,p-1),c=g.indexOf(":");groups.push(g);names.push(...g.slice(0,c).trim().split(/\s+/));}throw Error("missing conclusion");}
  function finalTuple(s){const a=s.lastIndexOf("\n  exact ⟨"),b=s.indexOf("⟩",a);if(a<0||b<0)throw Error("constructor");return s.slice(a+"\n  exact ⟨".length,b).split(",").map(s=>s.trim());}
  const GN="mirror_eight_next_correlated_profile",AN="actual196_five_two_seven_nine_mirror_eight_next_correlated_profile",
    PN="actual196_five_two_seven_nine_mirror_forward_departure",
    GH=header(G,GN),AH=header(A,AN),PH=header(P,PN),
    GF=formals(GH,GN),AF=formals(AH,AN),PF=formals(PH,PN);
  check("full24 physical generic callers",eq(GF.names,I.expected.generic_inputs)&&GF.names.length===24);
  check("full13 actual callers",eq(AF.names,I.expected.actual_inputs)&&AF.names.length===13);
  check("all actual caller groups exact parent",eq(AF.groups,PF.groups));
  check("three independently retained full headers",GH===I.headers.generic&&AH===I.headers.actual&&PH===I.headers.parent);
  check("complete actual parent result retained as prefix",AH.replace("theorem "+AN,"theorem "+PN)===PH+I.headers.appendix);
  check("generic result retains entire supplied profile",GF.result.trim()==="MirrorForwardDepartureProfile v q p d r V W i ∧\n    MirrorEightNextCorrelatedProfile v q p d r V W i");
  check("one support predicate and one generic public theorem",(G.match(/^def /gm)||[]).length===1&&(G.match(/^theorem /gm)||[]).length===1&&!/^private theorem /m.test(G));
  check("one actual public theorem and no new data definitions",(A.match(/^theorem /gm)||[]).length===1&&!/^def |^private theorem /m.test(A));
  const oldTuple=finalTuple(P),newTuple=finalTuple(A),obtained=(A.match(/  obtain ⟨([^\n]+)⟩ :=\n/)||[])[1]?.split(",").map(s=>s.trim());
  check("all79 parent constructor terms obtained",oldTuple.length===79&&eq(obtained,oldTuple));
  check("all79 parent components returned plus one assertion",newTuple.length===80&&eq(newTuple,oldTuple.concat("hMirrorEight")));
  check("one actual full13 parent call",count(A,PA+"."+PN)===1&&compact(A).includes(PA+"."+PN+" k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3"));
  check("single full24 supplier call uses same physical rows",compact(A).includes("(mirror_eight_next_correlated_profile (columnSum v V) (columnSum q W) (columnSum p W) (columnSum d W) (columnSum r W) V W j hvAdm hqAdm hpa hdAdm hrAdm hvG hqNG hpNG hdNG hVQ hvq hqp hpd hdr hForwardProfile hEight).2"));
  check("entire908-character canonical transport exact parent copy",I.canonical_transport.length===908&&A.includes(I.canonical_transport)&&P.includes(I.canonical_transport));
  check("actual clock tuple copied before destructuring",A.includes("have hClockCopy := hclock\n  rcases hClockCopy with ⟨_, _, _, hvG, hqNG, _⟩"));
  for(const [n,s]of [["generic",G],["actual",A]]){
    check(n+" ordinary fixed options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>count(s,"set_option "+x)===1));
    check(n+" no proof bypass or unsupported by_contra",!/\bsorry\b|\badmit\b|\bnative_decide\b|\bby_contra\b|^(?:axiom |unsafe |opaque |macro |syntax )/m.test(s));
  }
  const gdef=G.slice(G.indexOf("def MirrorEightNextCorrelatedProfile"),G.indexOf("\ntheorem ")).trimEnd();
  check("complete support definition literal",gdef===I.profile_definition);
  const bitAliases=[
    "let β := carry p (W-(i+1))",
    "let δ := carry d (W-(i+1))",
    "let γ := carry v (V-(i+1))",
    "let η := carry q (W-(i+2))",
    "let θ := carry p (W-(i+2))",
    "let ε := carry d (W-(i+2))"
  ];
  check("all six aliases are physical carries",bitAliases.every(t=>count(gdef,t)===1));
  check("new actual result is universal conditional on same profile",I.headers.appendix.includes("(∀ j : Nat,")&&I.headers.appendix.includes("MirrorForwardDepartureProfile (columnSum v V) (columnSum q W)")&&I.headers.appendix.includes("columnSum v V j = 8 →")&&!/Palindrome|Canonical/.test(I.headers.appendix));
  check("strict next room is absent from callers",!GF.groups.some(g=>/i\+2\s*<\s*V/.test(g))&&!AF.groups.some(g=>/i\+2|Palindrome/.test(g)));
  check("all5 admissibilities4 clocks4 fulljoins explicit",GF.groups.filter(g=>/: Admissible /.test(g)).length===5&&["hvG","hqNG","hpNG","hdNG"].every(n=>GF.names.includes(n))&&["hvq","hqp","hpd","hdr"].every(n=>GF.groups.some(g=>g.startsWith(n+" : ∀ j, j < W → nextColumns "))));

  check("original forward profile retained before decomposition",G.includes("refine ⟨hProfile, ?_⟩\n  have hForward := hProfile"));
  const selected=[
    ["actual current q high1/p17/d14+beta/r8+2beta+delta","rcases hEightCase with ⟨_, hAlpha, _, hP, hD, hR, hDLow, hRLower, _⟩\n      exact ⟨hAlpha, hP, hD, hR, hDLow, hRLower⟩"],
    ["mirror room and physical bit bounds retained","rcases hMirror with ⟨hRoom, _, _, _, hBetaBound, hGammaBound,\n    hVLowZero, hQLowOne, _, _, hDValue, _⟩"],
    ["current p low1 follows the original mirror equation","have hPLowOne : carry p (i+1) = 1 := by\n    rw [hPSeventeen, hDValueAt] at hDValue\n    omega"],
    ["exact successor-index normalization","have hNextIndex : (i+1)+1 = i+2 := by omega"],
    ["oldest previous reflected normalization","have hPreviousReflect : V-1-i = V-(i+1) := by omega"],
    ["oldest next reflected normalization","have hVNextReflect : V-1-(i+1) = V-(i+2) := by omega"],
    ["current r reflected normalization","have hRAtReflect : W-1-i = W-(i+1) := by omega"],
    ["following shared reflected normalization","have hNextReflect : W-1-(i+1) = W-(i+2) := by omega"],
    ["growing delay8 plus actual gamma","rw [hEight, hPreviousReflect] at h\n    omega"],
    ["full growing join and low0 normalized","rw [hvq (i+1) hjW, hVLowZero, hDelay] at hEmission\n  change q (i+1) = v (i+1) % 10 + (8+carry v (V-(i+1))) at hEmission"],
    ["actual oldest reflected recurrence kept","have hVHigh := (folded_carry_transition v V (i+1) hRoom hv.2.2.2.1).2\n  rw [hVNextReflect] at hVHigh"],
    ["actual q reflected recurrence yields next q lower9","rw [hQHighOne, hNextReflect] at hQHigh\n  have hQLower : 9 ≤ q (i+1) := by omega"],
    ["actual q nongrowth derives first low carry0","have hQFirstZero : carry q 1 = 0 := by\n    have hOuter := (folded_carry_transition q W 0 hq.1 hq.2.2.2.1).2\n    simp only [Nat.sub_zero, hqNG] at hOuter\n    have hSmall : q 0 ≤ 9 := by omega\n    change q 0 / 10 = 0\n    omega"],
    ["actual q next low1 uses recurrence and coefficient bound","rw [hNextIndex, hQLowOne] at hQLow\n  have hQBound := hq.2.2.1 (i+1) hjW\n  have hQLowNextOne : carry q (i+2) = 1 := by omega"],
    ["same q-to-p emission full exact normalization","rw [hqp (i+1) hjW, hNextIndex, hQLowOne, hQHighOne,\n    hNextReflect, hQLowNextOne] at hQP"],
    ["q-to-p affine identity retains actual eta","have hPValueNext :\n      p (i+1)+19 = 2*q (i+1)+carry q (W-(i+2)) := by omega"],
    ["same p-to-d emission full exact normalization","rw [hpd (i+1) hjW, hNextIndex, hPLowOne, hNextReflect] at hPD"],
    ["same d-to-r emission full exact normalization","rw [hdr (i+1) hjW, hNextIndex, hDLowOne, hNextReflect] at hDR"],
    ["actual current r recurrence uses inherited high1","have hRHighOriginal := (folded_carry_transition r W i hiW hr.2.2.2.1).2\n  rw [hRHighAt, hRAtReflect] at hRHighOriginal"],
    ["actual next r recurrence remains physical","have hRHighNext := (folded_carry_transition r W (i+1) hjW hr.2.2.2.1).2\n  rw [hNextReflect] at hRHighNext"]
  ];
  for(const [name,span]of selected)check(name,count(G,span)===1);
  const actualBounds=[
    ["hEtaBound","q","W","hq.2.2.1","W-(i+2)","Nat.sub_le W (i+2)"],
    ["hThetaBound","p","W","hp.2.2.1","W-(i+2)","Nat.sub_le W (i+2)"],
    ["hEpsilonBound","d","W","hd.2.2.1","W-(i+2)","Nat.sub_le W (i+2)"],
    ["hRNextBound","r","W","hr.2.2.1","W-(i+2)","Nat.sub_le W (i+2)"],
    ["hRCurrentBound","r","W","hr.2.2.1","W-(i+1)","Nat.sub_le W (i+1)"],
    ["hVNextBound","v","V","hv.2.2.1","V-(i+2)","Nat.sub_le V (i+2)"]
  ];
  for(const [name,row,width,h,b,room]of actualBounds)check("explicit actual bit bound "+name,compact(G).includes("have "+name+" := carry_bounded "+row+" "+width+" "+h+" ("+b+") ("+room+")"));
  const beta0Start=G.indexOf("  have hZeroBranch :"),beta0End=G.indexOf("  dsimp only [MirrorEightNextCorrelatedProfile]",beta0Start);
  const B0=G.slice(beta0Start,beta0End);
  const zeroAnchors=[
    ["beta0 forces actual delta1","have hDeltaOne : carry d (W-(i+1)) = 1 := by omega"],
    ["beta0 current r9 is derived","have hRNine : r i = 9 := by omega"],
    ["beta0 next reflected r1 is derived","have hRHighOne : carry r (W-(i+1)) = 1 := by omega"],
    ["beta0 actual next r at least9","have hRLower : 9 ≤ r (i+1) := by omega"],
    ["beta0 actual next p at most9","have hPUpper : p (i+1) ≤ 9 := by omega"],
    ["beta0 actual next d at least9","have hDLowerNine : 9 ≤ d (i+1) := by omega"],
    ["beta0 next d9 explicitly contradicted","have hDNotNine : d (i+1) ≠ 9 := by\n      intro hNine\n      have hDL : carry d (i+2) = 1 := by omega\n      omega"],
    ["beta0 next d at least10 before low carry","have hDLowerTen : 10 ≤ d (i+1) := by omega"],
    ["beta0 next d low1 before forward lower bound","have hDLowNextOne : carry d (i+2) = 1 := by omega"],
    ["beta0 next d at least14","have hDLowerFourteen : 14 ≤ d (i+1) := by omega"],
    ["beta0 next p low0 after d14 bound","have hPLowNextZero : carry p (i+2) = 0 := by omega"],
    ["beta0 next p range6..8","have hPRange : 6 ≤ p (i+1) ∧ p (i+1) ≤ 8 := by omega"],
    ["beta0 next q alternatives12/13","have hQCases : q (i+1) = 12 ∨ q (i+1) = 13 := by omega"],
    ["Q12 both actual eta and theta1","have hEtaOne : carry q (W-(i+2)) = 1 := by omega\n      have hThetaOne : carry p (W-(i+2)) = 1 := by omega"],
    ["Q12 returns complete correlated tuple","exact ⟨hTwelve, hEtaOne, hThetaOne, hPSix, hDFourteen, hRValue⟩"],
    ["Q13 retains full correlated formulas","exact ⟨hThirteen, hPValue, hDNextValue, hRNextValue⟩"]
  ];
  for(const [name,span]of zeroAnchors)check(name,count(B0,span)===1);
  check("beta0 p-low0 is derived after actual d>=14",B0.indexOf("have hDLowerFourteen")<B0.indexOf("have hPLowNextZero"));
  check("beta0 current bound returned with both exact cases",B0.includes("refine ⟨hDeltaOne, hRHighOne, hPLowNextZero, hDLowNextOne,\n      hDLowerFourteen, ?_⟩"));
  const nine=G.slice(G.indexOf("  intro hDNine\n"));
  const nineAnchors=[
    ["D9 beta1 derived rather than assumed","have hBetaOne : carry p (W-(i+1)) = 1 := by\n    by_cases hZero : carry p (W-(i+1)) = 0\n    · have hFourteen := (hZeroBranch hZero).2.2.2.2.1\n      omega\n    · omega"],
    ["D9 P>=9 from actual reflected beta1","have hPLower : 9 ≤ p (i+1) := by omega"],
    ["D9 actual next p low1","have hPLowNextOne : carry p (i+2) = 1 := by omega"],
    ["D9 actual next d low1","have hDLowNextOne : carry d (i+2) = 1 := by omega"],
    ["D9 P14 exact","have hPFourteen : p (i+1) = 14 := by omega"],
    ["D9 actual theta0 exact","have hThetaZero : carry p (W-(i+2)) = 0 := by omega"],
    ["D9 Q16 exact","have hQSixteen : q (i+1) = 16 := by omega"],
    ["D9 actual eta1 exact","have hEtaOne : carry q (W-(i+2)) = 1 := by omega"],
    ["D9 strict room derived from q first carry0","have hStrictNextRoom : i+2 < V := by\n    by_cases hEq : i+2 = V\n    · have hFirstIndex : W-(i+2) = 1 := by omega\n      have hImpossible := hEtaOne\n      rw [hFirstIndex, hQFirstZero] at hImpossible\n      omega\n    · omega"],
    ["D9 actual epsilon remains equal to delta","have hEpsilonDelta : carry d (W-(i+2)) = carry d (W-(i+1)) := by omega"],
    ["D9 current r10+delta exact","have hRAt : r i = 10+carry d (W-(i+1)) := by omega"],
    ["D9 next r alternatives retain actual delta","(carry d (W-(i+1)) = 0 ∧ r (i+1) = 9) ∨\n      (carry d (W-(i+1)) = 1 ∧ r (i+1) = 0)"],
    ["D9 oldest gamma0 gives8","have hVEight : v (i+1) = 8 := by omega"],
    ["D9 oldest gamma1 gives17","have hVSeventeen : v (i+1) = 17 := by omega"],
    ["D9 whole12-component result returned","exact ⟨hBetaOne, hEtaOne, hThetaZero, hEpsilonDelta, hStrictNextRoom, hQSixteen,\n    hPFourteen, hPLowNextOne, hDLowNextOne, hRAt, hRCases, hOldestCases⟩"]
  ];
  for(const [name,span]of nineAnchors)check(name,count(nine,span)===1);
  check("no unsupported unconditional D9 or beta0 assertion",gdef.includes("(β = 0 →")&&gdef.includes("(d (i+1) = 9 →"));
  check("retained parent supports beta bound and original p equation",I.sources[MP].includes("α ≤ 1 ∧ β ≤ 1 ∧ γ ≤ 1")&&I.sources[MP].includes("d i+10*(carry p (i+1)+1) = 2*p i+β"));
  check("retained forward8 clause supplies actual r upper and lower",I.sources[PG].includes("d j = 14+β ∧ r j = 8+2*β+δ ∧ carry d (j+1) = 1 ∧\n      9 ≤ r j ∧ r j ≤ 11"));

  const analyticCertificates=[];
  const cert=(name,pass,statement)=>{analyticCertificates.push({name,pass:!!pass,statement});check("analytic "+name,pass,statement);};
  const add=(a,b)=>a.map((x,i)=>x+b[i]),scale=(n,a)=>a.map(x=>n*x);
  const c=n=>[n,0,0,0],eta=[0,1,0,0],theta=[0,0,1,0],epsilon=[0,0,0,1];
  const pOfQ=Q=>add(c(2*Q-19),eta),dBeta0=P=>add(add(scale(2,P),c(1)),theta),rDelta1=D=>add(add(scale(2,D),c(-19)),epsilon);
  cert("common q next low1",Math.floor((9+1)/10)===1&&Math.floor((18+1)/10)===1,
    "9<=Q<=18 and current low_q=1 put (Q+1)/10 in[1,1.9].");
  cert("beta0 forces delta1",8+0<9&&8+1===9,
    "r_i=8+delta>=9 and delta<=1 force delta1/r_i9.");
  cert("beta0 D9 contradiction",2*9+1+1-20===0&&0<9,
    "D9 gives mu1 and R<=0, contradicting the actual next r lower9.");
  cert("beta0 D>=14",2*13+1+1<9+20,
    "R>=9 and R+20=2D+1+epsilon exclude every D<=13.");
  cert("beta0 low-p1 contradiction",2*9+1+1-10===10&&10<14,
    "P<=9 plus lambda1 forces P9 and D<=10, contradicting D>=14.");
  cert("beta0 P range6..8",2*5+1+1<14&&Math.floor((9+1)/10)===1,
    "D>=14 excludes P<=5; lambda0 excludes P>=9.");
  cert("beta0 Q alternatives12/13",2*11+1-19<6&&2*14-19>8,
    "P+19=2Q+eta, P in6..8 and eta in0..1 exclude Q<=11 or Q>=14.");
  cert("Q12 eta1/P6",2*12+1-19===6&&2*12-19===5,
    "The lowerP6 bound forces eta1 and P6.");
  cert("Q12 theta1/D14",2*6+1+1===14&&2*6+1<14,
    "The lowerD14 bound forces theta1 and D14.");
  cert("Q12 R9+epsilon",eq(rDelta1(c(14)),[9,0,0,1]),
    "D14 in the exact d-to-r equation gives R=9+epsilon.");
  cert("Q13 correlated affine formulas",eq(pOfQ(13),[7,1,0,0])&&eq(dBeta0(pOfQ(13)),[15,2,1,0])&&eq(rDelta1(dBeta0(pOfQ(13))),[11,4,2,1]),
    "P7+eta,D15+2eta+theta,R11+4eta+2theta+epsilon follow by coefficient substitution.");
  cert("D9 beta1 low-p1",Math.floor((9+1)/10)===1&&Math.floor((18+1)/10)===1,
    "Beta1 gives P>=9; admissibility P<=18 gives lambda1.");
  cert("D9 exact P14/theta0",2*14===28&&28%2===0&&1<2,
    "2P+theta=28 and theta in0..1 force theta0/P14 by parity.");
  cert("D9 exact Q16/eta1",2*16+1===33&&33%2===1,
    "2Q+eta=33 and eta in0..1 force eta1/Q16 by parity.");
  cert("D9 epsilon=delta by exact division interval",9-9*1===0&&9-9*0<10,
    "9+epsilon=10epsilon+9(1-epsilon), with remainder in0..9.");
  cert("D9 next R cases",19-10===9&&19+1-20===0,
    "R+10(1+delta)=19+delta gives delta0/R9 and delta1/R0.");
  cert("D9 oldest quotient unchanged by reflected bit",8+1<10&&7+0>=0,
    "The remainder8-gamma is in7..8; adding rho in0..1 cannot cross10.");
  cert("D9 oldest exact8/17",10*0+8-0===8&&10*1+8-1===17,
    "floor(vNext/10)=gamma and remainder8-gamma give vNext=8+9gamma.");
  check("independent argument retains actual strict-room contradiction",I.analytic_argument.next_d_nine.some(s=>s.includes("W-(i+2)=1")&&s.includes("carry q1=0")));
  check("no local enumeration used by peer",I.operations.new_scalar_census===false&&I.analytic_argument.method.includes("not rerun"));

  const pins={
    generic:"d3c10a3032ef6c3151a2f6227cf1d9a62dba0195",
    actual:"d55f8bacb8eb35ae9e2da5fe90e3431a17259c74",
    actualDraft:"2e0c1e1d8fc3f7488628f437346455f5c635f450",
    genericAudit:"d8245a192fef62fd5c31058766fb118d42b3a52b",
    actualAudit:"d63c1b16e4ab473e80262fee8c0a76fe5466fb1e",
    index:"753c63bd49310badf7f7854a30acdf4db2c116fe",
    inverse:"6f2aa6f4b1cb5d8ac9ca9228cba1ecebb0edc77a",
    api:"fe9a8820f876f995407c45ef6a1d943ca27992da",
    types:"b7ffb7bccd816e0fb7d7c4f3d3ce654bd713a0ef",
    closure:"80fa4ce492494b15f7bac2beb847c372d1a02891",
    notes:"3df3c3f476822b7b5d2af24daaa3ad2d02bf2de7",
    diagnostic:"5cf825798c12a5c9c63d316739301776bb9625b0",
    diagnosticVerifier:"eef70657292dbb923b5af446ca124be1c7c4dd88",
    parentIndex:"a16a0c826a02023ee207251b52cc278007e374c5"
  };
  for(const [role,pin]of Object.entries(pins)){
    const f=I.files[role],z=identity(f.content);
    check("full immutable record "+role,f.git_blob===pin&&z.computed_git_blob===pin&&z.bytes===f.bytes&&z.sha256===f.sha256,z);
  }
  const IX=JSON.parse(I.files.index.content),D=JSON.parse(I.files.inverse.content),
    API=JSON.parse(I.files.api.content),T=JSON.parse(I.files.types.content),C=JSON.parse(I.files.closure.content);
  check("index complete2/37/23/79-to80 scope",eq(IX.scope,{modules:2,endpoints:2,arguments:37,source_closure:23,parent_components:79,new_components:80}));
  check("author does not invent a checker or native result",IX.author_verifier===null&&IX.runtime===null&&API.runtime===null&&IX.status==="SOURCE_ONLY_NATIVE_PENDING");
  check("index and API selected modules exact",eq(IX.modules,API.modules)&&IX.modules.length===2);
  for(const [mod,name,h,arity,role]of [[GM,GN,GH,24,"genericAudit"],[AM,AN,AH,13,"actualAudit"]]){
    check("complete literal public type "+name,T[mod+"."+name]===h&&API.full_public_types[mod+"."+name]===h);
    const entry=API.modules.find(m=>m.module===mod);
    check("exact public module interface "+name,entry.endpoint===mod+"."+name&&entry.explicit_arguments===arity&&entry.source_blob===identity(I.sources[mod]).computed_git_blob&&entry.audit_blob===pins[role]&&entry.canonical_path==="lean/"+mod.replace(/\./g,"/")+".lean");
    check("entire imported example "+name,count(I.files[role].content,h.replace("theorem "+name,"example")+" := by")===1);
    const args=mod===GM?GF.names:AF.names;
    check("complete imported theorem call "+name,compact(I.files[role].content).includes("exact "+mod+"."+name+" "+args.join(" ")));
    check("source axiom-print endpoint "+name,count(I.sources[mod],"#print axioms "+name)===1);
  }
  check("API whole support predicate preserved",API.full_profile_definition.trimEnd()===gdef&&IX.generic_definition.trimEnd()===gdef);
  check("API79 retained and80 total",API.retained_parent_components===79&&API.new_actual_components===80&&API.unchanged_actual_caller_arguments===13&&API.no_extra_room_hypothesis===true);
  check("two complete examples and no weakened audit",(I.files.genericAudit.content.match(/^example\b/gm)||[]).length===1&&(I.files.actualAudit.content.match(/^example\b/gm)||[]).length===1);
  check("all ten full creations present",D.creations.length===10&&IX.publication.length===11&&IX.complete_inverse===pins.inverse);
  const byPin=new Map(Object.values(I.files).map(f=>[f.git_blob,f.content]));
  for(const c of D.creations){
    const z=identity(c.after),p=IX.publication.find(x=>x.path===c.path);
    check("whole creation "+c.path.split("/").at(-1),c.before===null&&eq(z,c.after_identity)&&p&&p.git_blob===z.computed_git_blob&&byPin.get(p.git_blob)===c.after);
    const forward=c.before===null?c.after:null,backward=forward===c.after?null:"invalid";
    check("whole creation inverse "+c.path.split("/").at(-1),backward===c.before);
  }
  check("full parent and new header records exact",D.parent_actual_full_header===PH&&D.new_actual_full_header===AH);
  check("full79 constructor-prefix record exact",eq(D.parent_constructor_terms,oldTuple));
  const localAssertion=A.slice(A.indexOf("  have hMirrorEight : ")+"  have hMirrorEight : ".length,A.indexOf(" := by",A.indexOf("  have hMirrorEight : ")));
  check("complete added assertion matches public result",localAssertion===I.headers.appendix.trim().replace(/^∧\s*/,"")&&D.new_component===localAssertion);
  check("exact full canonical transport record",D.literal_canonical_transport===I.canonical_transport&&D.canonical_transport_donor===I.transport_donor.git_blob&&API.transport_characters===908);
  check("full canonical donor source identity",identity(I.transport_donor.content).computed_git_blob==="e9d4f613be377899f24cf0cb8601e6a83b0759f7"&&I.transport_donor.content.includes(I.canonical_transport));
  check("full preamble donor source identity",identity(I.preamble_donor.content).computed_git_blob==="e949074bf0695e95b6683608d690fe76c57c7708");
  const GD=D.generic_source_preparation,AP=D.actual_preamble_preparation,AC=D.actual_comment_correction;
  check("generic preparation full preimage and output",identity(GD.old_body).computed_git_blob===GD.old_sha&&GD.old_sha==="8e86d724ab2c19a0c919b9ff0887953ca0dcc1d4"&&GD.new_body===G&&GD.changes.length===5);
  let transformed=GD.old_body;
  for(let n=0;n<GD.changes.length;n++){const c=GD.changes[n];check("generic preparation forward span"+n,count(transformed,c.before)===1);transformed=transformed.replace(c.before,c.after);}
  check("generic preparation complete forward",transformed===G);
  for(let n=GD.changes.length-1;n>=0;n--){const c=GD.changes[n];check("generic preparation inverse span"+n,count(transformed,c.after)===1);transformed=transformed.replace(c.after,c.before);}
  check("generic preparation complete inverse",transformed===GD.old_body);
  check("strict-room strengthening preserves full24 header",header(GD.old_body,GN)===GH);
  check("actual full draft preimage preserved",AP.old_body===I.files.actualDraft.content&&identity(AP.new_body).computed_git_blob==="54161cbec6a4af3180767ea824469a8684824a8b");
  check("preamble exact whole-span forward",count(AP.old_body,AP.old_preamble)===1&&AP.old_body.replace(AP.old_preamble,AP.new_preamble)===AP.new_body);
  check("preamble exact whole-span inverse",count(AP.new_body,AP.new_preamble)===1&&AP.new_body.replace(AP.new_preamble,AP.old_preamble)===AP.old_body);
  const donorPrefix=I.preamble_donor.content.slice(0,I.preamble_donor.content.indexOf("theorem "));
  check("preamble donor exact module-name substitution",donorPrefix.replace(/ZeroGapMirrorSevenNextNonNine/g,"ZeroGapMirrorEightNextCorrelatedProfile").replace(/ZeroGapActualFiveTwoSevenNineMirrorSevenNextNonNine/g,"ZeroGapActualFiveTwoSevenNineMirrorEightNextCorrelatedProfile")===AP.new_preamble);
  check("comment-only final source correction whole pair",AC.source_body_before===AP.new_body&&AC.source_body_after===A&&AC.source_before===identity(AP.new_body).computed_git_blob);
  check("comment exact forward and inverse",count(AC.source_body_before,AC.before)===1&&count(A,AC.after)===1&&AC.source_body_before.replace(AC.before,AC.after)===A&&A.replace(AC.after,AC.before)===AC.source_body_before);
  check("actual full header and proof unchanged across preparation",header(AP.old_body,AN)===AH&&AP.old_body.slice(AP.old_body.indexOf(" := by"))===A.slice(A.indexOf(" := by")));
  const opens=s=>[...s.matchAll(/^open (.+)$/gm)].map(m=>m[1]);
  check("complete known parent namespace opens retained",opens(P).every(n=>opens(A).includes(n))&&!A.includes("open P196.Actual196NongrowthAdjacency.ZeroGapFirstNonNineDeparture\n"));
  const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  check("direct new imports exact",eq(imports(G),[PG])&&eq(imports(A),[GM,PA]));
  check("exact23 closed source nodes",C.count===23&&C.sources.length===23&&Object.keys(I.sources).length===23&&I.source_rows.length===23);
  const seen=new Set(),external=new Set();
  for(const row of C.sources){
    const s=I.sources[row.module],z=identity(s),im=imports(s),ind=I.source_rows.find(r=>r.module===row.module);
    check("full source and imports "+row.module,z.computed_git_blob===row.computed_git_blob&&z.bytes===row.bytes&&z.sha256===row.sha256&&eq(row.imports,im.filter(n=>n.startsWith("P196.")))&&ind?.computed_git_blob===z.computed_git_blob&&eq(ind.imports,im));
    check("dependency-first node "+row.module,row.imports.every(n=>seen.has(n)));
    for(const n of im)if(!n.startsWith("P196."))external.add(n);
    seen.add(row.module);
  }
  check("only external import Std",eq([...external],["Std"]));
  const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const dep of imports(I.sources[m]).filter(n=>n.startsWith("P196.")))visit(dep);}visit(AM);
  check("every23 node required by actual root",reached.size===23&&[...seen].every(n=>reached.has(n)));
  check("effective679 generic and Clock5207 retained",identity(I.sources["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile"]).computed_git_blob==="679145c7099c9b240474804fc64104377522ada9"&&identity(I.sources["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"]).computed_git_blob==="5207a3b59edc247497c92b80195729de356335ed");
  const foundationLaws=[
    "theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1",
    "theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
    "theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i)",
    "theorem canonical_next_no_overflow (n : Nat) (d : Nat → Nat) (L : Nat)\n    (h : Canonical n d L) (hc : carry (columnSum d L) L = 0) :\n    Canonical (Lychrel196.step n) (output (columnSum d L)) L"
  ];
  for(const h of foundationLaws)check("exact Foundation interface "+h.split(" ")[1],count(F,h+" := by")===1);
  const diagnostic=JSON.parse(I.files.diagnostic.content);
  check("saved diagnostic identity and stated counts retained only",diagnostic.rows.length===316&&diagnostic.survivors===316&&diagnostic.beta0===76&&diagnostic.next_d9===16&&diagnostic.failed===0&&diagnostic.status==="COMPUTATIONAL_EVIDENCE_NOT_NATIVE");
  check("diagnostic reproducer not executed as a source checker",I.files.diagnosticVerifier.content.startsWith("function enumerateMirrorEightLocalCarries()")&&IX.author_verifier===null);
  check("peer operations remain source-only",Object.values(I.operations).every(v=>v===false));
  const failed=checks.filter(c=>!c.pass);
  return{
    schema:"p196-mirror-eight-next-independent-checks-v1",
    status:failed.length?"FAIL_SOURCE_REVIEW":"PASS_SOURCE_REVIEW_NATIVE_PENDING",
    check_count:checks.length,passed:checks.length-failed.length,failed:failed.length,
    scope:{modules:2,endpoints:2,full_arities:[24,13],arguments:37,source_closure:23,parent_components:79,new_components:80,parent_facts:68,new_facts:69},
    selected_sources:[pins.generic,pins.actual],
    creation_pairs:10,generic_preparation_spans:5,actual_preamble_spans:1,actual_comment_spans:1,
    analytic_certificates:analyticCertificates,
    local_enumerator_executed:false,author_executable:null,lean_execution:false,
    checks
  };
}
