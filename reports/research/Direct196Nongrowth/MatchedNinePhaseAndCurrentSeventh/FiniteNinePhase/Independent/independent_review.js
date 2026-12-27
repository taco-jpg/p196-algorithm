"use strict";
const {H,U}=new Function(input.engine+"return {H,U};")();
const {sig,body,args}=new Function("U",input.parser+"return {sig,body,args};")(U);
const compact=s=>s.replace(/\s+/g,""),checks=[];
function ck(name,passed,evidence=null){checks.push({name,passed:!!passed,evidence});if(!passed)throw Error(name);}
const files=input.files;
for(const[n,r]of Object.entries(files))ck("Exact whole input "+n,["bytes","sha256","git_blob"].every(k=>H.textPin(r)[k]===input.pins[n][k]),input.pins[n]);
const s=files["source.lean.txt"],a=files["ImportedAudit.lean.txt"],f=files["context/Foundation.lean.txt"];
const donor=files["context/first_nonzero_donor.lean.txt"],point=files["context/matched_offset.lean.txt"];
const metadata=JSON.parse(files["ENDPOINTS.json"]),bi=JSON.parse(files["BUILD_INPUTS.json"]);
const mod="P196.Direct196Nongrowth.ResidualThirdMatchedNinePhase",name="physical_three_twelve_first_non_nine",full=mod+"."+name;
const d=sig(s,name),ad=sig(a,"","example"),pr=body(s,name);
ck("Exact assigned source",H.textPin(s).git_blob==="a6994329454f0f80011e8c0e8ad224d48f7bb483");
ck("Exact assigned audit",H.textPin(a).git_blob==="3026e76a78c2516ed18f4e3713a74b4237409049");
ck("Sole matched-offset import",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.GrowingMatchedOffset"]));
ck("One public theorem and public phase function",(s.match(/^theorem /gm)||[]).length===1&&(s.match(/^def /gm)||[]).length===1);
ck("Full10 ordered domain",JSON.stringify(d.names)===JSON.stringify(["m","k","N","hm","hk","hRoom","hGrow","hMK","hK5","hM6"]),d.names);
ck("Full10 audit exact ordered domain",JSON.stringify(ad.names)===JSON.stringify(d.names));
ck("Full10 binder groups match literally modulo whitespace",JSON.stringify(ad.groups.map(compact))===JSON.stringify(d.groups.map(compact)));
ck("Full complete conclusion matches literal audit",compact(ad.returnType)===compact(d.returnType));
const expectedDomains={m:"Nat → Nat",k:"Nat → Nat",N:"Nat",hm:"Admissible N m",hk:"Admissible (N+1) k",hRoom:"13≤N",hGrow:"carry m N=1",hMK:"∀ i, i<N+1 → nextColumns m N i=k i",hK5:"k 5=12",hM6:"m 6=3 ∨ m 6=12"};
const domains={};for(const g of d.groups){const k=g.indexOf(":");for(const n of g.slice(1,k).trim().split(/\s+/))domains[n]=g.slice(k+1,-1).trim();}
for(const[n,type]of Object.entries(expectedDomains))ck("Exact public premise "+n,compact(domains[n])===compact(type),domains[n]);
const expectedResult="∃ j, 7≤j ∧ j≤N-5 ∧ k j≠9 ∧ (∀ i, 7≤i → i<j → k i=9) ∧ (∀ n, 7+n≤j → (phaseBase n=3 ∨ phaseBase n=6) ∧ m (6+n)=phaseBase n+9*carry m (7+n) ∧ backCarry m N (6+n)=carry m (7+n)) ∧ (∀ h, N=2*h → j≤h)";
ck("Complete finite first-exit and phase statement exact",compact(d.returnType)===compact(expectedResult));
ck("No additional free cut or width premise",d.names.length===10&&!d.binderText.includes("backCarry")&&!d.binderText.includes("hEven"));
ck("No assertion about M at the exit column itself",d.returnType.includes("m (6+n)")&&d.returnType.includes("7+n≤j")&&!d.returnType.includes("m j"));
ck("Inclusive exit and center equality retained",d.returnType.includes("j≤N-5")&&d.returnType.includes("7+n≤j")&&d.returnType.includes("j≤h"));
ck("Actual orbit and whole-branch exclusion absent",!/\borbit\b|\bFalse\b/.test(d.returnType));
ck("Literal audit full10 application",compact(body(a,"","example"))===compact("by exact "+full+" "+d.names.join(" ")));
for(const q of ["#check @"+full,"#print "+full,"#print axioms "+full])ck("Full audit query "+q,a.includes(q));
ck("Source axiom query",s.includes("#print axioms "+name));
ck("All source options unchanged",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(o=>s.includes("set_option "+o)));
ck("Required lexical scope present",s.includes("open DecimalDigits FoldedDecimal DecimalZeroGap")&&a.includes("open DecimalDigits FoldedDecimal DecimalZeroGap"));
ck("All delimiters balanced",U.balanced(s)&&U.balanced(a));
const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
ck("No admission placeholder or unsafe proof shortcut",!/\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b/.test(clean));
ck("No unavailable classical shorthand",!/\bby_contra\b/.test(clean));
ck("Exact full metadata endpoint",metadata.module===mod&&metadata.endpoint===full&&metadata.full_arguments===10);
ck("Metadata names and whole statement exact",JSON.stringify(metadata.arguments)===JSON.stringify(d.names)&&metadata.complete_statement===d.returnType);
ck("Metadata source and audit pins exact",metadata.source.git_blob===H.textPin(s).git_blob&&metadata.audit.git_blob===H.textPin(a).git_blob);
ck("Metadata does not assert native acceptance",metadata.status==="SOURCE_ONLY_UNCOMPILED");
ck("Copied first-nonzero helper is whole literal donor",U.decl(s,"first_nonzero_upto")===U.decl(donor,"first_nonzero_upto"));
ck("Metadata first-nonzero source and helper pins exact",metadata.copied_first_nonzero.source.git_blob===H.textPin(donor).git_blob&&metadata.copied_first_nonzero.helper.git_blob===H.textPin(bi.firstNonzeroHelper).git_blob&&U.decl(s,"first_nonzero_upto")===bi.firstNonzeroHelper+"\n");
const firstPeer=JSON.parse(files["context/first_nonzero_donor_independent_198_20.json"]),pointPeer=JSON.parse(files["context/matched_offset_independent_119_15.json"]);
ck("First-nonzero donor independent198+20 bound",H.textPin(files["context/first_nonzero_donor_independent_198_20.json"]).git_blob==="cde0774978167707ee8669a05c710cc6f4ebd731"&&firstPeer.passed===198&&firstPeer.findings.length===20);
ck("Matched-offset independent119+15 bound",H.textPin(files["context/matched_offset_independent_119_15.json"]).git_blob==="3c02fe3ca11d768e26228f9dc1c657944c899119"&&pointPeer.passed===119&&pointPeer.findings.length===15);
ck("Reviewed actual matched-offset source and audit exact",pointPeer.source.git_blob===H.textPin(point).git_blob&&pointPeer.audit.git_blob===H.textPin(files["context/matched_offset.ImportedAudit.lean.txt"]).git_blob);
ck("Earlier helper reviews are reused without reexecution",input.qualification.prior_reviews_reused_not_reexecuted===true);
const phase=U.decl(s,"phaseBase"),phaseCases=U.decl(s,"phaseBase_cases");
ck("Phase starts at3 and alternates by9-minus",compact(phase)==="defphaseBase:Nat→Nat|0=>3|n+1=>9-phaseBasen");
ck("Phase range proven by ordinary induction",phaseCases.includes("induction n with")&&phaseCases.includes("change 9-phaseBase n=3 ∨ 9-phaseBase n=6"));
ck("Both phase branches retained",phaseCases.includes("exact Or.inr (by omega)")&&phaseCases.includes("exact Or.inl (by omega)"));
ck("Two exact phase transitions",9-3===6&&9-6===3);
const phaseDef=U.decl(s,"MatchedPhase");
ck("Private matched predicate has exact previous coefficient and actual cut",compact(phaseDef)==="privatedefMatchedPhase(q:Nat→Nat)(Libase:Nat):Prop:=q(i-1)=base+9*carryqi∧backCarryqL(i-1)=carryqi");
ck("MatchedPhase proposition is expanded in public result",!d.returnType.includes("MatchedPhase"));
const initial=U.decl(s,"three_twelve_initial_phase"),initialSig=sig(s,"three_twelve_initial_phase");
ck("Initial phase has only five arguments",initialSig.names.length===5&&compact(initialSig.returnType)==="MatchedPhaseqL73");
ck("Initial phase accepts both M6 values",initial.includes("(hSix : q 6=3 ∨ q 6=12)"));
ck("Initial low equation is actual current column6",initial.includes("have hLowEq := column_equation q 6"));
ck("Initial low output bound retained",initial.includes("have hLowOutput := output_bounded q 6"));
ck("Initial lower bit from actual admissibility",initial.includes("carry_bounded q L hq.2.2.1 6 (Nat.le_of_lt hRoom)"));
ck("Initial reflected equation uses actual symmetry and room",initial.includes("back_column_equation q L 6 hq.2.2.2.1 hRoom"));
ck("Initial reflected output index is exact",initial.includes("output_bounded q (L-1-6)")&&initial.includes("change backOutput q L 6≤9 at hBackOutput"));
ck("Initial inner bit is exact actual back7",initial.includes("carry_bounded q L hq.2.2.1 (L-7) (Nat.sub_le _ _)")&&initial.includes("change backCarry q L 7≤1 at hInnerBit"));
ck("Initial numeric successors normalized explicitly",initial.includes("simp only [Nat.reduceAdd] at hLowEq hBackEq"));
ck("Initial exact matched state unfolded",initial.includes("change q 6=3+9*carry q 7 ∧ backCarry q L 6=carry q 7"));
ck("Initial proof splits only supplied3/12 alternatives",initial.includes("rcases hSix with hThree | hTwelve <;> constructor <;> omega"));
const initialCert=[
 {q:3,sum_min:3,sum_max:4,quotient:0,base:3},
 {q:12,sum_min:12,sum_max:13,quotient:1,base:3}
];
for(const x of initialCert)ck("Initial column inequality certificate q="+x.q,x.sum_min===x.q&&x.sum_max===x.q+1&&x.sum_min>=10*x.quotient&&x.sum_max<10*(x.quotient+1)&&x.q===x.base+9*x.quotient,x);
const advance=U.decl(s,"matched_phase_advance"),advanceSig=sig(s,"matched_phase_advance");
ck("Phase advance exact resulting cursor and base",compact(advanceSig.returnType)==="MatchedPhaseqL(i+1)(9-base)");
ck("Phase advance has original interior/growth/current nine",advanceSig.binderText.includes("0<i ∧ i<L")&&advanceSig.binderText.includes("carry q L=1")&&advanceSig.binderText.includes("nextColumns q L i=9"));
ck("Offset regularity comes from both3/6 cases",advance.includes("have hOffset : 1≤9-base ∧ 9-base≤8 := by\n    rcases hBase with hThree | hSix <;> omega"));
ck("Actual output9 normalized to base plus complement",advance.includes("have hNext : nextColumns q L i=base+(9-base) := by\n    rcases hBase with hThree | hSix <;> omega"));
const tag="P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset",at=advance.indexOf(tag),stop=advance.indexOf("\n  change q",at);
const actual=args(advance.slice(at+tag.length,stop).trim()),pt=sig(point,"physical_matched_growing_offset");
const expected=["q","L","i","base","(9-base)","(carry q i)","hq","hRoom","hGrow","hPhase.1","rfl","hPhase.2","hNext","hOffset"];
ck("One complete matched14 call",U.count(advance,tag)===1&&actual.length===14&&pt.names.length===14);
const map={};for(let j=0;j<14;j++){map[pt.names[j]]=actual[j];ck("Matched14 phase argument "+(j+1)+" "+pt.names[j],compact(actual[j])===compact(expected[j]),{parameter:pt.names[j],argument:actual[j]});}
ck("Actual old low matched reflexively",map.h==="(carry q i)"&&map.hLow==="rfl");
ck("Phase receives both old coefficient and reflected match",map.hPrevious==="hPhase.1"&&map.hBackPrevious==="hPhase.2");
ck("Advance normalizes predecessor index before output carry rewrite",advance.includes("have hIndex : i+1-1=i := by omega")&&advance.includes("rw [hIndex,hStep.2]"));
ck("Advance returns exact helper coefficient and reflexive match",advance.includes("exact ⟨hStep.1,rfl⟩"));
ck("Finite endpoint from K symmetry at actual index5",pr.includes("have hReflection := hk.2.2.2.1 5 (by omega)"));
ck("Reflected K5 endpoint index normalized exactly",pr.includes("have hRefIndex : N+1-1-5=N-5 := by omega")&&pr.includes("rw [hRefIndex] at hReflection"));
ck("Endpoint K value12 preserves original hypothesis",pr.includes("have hRight : k (N-5)=12 := hReflection.symm.trans hK5"));
ck("Closed search endpoint starts7 and has N-12 steps",pr.includes("have hEndIndex : 7+(N-12)=N-5 := by omega"));
ck("Indicator endpoint is explicitly nonzero",pr.includes("(if k (7+(N-12))=9 then (0 : Nat) else 1)≠0")&&pr.includes("rw [hEndIndex,hRight]\n    decide"));
ck("First-nonzero helper receives indicator and exact interval",pr.includes("first_nonzero_upto (fun i => if k i=9 then 0 else 1)\n      7 (N-12) hEnd"));
ck("First exit upper bound transported to N-5",pr.includes("have hBound : j≤N-5 := by omega"));
ck("Indicator nonzero yields actual K_j non-nine",pr.includes("have hNotNine : k j≠9 := by\n    intro hNine\n    apply hIndicator\n    simp only [hNine,if_true]"));
ck("Every earlier indicator zero yields actual K_i nine",pr.includes("have hZero := hBeforeIndicator i hi hij")&&pr.includes("simp only [if_neg hNine] at hZero"));
ck("Complete first-nine interval is strict before j",pr.includes("have hBefore : ∀ i, 7≤i → i<j → k i=9 := by"));
ck("Initial actual phase uses only original M6 and room",pr.includes("three_twelve_initial_phase m N hm (by omega) hM6"));
ck("Phase induction statement includes every n through exit",pr.includes("have hPhases : ∀ n, 7+n≤j →\n      MatchedPhase m N (7+n) (phaseBase n) := by"));
ck("Phase induction is on n with bounded IH",pr.includes("intro n\n    induction n with")&&pr.includes("have hPrevious := ih (by omega)"));
ck("Base phase normalized by definitions only",pr.includes("simpa only [Nat.add_zero,phaseBase] using hInitial"));
ck("Step uses actual M→K and earlier first-nine interval",pr.includes("(hMK (7+n) (by omega)).trans (hBefore (7+n) (by omega) (by omega))"));
ck("Advance has both strict room obligations discharged internally",pr.includes("matched_phase_advance m N (7+n) (phaseBase n)\n          hm ⟨by omega,by omega⟩ hGrow (phaseBase_cases n) hPrevious hNextNine"));
ck("Successor phase cursor normalized by addition association",pr.includes("simpa only [Nat.add_assoc,phaseBase] using hStep"));
ck("All explicit phase rows derive from same hPhases",pr.includes("have hAt := hPhases n hn"));
ck("Public predecessor row index6+n normalized explicitly",pr.includes("have hIndex : 7+n-1=6+n := by omega"));
ck("Full matched relation expanded from private predicate",pr.includes("simpa only [MatchedPhase,hIndex] using hAt"));
ck("Every phase retains3/6 disjunction",pr.includes("refine ⟨phaseBase_cases n,?_⟩"));
ck("Even-N case distinguishes inclusive bound",pr.includes("by_cases hBeforeCenter : j≤h\n    · exact hBeforeCenter"));
ck("Even-N contradiction gets h>=7 internally",pr.includes("have hHLower : 7≤h := by omega"));
ck("Only strict-before-exit assumption produces center nine",pr.includes("have hHNine : k h=9 := hBefore h hHLower (by omega)"));
ck("Parity uses K width N+1 center, not M center",pr.includes("have hParity := hk.2.2.2.2 h (by omega) (by omega)"));
ck("Parity contradiction uses exactly center9",pr.includes("rw [hHNine] at hParity\n      omega"));
ck("Final tuple retains every complete field",pr.trim().endsWith("exact ⟨j,hJLower,hBound,hNotNine,hBefore,hRows,hEvenNCenter⟩"));
const admiss=compact(U.decl(f,"Admissible"));
ck("Foundation admissibility exact symmetry",admiss.includes("(∀i,i<L→qi=q(L-1-i))"));
ck("Foundation admissibility exact center parity",admiss.includes("(∀i,i<L→i=L-1-i→qi%2=0)"));
ck("Foundation current column equation exact",compact(sig(f,"column_equation").returnType)==="outputqi+10*carryq(i+1)=qi+carryqi");
ck("Foundation reflected column equation supplies actual back7",compact(sig(f,"back_column_equation").returnType)==="backOutputqLi+10*backCarryqLi=qi+backCarryqL(i+1)");
ck("Foundation output digit bound exact",compact(sig(f,"output_bounded").returnType)==="outputqi≤9");
ck("Foundation carry bound includes last index",compact(sig(f,"carry_bounded").returnType)==="∀i,i≤L→carryqi≤1");
ck("Build input preserves exact matched dependency",bi.matchedSource===point&&bi.matchedAudit===files["context/matched_offset.ImportedAudit.lean.txt"]);
ck("Build input preserves exact first-nonzero donor",bi.firstNonzeroSource===donor&&bi.firstNonzeroHelper+"\n"===U.decl(s,"first_nonzero_upto"));
const rebuilt=new Function("input",files["build_source.js"])(bi);
ck("Whole source construction replay exact",rebuilt.source===s,H.textPin(rebuilt.source));
ck("Whole literal audit construction replay exact",rebuilt.audit===a,H.textPin(rebuilt.audit));
ck("Whole metadata construction replay exact",JSON.stringify(rebuilt.metadata,null,2)+"\n"===files["ENDPOINTS.json"]);
const findings=[
 {topic:"domain",finding:"The exact full10 domain uses two admissible rows of widths N and N+1, actual growth/nextColumns transport, N>=13, K5=12 and M6=3 or12."},
 {topic:"finite endpoint",finding:"K symmetry sends index5 to N-5; the given K5=12 supplies a non-nine endpoint without a search or an additional hypothesis."},
 {topic:"first exit",finding:"The literal reviewed first_nonzero_upto helper yields the first non-nine K column in the closed range7..N-5 and every earlier K-nine equality."},
 {topic:"initial phase",finding:"Actual low and reflected column6 equations force the matched base3 state for either M6=3 or12, using only admissibility bounds."},
 {topic:"phase function",finding:"The public phaseBase function starts3 and alternates by9-minus; its3/6 range follows by ordinary induction."},
 {topic:"matched transport",finding:"All14 arguments to the reviewed GrowingMatchedOffset endpoint are bound to the same row, index and actual carries."},
 {topic:"offset",finding:"For base3 or6, the next K-nine output is base+(9-base), with the required regular offset in1..8."},
 {topic:"complete induction",finding:"The bounded induction derives every phase up to the first-exit cursor, using the earlier-nine interval and the original actual M→K map."},
 {topic:"room",finding:"The bound j<=N-5 supplies strict interior room for every phase-advance call; no future room premise is introduced."},
 {topic:"index meaning",finding:"The phase at cursor7+n encodes M at predecessor6+n. The phase statement through cursor j does not assert a continued3/6 coefficient at M_j."},
 {topic:"equality",finding:"The first exit may be7 or N-5; for even N it may equal N/2. Every inclusive boundary remains in the statement."},
 {topic:"even center",finding:"When N=2h, K has odd width2h+1 and center h. Assuming h<j makes K_h=9, contradicting admissible center parity; therefore j<=h."},
 {topic:"audit",finding:"The full10 literal audit contains the entire first-exit interval and every phase/carry field; the private MatchedPhase proposition is expanded."},
 {topic:"reuse",finding:"The matched119+15 and first-nonzero-donor198+20 reviews are bound without reexecution; scalar classification is not repeated."},
 {topic:"scope",finding:"The theorem is conditional on an ordinary growing pair. It proves no actual196 occurrence, persistent recurrence or whole-family exclusion."},
 {topic:"readiness",finding:"No concrete source/API/index blocker was found. This is an independent source/DATA verdict, with native compilation, replay and audit acceptance still pending."},
 {topic:"execution",finding:"No host, native, original-provider, candidate, activation or ref action occurred."}
];
return {schema:"p196-independent-residual-third-matched-nine-phase-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"Support",passed:checks.length,findings,checks,
 source:H.textPin(s),audit:H.textPin(a),metadata:H.textPin(files["ENDPOINTS.json"]),module:mod,endpoint:full,arguments:d.names,complete_public_header:d.header,complete_literal_audit:ad.header,
 helper_pins:{first_nonzero:H.textPin(U.decl(s,"first_nonzero_upto")),phase_cases:H.textPin(phaseCases),initial:H.textPin(initial),advance:H.textPin(advance)},
 matched14_arguments:pt.names.map(n=>({parameter:n,actual:map[n]})),initial_column_certificates:initialCert,
 reviewer_history:{initial_checker:"8da7d467598f9bda8ef2edea72c5a74964321d5f",first_failed_assertion:"Metadata first-nonzero source and helper pins exact",correction:"The builder pins the exact830-byte helper without a terminal LF; the declaration parser returns831 bytes with one terminal LF. Compare the exact stored span and its explicit one-LF normalization separately.",source_changed:false,audit_changed:false},
 reused_reviews:{matched119:H.textPin(files["context/matched_offset_independent_119_15.json"]),first198:H.textPin(files["context/first_nonzero_donor_independent_198_20.json"])},
 qualification:{source_changed:false,audit_changed:false,prior_reviews_reused_not_reexecuted:true,new_scalar_census:false,native:0,host:0,provider_original:0,ref:0}};
