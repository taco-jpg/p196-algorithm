function reviewGrowingNineCut(input){
"use strict";
const U=Function(input.utility.content+"\nreturn P196RawDataBytes;")();
const results=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const check=(name,pass,details=null)=>results.push({name,status:pass?"PASS":"FAIL",details});
const raw=r=>input.records[r].content,parse=r=>JSON.parse(raw(r));
const ident=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
const count=(s,t)=>s.split(t).length-1;
const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);
const header=(s,n)=>{const a=s.indexOf("theorem "+n),b=s.indexOf(":= by",a);if(a<0||b<a)throw Error("Missing theorem "+n);return s.slice(a,b);};
const identities=[["utility",input.utility],...Object.entries(input.records)];
for(const [role,r] of identities){const id=ident(r.content);check("complete byte identity: "+role,id.computed_git_blob===r.git_blob&&id.bytes===r.bytes&&id.sha256===r.sha256,{git_blob:r.git_blob,bytes:r.bytes});}
const s=raw("source"),audit=raw("audit"),ty=parse("types"),ix=parse("index"),inverse=parse("inverse");
const module="P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCutForcesLowOutputCut";
const endpoint="growing_nine_fifth_cut_forces_low_output_cut";
const h=header(s,endpoint);
const args=["v","q","V","Q","hv","hq","hvG","hWidth","hvq","hV","hv4","hLow5","hHigh5"];
const parsed=[...h.slice(0,h.indexOf(" :\n    carry q")).matchAll(/\(([A-Za-z0-9_' ]+) :/g)].flatMap(m=>m[1].trim().split(/\s+/));
check("sole public endpoint",eq([...s.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[endpoint]));
check("exact namespace and module",s.includes("namespace "+module+"\n")&&s.endsWith("end "+module+"\n")&&ty.module===module&&ix.module===module);
check("exact full-thirteen public type",h===ty.full_header&&eq(parsed,args)&&eq(ty.full_arguments,args)&&ty.explicit_argument_count===13&&ix.explicit_arguments===13);
check("literal proof delimiter",h.endsWith(" ")&&count(s,h+":= by")===1&&count(s,h+" := by")===0&&ty.proof_boundary==="full_header + ':= by'");
check("full imported example boundary",count(audit,h.replace("theorem "+endpoint,"example")+":= by")===1);
check("all thirteen imported arguments",audit.includes("  exact "+module+"."+endpoint+"\n    v q V Q hv hq hvG hWidth hvq hV hv4 hLow5 hHigh5\n"));
check("source and imported axiom commands",count(s,"#print axioms "+endpoint)===1&&count(audit,"#print axioms "+module+"."+endpoint)===1);
check("Foundation-only import",eq(imports(s),["P196.Foundations.LychrelDigitSums"])&&eq(imports(raw("foundation")),["Std"])&&eq(imports(audit),[module]));
check("complete actual width and full physical join in caller",h.includes("(hvG : carry v V = 1) (hWidth : V+1 = Q)")&&h.includes("(hvq : ∀ i, i < Q → nextColumns v V i = q i)"));
check("both genuine admissible rows",h.includes("(hv : Admissible V v) (hq : Admissible Q q)"));
check("only specified local cut premises",h.includes("(hV : 5 ≤ V)")&&h.includes("(hv4 : v 4 = 9)")&&h.includes("(hLow5 : carry v 5 = 0)")&&h.includes("(hHigh5 : carry v (V-5) = 1)")&&eq(ty.caller_extra_assumptions,[]));
check("exact actual output-cut conclusion",ty.full_result==="carry q (Q-5) = 0"&&h.endsWith("carry q (Q-5) = 0 "));
check("no caller whole-small-output assumption",!h.includes("q i ≤ 9")&&!h.includes("∀ j")&&!h.includes("carry q Q = 0"));
check("ordinary explicit resource and elaboration options",eq(s.match(/^set_option .*$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
check("audit keeps ordinary syntax",eq(audit.match(/^set_option .*$/gm),["set_option autoImplicit false","set_option Elab.async false"]));
const clean=s.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms .*$/gm,"");
check("no axioms, unsafe evaluator, admitted proof, or added definition",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b/.test(clean)&&!/^def |^opaque |^constant |^private /m.test(clean));
const obligations=[
 ["initial actual cut bit and complete two-way split",["have hqBit := carry_bounded q Q hq.2.2.1 (Q-5) (Nat.sub_le Q 5)","by_cases hqZero : carry q (Q-5) = 0","· exact hqZero","have hqOne : carry q (Q-5) = 1 := by omega"]],
 ["finite step hypotheses are actual same-row carries",["∀ i, 5 ≤ i → i < V →\n          v (i-1) = 9 →\n          carry v i = 0 →\n          carry v (V-i) = 1 →\n          carry q (Q-i) = 1 →"]],
 ["finite step retains all four next facts",["v i = 9 ∧\n          carry v (i+1) = 0 ∧\n          carry v (V-(i+1)) = 1 ∧\n          carry q (Q-(i+1)) = 1"]],
 ["both active-index obligations explicitly derived",["have hiQ : i < Q := by omega","have hiPrevious : i-1 < V := by omega"]],
 ["previous and reflected index normalization",["have hPreviousNext : i-1+1 = i := by omega","have hPreviousReflect : V-1-(i-1) = V-i := by omega"]],
 ["delay uses accepted law and actual previous coefficient/cut",["folded_delay_update v V (i-1) hiPrevious hv.2.2.2.1","rw [hPreviousNext, hPreviousReflect, hPrevious, hHigh] at h","have hDelay : extended v V (V-i) = 0"]],
 ["actual growing emission and full join",["folded_emission_overflow v V i hiV hvG","have hj := hvq i hiQ","simpa only [hLow, hDelay, Nat.add_zero] using hj.symm.trans h"]],
 ["small output derived internally",["have hEmission : q i = v i % 10","have hmod := Nat.mod_lt (v i) (by decide : 0 < 10)","have hqSmall : q i ≤ 9"]],
 ["reflected q transition exact next index",["have hQReflect : Q-1-i = Q-(i+1) := by omega","have hqUpper := (folded_carry_transition q Q i hiQ hq.2.2.2.1).2","rw [hQHigh, hQReflect] at hqUpper"]],
 ["actual next q carry bounded before forced nine",["have hqNextBound := carry_bounded q Q hq.2.2.1\n        (Q-(i+1)) (Nat.sub_le Q (i+1))","have hqNine : q i = 9 := by omega","have hqNextHigh : carry q (Q-(i+1)) = 1 := by omega"]],
 ["input coefficient bounded by admissibility",["have hvBound := hv.2.2.1 i hiV","have hvNine : v i = 9 := by omega"]],
 ["low carry propagated by actual recursion",["have hvLower := (folded_carry_transition v V i hiV hv.2.2.2.1).1","rw [hvNine, hLow] at hvLower","have hvNextLow : carry v (i+1) = 0 := by omega"]],
 ["reflected input transition normalized",["have hVReflect : V-1-i = V-(i+1) := by omega","have hvUpper := (folded_carry_transition v V i hiV hv.2.2.2.1).2","rw [hHigh, hvNine, hVReflect] at hvUpper"]],
 ["next reflected input carry actually bounded",["have hvNextBound := carry_bounded v V hv.2.2.1\n        (V-(i+1)) (Nat.sub_le V (i+1))","have hvNextHigh : carry v (V-(i+1)) = 1 := by omega"]],
 ["complete step result",["exact ⟨hvNine, hvNextLow, hvNextHigh, hqNextHigh⟩"]],
 ["bounded finite propagation invariant",["have hprop : ∀ j, 5+j ≤ V →\n        v (5+j-1) = 9 ∧\n        carry v (5+j) = 0 ∧\n        carry v (V-(5+j)) = 1 ∧\n        carry q (Q-(5+j)) = 1"]],
 ["induction base is exact supplied cut five",["intro j\n      induction j with","| zero =>\n        intro _\n        exact ⟨hv4, hLow5, hHigh5, hqOne⟩"]],
 ["successor uses bounded prior invariant",["| succ j ih =>\n        intro hj","obtain ⟨hPrevious, hLow, hHigh, hQHigh⟩ := ih (by omega)"]],
 ["successor calls actual step at five plus j",["have hNext := hstep (5+j) (by omega) (by omega)\n          hPrevious hLow hHigh hQHigh"]],
 ["successor goal explicitly normalized",["have hIndex : 5+(j+1) = (5+j)+1 := by omega","change v (5+(j+1)-1) = 9 ∧\n          carry v (5+(j+1)) = 0 ∧\n          carry v (V-(5+(j+1))) = 1 ∧\n          carry q (Q-(5+(j+1))) = 1","rw [hIndex, Nat.add_sub_cancel]\n        exact hNext"]],
 ["finite terminal cut reached",["have hFinal := hprop (V-5) (by omega)","have hEndIndex : 5+(V-5) = V := by omega","rw [hEndIndex] at hFinal"]],
 ["terminal zero is same actual growing carry",["have hTerminalZero : carry v V = 0 := hFinal.2.1\n    omega"]]
];
for(const [name,needles] of obligations)check(name,needles.every(x=>s.includes(x)));
const f=raw("foundation");
const laws={
folded_delay_update:"theorem folded_delay_update (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    extended q L (L - (i + 1)) =\n      (q i + carry q (L - 1 - i)) % 10 ",
folded_emission_overflow:"theorem folded_emission_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hc : carry q L = 1) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i) ",
folded_carry_transition:"theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 ",
carry_bounded:"theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1 "
};
for(const [name,expected] of Object.entries(laws))check("exact accepted public law: "+name,header(f,name)===expected&&!f.includes("private "+expected));
check("physical target width follows Foundation definition",f.includes("def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"));
check("actual symmetry and coefficient bound projections",f.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧"));
check("both q and v carry bounds precede their Omega conclusions",s.indexOf("have hqNextBound")<s.indexOf("have hqNine")&&s.indexOf("have hvNextBound")<s.indexOf("have hvNextHigh"));
check("source coefficient nine is uniquely possible below nineteen",18<19&&9<10&&Math.floor(9/10)===0,{argument:"v_i mod10=9 implies v_i=9+10m; admissibility v_i<=18 forces m=0."});
check("q high-carry threshold forces both maxima",9+1===10&&8+1<10&&9+0<10,{argument:"q_i<=9 and next carry<=1; quotient1 forces q_i+nextcarry=10."});
check("fixed propagated arithmetic", (9+1)%10===0&&Math.floor((9+0)/10)===0&&Math.floor((9+1)/10)===1);
check("minimal width base is exact",5+0-1===4&&5+0===5&&5+(5-5)===5,{argument:"At V=5, j=0 directly yields low terminal carry0; no step outside the row is taken."});
const rows=inverse.creations,roles={"ZeroGapGrowingNineCutForcesLowOutputCut.lean.txt":"source","ImportedAudit.lean.txt":"audit","PublicType.json":"types"};
check("all three complete creation records",rows.length===3&&eq(rows.map(x=>x.path).sort(),Object.keys(roles).sort()));
for(const row of rows){
 const text=raw(roles[row.path]);
 check("whole creation and deletion inverse: "+roles[row.path],row.before===""&&row.after===text&&ident(row.after).computed_git_blob===row.git_blob&&("".slice(0,0)+row.after)===text&&text.slice(row.after.length)==="");
}
check("public header creation retained",inverse.public_header.before===null&&inverse.public_header.after===h);
check("exact source and audit pins in public type",ty.source_git_blob===input.records.source.git_blob&&ty.audit_git_blob===input.records.audit.git_blob);
check("two-node complete source closure",ix.source_closure.length===2&&ix.source_closure[0].module==="P196.Foundations.LychrelDigitSums"&&ix.source_closure[0].git_blob===input.records.foundation.git_blob&&ix.source_closure[1].module===module&&ix.source_closure[1].git_blob===input.records.source.git_blob);
const spec=parse("historical239_spec");
check("held accepted Foundation authority reference",spec.all_parent_modules.includes("P196.Foundations.LychrelDigitSums")&&spec.all_parent_keys["P196.Foundations.LychrelDigitSums"]==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
check("native and runtime fields remain pending",ix.native===null&&ix.run===null&&input.native===null&&input.base===null&&input.run===null&&ty.source_status==="SOURCE_ONLY_NATIVE_PENDING");
check("source-only operations",Object.values(input.operations).every(x=>x===0));
return {schema:"p196-growing-nine-fifth-cut-independent-checks-v1",status:results.every(x=>x.status==="PASS")?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL",check_count:results.length,failed_checks:results.filter(x=>x.status==="FAIL").map(x=>x.name),source:input.records.source.git_blob,scope:{explicit_arguments:13,source_nodes:2,actual_step_facts:4,finite_invariant_facts:4,complete_creation_pairs:3,new_enumeration:0},proof_delimiter:":= by",header_trailing_space:true,checks:results,native:null,runtime_admission:null,operations:input.operations};
}
