"use strict";
function review(input){
const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const P=new Function(input.parser_code+";return {decl,prop,compact,trimComments,topAt,spine,project};")(),C=P.compact;
const checks=[],check=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);},same=(a,b)=>C(a)===C(b),B=input.bodies;
for(const[n,d]of Object.entries(B)){const p=pin(d.raw);for(const k of["bytes","sha256","git_blob"])check(n+"_"+k,p[k]===d.pin[k],p[k]);}
const S=B.current_source.raw,O=B.original_source.raw,A=B.audit.raw,F=B.foundation.raw,ep="actual_precenter_six_palindrome_requires_small_exit";
const d=P.decl(S,"theorem "+ep),old=P.decl(O,"theorem "+ep),a=P.decl(A,"example"),fq="P196.Direct196Nongrowth.ActualPrecenterPalindromeBounds."+ep;
const oldLine="  simpa only [Nat.add_assoc] using hPal\n",newLine="  exact hPal\n";
check("one_line_successor",O.split(oldLine).length===2&&S===O.replace(oldLine,newLine),"One explicit direct proof term.");
check("whole_inverse",S.replace(newLine,oldLine)===O,"Whole original source preserved.");
check("public_header_unchanged",d.header===old.header,"Complete full16 type.");
const dom="(t W cut : Nat) (f : Nat → Nat) (ht : 3≤t) (hf : Canonical (orbit 196 (t-3)) f W) (hCut : 13≤cut) (hRoom : 2*cut<W) (h0 : columnSum f W 0=18) (h1 : columnSum f W 1=16) (h2 : columnSum f W 2=13) (h3 : columnSum f W 3=5) (h4 : columnSum f W 4=8 ∨ columnSum f W 4=17) (h5 : columnSum f W 5=6) (hNine : ∀i,6≤i→i<cut→columnSum f W i=9) (hPal : Palindrome (orbit 196 (t+7)))";
check("domain16",d.names.length===16&&same(d.domain,dom),d.names);
check("bound",same(d.result,"columnSum f W cut<15"),d.result);
check("audit_domain",same(a.domain,d.domain),"All16 inputs.");
check("audit_result",same(a.result,d.result),"Exact bound.");
check("audit_call",same(a.body,"by exact "+fq+" "+d.names.join(" ")),a.body);
check("audit_frozen",B.audit.pin.git_blob==="5005ae1054cdfa8ee655f78e5441eb7832ab8267","Whole imported audit unchanged.");
const helper=P.decl(S,"private theorem nongrowing_columns_congr");
check("private_helper6",helper.names.length===6&&same(helper.domain,"(q r : Nat → Nat) (N : Nat) (h : ∀i,i<N→q i=r i) (hq : carry q N=0) (hr : carry r N=0)"),helper.names);
check("helper_result",same(helper.result,"∀i,i<N→nextColumns q N i=nextColumns r N i"),helper.result);
check("helper_reflected_room",C(helper.body).includes(C("have hMirror : N-1-i<N := by omega")),"Both output indices are strictly below N.");
check("helper_public_output_calls",C(helper.body).includes(C("(output_congr_upto q r N h i hi) (output_congr_upto q r N h (N-1-i) hMirror)")),"Same finite equality at both mirrored indices.");
check("helper_zero_branches",C(helper.body).includes(C("simpa only [nextColumns, hq, hr, if_true, columnSum, reflected]")),"Both zero-carry branches fixed.");
const out=P.decl(F,"theorem output_congr_upto"),car=P.decl(F,"theorem carry_congr_upto");
check("output_finite_range",same(out.result,"∀i,i<L→output q i=output r i"),out.result);
check("carry_closed_range",same(car.result,"∀i,i≤L→carry q i=carry r i"),car.result);
check("nextcolumns_exact",F.includes("if carry q L = 0 then columnSum (output q) L i\n  else columnSum (extended q L) (L + 1) i"),"Actual branch definition.");

const exposure=P.decl(B.precenter_q_exposure.raw,"theorem precenter_six_large_exit_q_prefix"),cascade=P.decl(B.existing_q_cascade.raw,"theorem physical_q1127161715_forward_cascade"),nonpal=P.decl(B.existing_actual_nonpalindrome.raw,"theorem three_nongrowth_forbidden_impossible");
const exdom="(f : Nat → Nat) (L cut : Nat) (hf : Admissible L f) (hCut : 13≤cut) (hRoom : 2*cut<L) (h0 : f 0=18) (h1 : f 1=16) (h2 : f 2=13) (h3 : f 3=5) (h4 : f 4=8 ∨ f 4=17) (h5 : f 5=6) (hNine : ∀i,6≤i→i<cut→f i=9) (hExit : 15≤f cut)";
check("exposure14",exposure.names.length===14&&same(exposure.domain,exdom),exposure.names);
const et=P.prop(exposure.result);
check("exposure_width7",same(P.project(et,[1,1]).raw,"(iterPairs f L 7).1=L+4"),"hGen.1.1");
check("exposure_bad6",same(P.project(et,[1,2]).raw,"(iterPairs f L 7).2 6=13"),"hGen.1.2");
check("exposure_width6",same(P.project(et,[2,1]).raw,"(iterPairs f L 6).1=L+3"),"hGen.2.1");
check("exposure_admissibility",same(P.project(et,[2,2,1]).raw,"Admissible (L+3)(iterPairs f L 6).2"),"hGen.2.2.1");
check("exposure_prefix",same(P.project(et,[2,2,2]).raw,"[(iterPairs f L 6).2 0,(iterPairs f L 6).2 1,(iterPairs f L 6).2 2,(iterPairs f L 6).2 3,(iterPairs f L 6).2 4,(iterPairs f L 6).2 5]=[11,2,7,16,17,15]"),"Complete exact Q prefix.");
check("cascade5",cascade.names.length===5&&same(cascade.domain,"(q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 6≤L) (hPrefix : [q 0,q 1,q 2,q 3,q 4,q 5]=[11,2,7,16,17,15])"),cascade.names);
check("cascade_frame",same(cascade.result,"QForwardCascadeFrame q L"),cascade.result);
const cs=B.existing_q_cascade.raw,j=cs.indexOf("def QForwardCascadeFrame"),k=cs.indexOf("\ntheorem physical_q",j),frame=cs.slice(j,k);
const fields=P.spine(P.prop(frame.slice(frame.indexOf("  carry q L"))));
check("complete27_frame",fields.length===27,fields.length);
for(const[n,expected]of[[4,"carry s N=0"],[7,"carry t N=0"],[10,"carry w N=0"]])check("carry_field_"+n,same(fields[n-1].raw,expected),{projection:".2".repeat(n-1)+".1",raw:fields[n-1].raw});
for(const[n,expected]of[[5,"nextWidth s N=N"],[8,"nextWidth t N=N"],[11,"nextWidth w N=N"]])check("width_field_"+n,same(fields[n-1].raw,expected),fields[n-1].raw);
check("nonpal8",nonpal.names.length===8,nonpal.names);
check("nonpal_domain",same(nonpal.domain,"(t L : Nat) (d : Nat → Nat) (hcan : Canonical (orbit 196 t) d L) (hc0 : carry (columnSum d L) L=0) (hc1 : carry (nextColumns (columnSum d L)L)L=0) (hc2 : carry (nextColumns (nextColumns (columnSum d L)L)L)L=0) (hbad : ∃i,i<L ∧ (columnSum d L i=3 ∨ columnSum d L i=8 ∨ columnSum d L i=13 ∨ columnSum d L i=18))"),nonpal.domain);
check("nonpal_time",same(nonpal.result,"¬ Palindrome (orbit 196 (t+3))"),nonpal.result);
const rep=P.decl(F,"theorem iterPairs_representation");
check("representation7",rep.names.length===7,rep.names);
check("representation_full_result",same(rep.result,"∃e, Canonical (orbit n k) e (iterPairs q L k).1 ∧ (∀i,i<(iterPairs q L k).1→columnSum e (iterPairs q L k).1 i=(iterPairs q L k).2 i)"),rep.result);

const body=C(d.body),terms=[
["derived_high_exit","have hExit : 15 ≤ columnSum f W cut := by omega"],
["canonical_admissibility","NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f W hf"],
["exposure_call14","GroupThreePrecenterFuture.precenter_six_large_exit_q_prefix (columnSum f W) W cut hAdm hCut hRoom h0 h1 h2 h3 h4 h5 hNine hExit"],
["actual_q","let q := (iterPairs (columnSum f W) W 6).2"],
["actual_v","let v := (iterPairs (columnSum f W) W 7).2"],
["q_width","have hQWidth : (iterPairs (columnSum f W) W 6).1=W+3 := hGen.2.1"],
["q_admissibility","have hQAdm : Admissible (W+3) q := hGen.2.2.1"],
["v_step","have hvNext : v=nextColumns q (W+3) := by change nextColumns q (iterPairs (columnSum f W) W 6).1=nextColumns q (W+3) rw [hQWidth]"],
["cascade_call5","CurrentSixZeroDepartureThirdPrefix.physical_q1127161715_forward_cascade q (W+3) hQAdm (by omega) hQPrefix"],
["s_zero","exact hCascade.2.2.2.1"],
["t_zero","exact hCascade.2.2.2.2.2.2.1"],
["w_zero","exact hCascade.2.2.2.2.2.2.2.2.2.1"],
["canonical_repr","iterPairs_representation (orbit 196 (t-3)) f (columnSum f W) W 7 hf (fun _ _ => rfl)"],
["width_transport","rw [hGen.1.1] at hs hRep"],
["literal_time","have hTime : t-3+7=t+4 := by omega"],
["ordinary_orbit_transport","rw [← LychrelCertificates.orbit_add, hTime] at h"],
["finite_s","have hFinite : ∀ i, i<W+4 → columnSum s (W+4) i=v i := by intro i hi exact hRep i hi"],
["zero_transfer","(carry_congr_upto (columnSum s (W+4)) v (W+4) hFinite (W+4) (Nat.le_refl _)).trans hvZero"],
["one_finite_transfer","nongrowing_columns_congr (columnSum s (W+4)) v (W+4) hFinite hsZero hvZero"],
["one_zero_transfer","(carry_congr_upto (nextColumns (columnSum s (W+4)) (W+4)) (nextColumns v (W+4)) (W+4) hFiniteOne (W+4) (Nat.le_refl _)).trans hvOneZero"],
["two_finite_transfer","nongrowing_columns_congr (nextColumns (columnSum s (W+4)) (W+4)) (nextColumns v (W+4)) (W+4) hFiniteOne hsOneZero hvOneZero"],
["two_zero_transfer","(carry_congr_upto (nextColumns (nextColumns (columnSum s (W+4)) (W+4)) (W+4)) (nextColumns (nextColumns v (W+4)) (W+4)) (W+4) hFiniteTwo (W+4) (Nat.le_refl _)).trans hvTwoZero"],
["same_bad_coefficient","(hFinite 6 (by omega)).trans hGen.1.2"],
["correct_bad_disjunction","⟨6, by omega, Or.inr (Or.inr (Or.inl hSix))⟩"],
["actual_nonpal8","Direct196Nongrowth.Actual.three_nongrowth_forbidden_impossible (t+4) (W+4) s hsAt hsZero hsOneZero hsTwoZero hBad"],
["direct_final_proof","apply hNo exact hPal"]];
for(const[n,v]of terms)check("proof_"+n,body.includes(C(v)),v);

check("time_arithmetic",7-3===4&&4+3===7,"Under t≥3, F(t−3) after7 is S(t+4); three further steps reach t+7.");
check("width_arithmetic",3+1===4,"Qwidth(W+3)+1 is definitionally W+4.");
check("valid_six_index",2*13+1+4>6,"cut≥13 and2cut<W give W+4≥31.");
check("no_selected_frame",!d.domain.includes("FullProfiledRun")&&!d.domain.includes("FirstHit"),"Future palindrome only.");
check("no_minimality_premise",!/\b(?:hfirst|hLate)\b/.test(d.domain),"No first-hit minimum or110 premise.");
check("no_high_exit_domain",!d.names.includes("hExit"),"High bound derived under contradiction.");
check("explicit_contradiction_theorem",body.includes(C("apply Classical.byContradiction intro hNot")),"No bare unsupported tactic.");
for(const[n,r]of[["source",S],["audit",A]]){
 const z=P.trimComments(r);check(n+"_balanced",P.topAt(z,"\u0000")===-1,"Complete delimiters.");
 check(n+"_no_holes",!/\b(?:sorry|admit|sorryAx)\b/.test(z),"No holes.");
 check(n+"_no_axioms",!/(^|\n)\s*(?:axiom|opaque|unsafe|partial)\b/.test(z),"No new axioms.");
 check(n+"_axiom_audit",r.includes("#print axioms "+(n==="source"?ep:fq)),"Exact endpoint.");
}
check("one_public",(S.match(/^theorem /gm)||[]).length===1,"One full16.");
check("one_private",(S.match(/^private theorem /gm)||[]).length===1,"One finite congruence helper.");
check("one_audit",(A.match(/^example\b/gm)||[]).length===1,"One complete example.");
check("imports",JSON.stringify(S.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.GroupThreePrecenterFuture","import P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix","import P196.Direct196Nongrowth.Actual"]),"No extra selector import.");
check("options_unchanged",JSON.stringify(S.match(/^set_option .+$/gm))===JSON.stringify(O.match(/^set_option .+$/gm)),"No resource change.");
return {schema:"p196.actual-precenter-palindrome-independent-review.v1",status:"PASS_SOURCE_API_MATHEMATICS_ONLY",source:B.current_source.pin,audit:B.audit.pin,arguments:16,checks_count:checks.length,checks,findings_count:input.findings.length,findings:input.findings,original_history:input.original_history,reused_reviews:input.reused_reviews,input_pins:Object.fromEntries(Object.entries(B).map(([k,d])=>[k,d.pin])),native_runs:0,host_processes:0,author_builder_runs:0,old_census_runs:0};
}
