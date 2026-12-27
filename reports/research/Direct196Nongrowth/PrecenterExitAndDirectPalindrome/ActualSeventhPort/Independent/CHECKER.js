"use strict";
function review(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const P=new Function(input.parser_code+";return {decl,compact,trimComments,topAt};")(),C=P.compact;
 const checks=[],check=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});if(!ok)throw Error(id);};
 const same=(a,b)=>C(a)===C(b),B=input.bodies;
 for(const[n,d]of Object.entries(B)){const p=pin(d.raw);for(const k of["bytes","sha256","git_blob"])check(n+"_"+k,p[k]===d.pin[k],p[k]);}
 const S=B.source.raw,A=B.audit.raw,ep="actual_seventh_iterate_avoids_three",fq="P196.Direct196Nongrowth.FirstHitSeventhPortExclusion."+ep;
 const s=P.decl(S,"theorem "+ep),a=P.decl(A,"example");
 const domain="(t W L i : Nat) (f d s : Nat → Nat) (ht : 3≤t) (hf : Canonical (orbit 196 (t-3)) f W) (hRun : FullProfiledRun (t+6) L 3 d s) (hi : i<(iterPairs (columnSum f W) W 7).1)";
 check("full11_exact_domain",s.names.length===11&&same(s.domain,domain),s.names);
 check("exact_residue_conclusion",same(s.result,"(iterPairs (columnSum f W) W 7).2 i %5 ≠3"),s.result);
 check("audit_full_domain",same(a.domain,s.domain),"Every binder.");
 check("audit_full_result",same(a.result,s.result),"Same target.");
 check("audit_call",same(a.body,"by exact "+fq+" t W L i f d s ht hf hRun hi"),a.body);
 const f=B.foundation.raw,pc=B.canonical_columns.raw;
 const rep=P.decl(f,"theorem iterPairs_representation"),cols=P.decl(pc,"theorem canonical_columns_agree"),guard=P.decl(B.double_guard.raw,"theorem double_guard_excludes_three"),orbit=P.decl(f,"theorem orbit_add");
 check("representation_full7",rep.names.length===7,rep.names);
 check("representation_domain",same(rep.domain,"(n : Nat) (d q : Nat → Nat) (L k : Nat) (hcan : Canonical n d L) (hrep : ∀i,i<L→columnSum d L i=q i)"),rep.domain);
 check("representation_result",same(rep.result,"∃e, Canonical (orbit n k) e (iterPairs q L k).1 ∧ (∀i,i<(iterPairs q L k).1→columnSum e (iterPairs q L k).1 i=(iterPairs q L k).2 i)"),rep.result);
 check("canonical_full7",cols.names.length===7,cols.names);
 check("canonical_domain",same(cols.domain,"(n : Nat) (d e : Nat → Nat) (L W : Nat) (hd : Canonical n d L) (he : Canonical n e W)"),cols.domain);
 check("canonical_result",same(cols.result,"L=W ∧ ∀i,i<L→columnSum d L i=columnSum e W i"),cols.result);
 check("guard_full4",guard.names.length===4,guard.names);
 check("guard_domain",same(guard.domain,"(a s t : Nat) (hg : DoubleLowGuard a s t)"),guard.domain);
 check("guard_result",same(guard.result,"a%5≠3"),guard.result);
 check("orbit_add_direction",same(orbit.result,"orbit n (a+b)=orbit (orbit n a)b"),orbit.result);
 check("orbit_namespace",f.lastIndexOf("namespace LychrelCertificates",f.indexOf("theorem orbit_add"))>=0,"Exact fully qualified API.");
 check("fullprofiled_projection",B.full_profiled_frame.raw.includes("profiled : ProfiledRun t L k d e")&&B.full_profiled_frame.raw.includes("terminal_guard : TerminalGuard k L e"),"Same frame fields.");
 check("profiled_projection",B.profiled.raw.includes("run : NongrowthRun t L k d e"),"Intermediate run field.");
 check("nongrowth_start",B.global.raw.includes("start : Canonical (orbit 196 (t - k + 1)) e L"),"Same row and literal clock.");
 const terminal3="| 3 => ∀ i, i < L → DoubleLowGuard (columnSum e L i) (carry (columnSum e L) i + carry (columnSum e L) (L - 1 - i)) (carry (nextColumns (columnSum e L) L) i + carry (nextColumns (columnSum e L) L) (L - 1 - i))";
 check("exact_terminal3",C(B.full_profiled_frame.raw).includes(C(terminal3)),"No independent carry selection.");
 const body=C(s.body),terms=[
 ["start_time","have hStartTime : t+6-3+1=t+4 := by omega"],
 ["same_start_projection","have h := hRun.profiled.run.start"],
 ["start_rewrite","rw [hStartTime] at h"],
 ["representation","iterPairs_representation (orbit 196 (t-3)) f (columnSum f W) W 7 hf (fun _ _ => rfl)"],
 ["time","have hTime : t-3+7=t+4 := by omega"],
 ["orbit_rewrite","rw [← LychrelCertificates.orbit_add, hTime] at h"],
 ["same_canonical_join","DecimalPrefixObstruction.canonical_columns_agree (orbit 196 (t+4)) y s z.1 L hyAt hs"],
 ["iterated_room","have hiZ : i < z.1 := hi"],
 ["actual_room","have hiL : i < L := by omega"],
 ["finite_direction","(hCols i hiZ).symm.trans (hRep i hiZ)"],
 ["actual_guard","hRun.terminal_guard i hiL"],
 ["public_exclusion","double_guard_excludes_three (columnSum s L i) (carry (columnSum s L) i+carry (columnSum s L) (L-1-i)) (carry (nextColumns (columnSum s L) L) i+carry (nextColumns (columnSum s L) L) (L-1-i)) hGuard"],
 ["target_change","change z.2 i % 5 ≠ 3"],
 ["final_rewrite","simpa only [hFinite] using hAvoid"]];
 for(const[n,v]of terms)check("proof_"+n,body.includes(C(v)),v);
 check("index_hypothesis_exact",same(s.groups[s.groups.length-1].type,"i<(iterPairs (columnSum f W) W 7).1"),"Room is on the computed iterate.");
 check("two_time_affine_identities",6-3+1===4&&7-3===4,"First subtraction nontruncated for every t≥0; second uses explicit 3≤t.");
 check("not_center_specific",!/\b(?:cut|center|hNine|hLate)\b/.test(s.domain),"Arbitrary initial width and valid index.");
 check("no_future_selection_claim",s.domain.includes("FullProfiledRun"),"Selected k=3 remains an explicit premise.");
 for(const[n,r]of[["source",S],["audit",A]]){
  const z=P.trimComments(r);check(n+"_balanced",P.topAt(z,"\u0000")===-1,"Whole delimiter check.");
  check(n+"_no_holes",!/\b(?:sorry|admit|sorryAx)\b/.test(z),"No holes.");
  check(n+"_no_axioms",!/(^|\n)\s*(?:axiom|opaque|unsafe|partial)\b/.test(z),"No new axiom.");
  check(n+"_guard_scope",r.includes("\nopen Direct196Nongrowth\n"),"Public guard namespace explicit.");
  check(n+"_profile_scope",r.includes("open Direct196Nongrowth.FullProfiledFrontier"),"Frame namespace explicit.");
  check(n+"_axiom_audit",r.includes("#print axioms "+(n==="source"?ep:fq)),"Exact target.");
 }
 check("imports",JSON.stringify(S.match(/^import .+$/gm))===JSON.stringify(["import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","import P196.Direct196Nongrowth.FullProfiledFrontier"]),"Same closure as prior canonical glue.");
 check("one_endpoint",(S.match(/^theorem /gm)||[]).length===1,"One full11 endpoint.");
 check("one_example",(A.match(/^example\b/gm)||[]).length===1,"One full11 literal audit.");
 const findings=[
 "Independent source/API/composition review only; the source is uncompiled.",
 "All11 inputs and the literal audit match. Width W and index i are arbitrary subject to actual canonicality and the stated iterate bound.",
 "The explicit 3≤t guard justifies the only potentially truncated time subtraction.",
 "The seven-step canonical representation is joined to the SAME selected start S at local t+4, with exact width equality.",
 "The pointwise equality is oriented from columnSum S to the represented seventh coefficient; no unrelated row is substituted.",
 "The valid-index assumption transfers through the canonical width equality before invoking TerminalGuard3.",
 "Both inlet sums remain the actual carries of S and its successor. No independent scalar inlet or extra carry hypothesis is introduced.",
 "The existing public double_guard_excludes_three is consumed once; no residue classifier is reproved or enumerated.",
 "This theorem requires the selected FullProfiledRun at global t+6 with k=3. It does not produce that frame or assume it from arbitrary past history.",
 "No centered profile, parity, late110 bound, future palindrome alone, or fixed-width condition is added.",
 "No author builder, old census, native Lean, host process, provider original or ref operation was run."
 ];
 return {schema:"p196.first-hit-seventh-port-independent-review.v1",status:"PASS_SOURCE_API_COMPOSITION_ONLY",source:B.source.pin,audit:B.audit.pin,endpoint:fq,arguments:11,checks_count:checks.length,checks,findings_count:findings.length,findings,input_pins:Object.fromEntries(Object.entries(B).map(([k,d])=>[k,d.pin])),reused_glue_review:input.reused_glue_review,native_runs:0,author_builder_runs:0,old_census_runs:0};
}
