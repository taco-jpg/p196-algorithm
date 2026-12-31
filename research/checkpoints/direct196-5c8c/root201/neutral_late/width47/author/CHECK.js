function checkLateWidth47(source,full,imported,forward,foundation,plan,accepted){
 const checks=[],check=(n,p)=>checks.push({name:n,pass:!!p});
 check("one public no private theorem",(source.match(/^theorem /gm)||[]).length===1&&!source.includes("private theorem"));
 check("no excluded proof escapes",!(/\b(sorry|admit|axiom|native_decide)\b/).test(source));
 check("no fresh finite calculation",!source.includes("decide"));
 check("original five-argument public contract",source.includes("(t L : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d L) (late : 100≤t) : 47≤L"));
 check("complete full type and caller",full.includes("(t L : Nat) (d : Nat → Nat)\n    (can : Canonical (orbit 196 t) d L) (late : 100≤t) : 47≤L")&&full.includes(".actual_late_width t L d can late"));
 check("correct iteration namespace open",source.includes("open CarryHistory OverflowCarryNormalization"));
 check("accepted seed canonical theorem reused",forward.includes("theorem canonical100 : Canonical N100 d100 47")&&source.includes("N100 d100 q100 47 s canonical100"));
 check("accepted orbit identification reused",forward.includes("theorem orbit196_100 : orbit 196 100 = N100")&&source.includes("[LychrelCertificates.orbit_add,orbit196_100] using can"));
 check("accepted representation API used",foundation.includes("theorem iterPairs_representation (n : Nat) (d q : Nat → Nat) (L k : Nat)")&&source.includes("iterPairs_representation N100 d100 q100 47 s canonical100"));
 check("same arbitrary canonical width identified",source.includes("have width : L=(iterPairs q100 47 s).1 :=")&&source.includes("(canonical_unique can' canE).1"));
 check("original monotonic theorem reused",forward.includes("theorem iterPairs_width_ge (q : Nat → Nat) (L : Nat)")&&source.includes("have seedWidth := iterPairs_width_ge q100 47 s"));
 check("exact source/full/import query counts",[source,full,imported].map(s=>(s.match(/#print axioms/g)||[]).length).join(",")==="0,1,1");
 check("all16 provider rows literal",Object.keys(plan.providers).length===16&&Object.entries(plan.providers).every(([n,r])=>JSON.stringify(r)===JSON.stringify(accepted[n])));
 check("no pending supplier",plan.pending_provider_count===0&&plan.node_count===17&&plan.project_import_edges===23);
 return{schema:"p196-actual-clock100-width47-author-v1",status:"SOURCE_API_CHECKS_NOT_NATIVE",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,original_orbit_recomputation:0,native_invocations:0,accepted_provider_replays:0};
}