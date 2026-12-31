export function runReview(x) {
 const c=[];const check=(name,v)=>c.push({name,pass:Boolean(v)});const norm=s=>s.replace(/\s+/g,"");
 const s=x.source,a=x.audit,p=x.plan;
 check("only existing ForwardPrefix is imported",JSON.stringify([...s.matchAll(/^import (.+)$/gm)].map(z=>z[1]))===JSON.stringify(["P196.Direct196Overflow.ForwardPrefix"]));
 check("no hole or new axiom",!/\b(sorry|admit|axiom|unsafe)\b/.test(s+"\n"+a));
 check("full actual-family header",norm(s).includes(norm("theorem actual_late_twelve_thirteen_three_family_impossible (t L j : Nat) (d : Nat → Nat) (hj : j < 2) (hcan : Canonical (orbit 196 t) d L) (ht : 100 ≤ t) (hhead : wordPrefix (columnSum d L) 3 = [12,13,3+9*j]) : False := by")));
 check("full family audit",norm(a).includes(norm("∀ (t L j : Nat) (d : Nat → Nat), j < 2 → Canonical (orbit 196 t) d L → 100 ≤ t → wordPrefix (columnSum d L) 3 = [12,13,3+9*j] → False)")));
 check("same canonical row and same explicit clock passed to supplier",s.includes("ForwardPrefix.late_prefix_mem t L d hcan ht).2"));
 check("supplier full membership includes every actual canonical representation",norm(x.forward_prefix).includes(norm("theorem late_prefix_mem (t L : Nat) (d : Nat → Nat) (hcan : Canonical (orbit 196 t) d L) (ht : 100 ≤ t) : 3 ≤ L ∧ Mem Agent124.FwdW3.fset (wordPrefix (columnSum d L) 3)")));
 check("membership is exact lookup-isSome proposition",norm(x.forward).includes(norm("def Mem (t : CodeTree) (w : List Nat) : Prop := (lookupC t (wordCode w)).isSome = true")));
 check("only two possible family bits",s.includes("show j = 0 ∨ j = 1 by omega"));
 check("both supplied row equalities retained",s.includes("change wordPrefix (columnSum d L) 3 = [12,13,3] at hhead")&&s.includes("change wordPrefix (columnSum d L) 3 = [12,13,12] at hhead"));
 check("both absent key facts used on actual membership",s.includes("rw [hhead, twelve_thirteen_absent.1] at hm")&&s.includes("rw [hhead, twelve_thirteen_absent.2] at hm"));
 check("both contradictions are false-equals-true",s.split("exact Bool.false_ne_true hm").length-1===2);
 check("negative membership proof is kernel reduction",norm(s).includes(norm("private theorem twelve_thirteen_absent : Agent124.CodeCert.lookupC Agent124.FwdW3.fset (wordCode [12,13,3]) = none ∧ Agent124.CodeCert.lookupC Agent124.FwdW3.fset (wordCode [12,13,12]) = none := by constructor <;> decide +kernel")));
 const family=x.membership.requests.filter(r=>JSON.stringify(r.word)==="[12,13,3]"||JSON.stringify(r.word)==="[12,13,12]");
 check("exact source lookup diagnostics have two absent keys",family.length===2&&family.every(r=>r.rank===null)&&family.map(r=>r.key).sort((a,b)=>a-b).join(",")==="11441,11450");
 check("positive membership full public type",norm(s).includes(norm("theorem retained_palindrome_entry_membership : Agent124.Forward.Mem Agent124.FwdW3.fset [11,0,11] ∧ Agent124.Forward.Mem Agent124.FwdW3.fset [11,11,0] := by constructor <;> decide +kernel")));
 check("positive membership full audit type",norm(a).includes(norm("(Direct196Overflow.BFwdW3LateTwelveThirteenReuse.retained_palindrome_entry_membership : Agent124.Forward.Mem Agent124.FwdW3.fset [11,0,11] ∧ Agent124.Forward.Mem Agent124.FwdW3.fset [11,11,0])")));
 check("both original entry keys present in preserved lookup diagnostics",x.membership.entry_membership.length===2&&x.membership.entry_membership.every(r=>r.rank===0));
 check("entry statement has no orbit occurrence claim",!s.slice(s.indexOf("theorem retained_palindrome_entry_membership"),s.indexOf("#print axioms")).includes("orbit"));
 check("audit covers both endpoints",a.split("#print axioms ").length-1===2);
 check("source reports both endpoint axioms",s.split("#print axioms ").length-1===2);
 check("26 original providers and no pending",p.accepted_provider_count===26&&p.pending_provider_count===0&&Object.keys(p.providers).length===26&&p.node_count===27);
 check("full2 no hidden predicate",p.target.full_theorem_assertions===2&&p.target.definition_signatures===0&&p.target.definition_body_assertions===0);
 check("source and audit plan pins agree",p.target.source.git_blob===x.pins.source&&p.target.audit.git_blob===x.pins.audit);
 const pos=new Map(p.topological_order.map((m,i)=>[m,i]));
 check("exact acyclic27-node project closure",pos.size===27&&Object.keys(p.graph).length===27&&Object.entries(p.graph).every(([m,ds])=>pos.has(m)&&ds.every(d=>!d.startsWith("P196.")||pos.has(d)&&pos.get(d)<pos.get(m))));
 check("no pending335 or338 proof dependency",!Object.keys(p.graph).some(m=>/BThreeThree|BTwelveThirteen|BSixTwoOne|BTwelveFourTwo/.test(m)));
 check("accepted fset definition is the only finite set",!/\ndef /.test(s));
 return {schema:"p196.late1213.distinct-peer.v1",status:c.every(z=>z.pass)?"SOURCE_API_PASS_NATIVE_PENDING":"SOURCE_REVIEW_FAILED",reviewer:"root",source_author:"retained169_scope_check",checks:c,passed:c.filter(z=>z.pass).length,failed:c.filter(z=>!z.pass).length,assessments:[
 "The time100 lower bound is explicit. No early-time statement follows from the late supplier.",
 "The one actual canonical row d,L is retained through both bit cases. The contradiction uses the exact inherited membership for that row.",
 "The two lookup reductions are new reuse interfaces for existing exclusions, with zero new late-exclusion credit.",
 "The retained entry theorem is abstract set membership only. It does not establish reachability or an actual palindrome.",
 "The full imported checks preserve every quantified parameter and premise of both public statements.",
 "No old closure or initial-membership proof was replayed during this review. Source compilation remains pending.",
 "The original late-prefix theorem was read in full; its width and column representation transfer are consumed unchanged."
 ],input_pins:x.pins,native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0};
}
