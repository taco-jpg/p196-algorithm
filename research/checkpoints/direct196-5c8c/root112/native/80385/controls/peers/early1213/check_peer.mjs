export function reviewEarly(x){
 const checks=[],check=(name,v)=>checks.push({name,pass:!!v}),n=s=>s.replace(/\s+/g,""),s=x.source,a=x.audit,p=x.plan;
 check("full all-time family statement",n(s).includes(n("theorem actual_twelve_thirteen_three_family_impossible (t L j : Nat) (d : Nat → Nat) (hj : j < 2) (hcan : Canonical (orbit 196 t) d L) (hhead : wordPrefix (columnSum d L) 3 = [12,13,3+9*j]) : False := by")));
 check("full imported assertion",n(a).includes(n("∀ (t L j : Nat) (d : Nat → Nat), j < 2 → Canonical (orbit 196 t) d L → wordPrefix (columnSum d L) 3 = [12,13,3+9*j] → False)")));
 check("no hole or unverified computation axiom",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s));
 check("closed bounded early claim",n(s).includes(n("∀ t : Fin 100, earlyGood (orbit 196 t.val) = true := by decide +kernel")));
 check("structural width recursion",n(s).includes(n("private def widthWithin : Nat → Nat → Nat | 0, _ => 0 | fuel+1, n => if n = 0 then 0 else widthWithin fuel (n/10) + 1")));
 check("width validated by exact value and lead",n(s).includes(n("decide (3 ≤ W ∧ 0 < e (W-1) ∧ value e W = n ∧ wordPrefix (columnSum e W) 3 ≠ [12,13,3] ∧ wordPrefix (columnSum e W) 3 ≠ [12,13,12])")));
 check("checked numeral becomes the same canonical value",s.includes("Canonical (orbit 196 t) e W")&&s.includes("checked.2.1, checked.2.2.1"));
 check("every digit is bounded by modulo10",n(s).includes(n("private def numericDigit (n i : Nat) : Nat := (n / 10^i) % 10"))&&s.includes("dsimp [e,numericDigit]"));
 check("existing canonical uniqueness reused",s.includes("canonical_unique hcan hnumeric")&&n(x.canonical_unique_source).includes(n("(hd : Canonical n d L) (he : Canonical n e W) : L = W ∧ ∀ i, i < L → d i = e i")));
 check("reflected digit remains inside canonical domain",s.includes("have reflected : L-1-i < L := by omega")&&s.includes("digits (L-1-i) reflected"));
 check("whole prefix equality transferred",s.includes("have samePrefix : wordPrefix (columnSum d L) 3 =")&&s.includes("wordPrefix_eq_range_map")&&s.includes("List.mem_range.mp hi")&&s.includes("exact columns i (by omega)"));
 check("both finite exclusions transferred to supplied row",s.includes("checked.2.2.2.1 (samePrefix.symm.trans h)")&&s.includes("checked.2.2.2.2 (samePrefix.symm.trans h)"));
 check("early and late cover every natural clock",s.includes("by_cases ht : 100 ≤ t")&&s.includes("actual_early_twelve_thirteen_absent t L d hcan (by omega)"));
 check("late call passes the same t/L/j/d/Canonical",s.includes("t L j d hj hcan ht hhead"));
 check("both bit cases retained",s.includes("show j = 0 ∨ j = 1 by omega")&&s.includes("exact absent.1 hhead")&&s.includes("exact absent.2 hhead"));
 check("one full public axiom endpoint",a.split("#print axioms ").length===2&&p.target.full_theorem_assertions===1&&p.target.definition_body_assertions===0);
 check("26 accepted plus explicitly pending late provider",p.accepted_provider_count===26&&p.pending_provider_count===1&&p.provider_count===27&&p.node_count===28&&p.providers["P196.Direct196Overflow.BFwdW3LateTwelveThirteenReuse"].object===null);
 const order=new Map(p.topological_order.map((m,i)=>[m,i]));check("exact acyclic28-node closure",order.size===28&&Object.keys(p.graph).length===28&&Object.entries(p.graph).every(([m,ds])=>ds.every(d=>!d.startsWith("P196.")||order.has(d)&&order.get(d)<order.get(m))));
 check("335/338 proof chain absent",!Object.keys(p.graph).some(m=>/BThreeThree/.test(m)));
 const rows=[];let value=196n;
 for(let t=0;t<100;t++){
  const digits=[];let q=value;while(q>0n){digits.push(Number(q%10n));q/=10n;}
  const W=digits.length;let reconstructed=0n,power=1n;for(const d of digits){reconstructed+=BigInt(d)*power;power*=10n;}
  const prefix=[0,1,2].map(i=>digits[i]+digits[W-1-i]);let rev=0n;q=value;while(q>0n){rev=rev*10n+q%10n;q/=10n;}
  rows.push({t,n:value.toString(),W,prefix,lead:digits[W-1],value_matches:reconstructed===value});value+=rev;
 }
 check("all100 independent integer rows fit and validate",rows.length===100&&rows.every(r=>r.W>=3&&r.W<=48&&r.lead>0&&r.value_matches));
 check("both target triples absent in all100 rows",rows.every(r=>JSON.stringify(r.prefix)!=="[12,13,3]"&&JSON.stringify(r.prefix)!=="[12,13,12]"));
 check("independent numeric recurrence matches accepted time100 anchor",value===44757771534490515617290699271561508443627774644n);
 return {schema:"p196.all-time1213.distinct-peer.v1",status:checks.every(c=>c.pass)?"SOURCE_API_PASS_NATIVE_PENDING":"SOURCE_REVIEW_FAILED",reviewer:"root",author:"retained169_scope_check",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,assessments:[
 "The structural fuel48 is a computational choice. Exact value and positive lead are checked inside the closed proposition, so no unchecked width bound becomes a premise.",
 "The finite claim ranges over exactly Fin100. The public split at100 leaves neither a gap nor a repeated need for an unbounded computation.",
 "Modulo10 supplies all numeric digit bounds; the finite positive length, positive lead and exact value supply the other canonical premises.",
 "Canonical uniqueness compares the same orbit value, gives L=W and all in-range digit equalities, including the reflected index.",
 "Both three-column inequalities are transferred through a full prefix equality to the supplied d,L, not to a fresh unrelated witness.",
 "The late family interface remains a pending native dependency. No335/338 result or uncompiled parent is counted as accepted.",
 "Root independently recomputed100 integer rows using arithmetic digit extraction and numeric reversal; this is review evidence, not a replacement for kernel verification."
 ],source:x.source_pin,audit:x.audit_pin,numeric_rows:rows,native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0};
}
