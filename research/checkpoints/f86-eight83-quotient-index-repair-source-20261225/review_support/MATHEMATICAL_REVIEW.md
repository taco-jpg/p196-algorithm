# Independent current Eight83 repair review

## incoming_p10_nine

The existing reflected bit b is split into0/1. With b=0,17=x%10+8 and1<=x<=12 force x=9; the unchanged equality0=(9+c)/10 and c<=1 force c=0. With b=1, the same bounds force x=8; Nat.div_eq_of_lt proves(8+c)/10=0, contradicting hback. The local clear hback only limits the subproof context; no premise is removed from the theorem.

## grand_tenth_cases

The actual quotient(x+f)/10 is first proved0 or1 from x<=18 and f<=1. The existing A9=2/11 disjunction is then split. After literal reduction, the four equations are9=x%10+2,9=x%10+3,9=(x+1)%10+1, and9=(x+1)%10+2. The same quotient equality supplies the corresponding range, yielding x=7 or16. This is a symbolic case proof, not a new numerical model.

## grand_eleventh_cases

For existing A10=7 or16 and carry r<=1, the low quotient is respectively0 or1, established by Nat.div_eq_of_lt or the unchanged large_div lemma. Splitting the actual(y+g)/10 quotient makes the remaining equations9=y%10+7,9=y%10+8,9=(y+1)%10+6, or9=(y+1)%10+7. Together with the original y<=18 and quotient range, these yield y=2 or11.

## literal_reflected_index

The new typed equality presents high_step at i=10 as carry B(N-10)=(B10+carry B(N-11))/10. The original10+1 index reduces definitionally to11. With B10=7 and the exact same row_bit bound on carry B(N-11), Nat.div_eq_of_lt proves the quotient0 and equality transitivity closes the claim. No additional carry assumption is introduced.

## literal_growing_emission

The new hAP12 states the growing emission at literal column12 before rewriting the existing SAME A-to-P equality. Since11+1 reduces to12, it has the original grow_step type. grand_delayed_positive already gives1<=(A11+carry A(V-12))%10; Nat.le_add_left has exact orientation n<=m+n, so its composition proves1<=P12 from the nonnegative leading summand. Width12<V follows from the unchanged15<=V.

## same_actual_history

The whole public proof is byte-identical. It extracts a,p,V,W once from the inherited Eight84 witness, obtains canonical admissibility for those rows, and passes those same A/P columns, widths, growth carries and hAP/hPU equations to incoming_seventeen_eighteen_cut. The future cut uses the same U=columnSum d L and the same reflected L-12 position. It contradicts the incoming value1 with the future value0, without adding an ancestor, width, age or growth premise.

## api_and_elaboration_boundary

Complete pinned Lean4.19 Nat Basic and Div Basic source bodies confirm Nat.le_add_left:n<=m+n and Nat.div_eq_of_lt:a<b->a/b=0. The unchanged local large_div has10<=x<=18 and b<=1. The new annotations normalize closed numeral indices and use the same existing row functions. No concrete type or mathematical defect was identified; this review performs no Lean elaboration or kernel check.

## statements_and_literal_audit

All43 declaration headers, including42 theorem headers and one support definition, are unchanged. The full7,296-byte public suffix, original17 binders/14 premises/five conclusion implications,83 literal support leaves, retained Eight84/carry/history conjuncts, and complete19,501-byte literal audit are exact. The full source and literal audit types include their original initial LF.

## actual_failure_and_current_admission

The preserved original receipt has exactly four processes: successful Eight84 compile/replay/imported-audit followed by failed Eight83 compile at five distinct locations. Error-recovery sorryAx remains rejected; Eight83 has no object/replay/audit. The later genuine Root7cf853 acceptance admits only Eight84, preserving the aggregate failure. It matches the current reference source and original object identity; this reviewer does not reacquire or independently admit that object.

The repaired source remains uncompiled. The genuine Root acceptance of the earlier Eight84 prefix is a separate dependency receipt; the original two-target job remains failed.
