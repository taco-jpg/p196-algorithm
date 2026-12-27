# One further exclusion by finite-width propagation

Status: source-only, uncompiled. The direct twenty-row dependency at d2945fc3545807bc9c9b9005ca53b1aa4ab66722 has genuine independent source review a511a95ddb221e00eee6258b665e1902357c2912, but its native acceptance remains explicitly pending. No compiled-object admission is inferred from its source or review.

## SAME-row state

For a complete admissible symmetric q of width L, let B = nextColumns q L and assume carry q L = 1. At an actual index i<L, consider the four facts q i=9, carry q i=0, carry q (L-i)=1, and carry B (L-i)=1.

If i+1<L, the reflected q recurrence and its bit bound force carry q (L-(i+1))=1. The low q carry at i+1 is zero. The delayed growing term is (9+1)%10=0, so B(i+1)=q(i+1)%10. The reflected B recurrence reads 1=(q(i+1)%10 + carry B(L-(i+1)))/10. The bound q(i+1)<=18 and the actual next B bit<=1 force q(i+1)=9 and that next B bit=1. Thus the same four-fact state propagates one position.

Ordinary Nat induction extends this state to L-1. Actual symmetry then gives q0=q(L-1)=9, contradicting q0=11. This is a proof over arbitrary finite L, not a finite history census, independent bit assignment, or new model execution.

## Actual tuple excluded

The reviewed twenty-row source supplies the SAME plateau when Q9=4, including carry B((L+1)-11)=1. At the tuple (U10,Q9,Q10,k)=(17,4,9,1), k is exactly carry Q(L-10). The actual low Q10 carry is zero because Q9=4 and carry Q9<=1. The plateau index equals L-10. The same actual Q and B therefore satisfy the forbidden nine state at index10.

The bound 10<L is derived, not assumed. The accepted continuation gives10<=L; if L=10, actual Q symmetry would equate Q0=11 with Q9=4. Thus the generic contradiction applies without adding any original premise.

The new literal list removes only (17,4,9,1). Its Q9=4 part is now exactly (17,4,5,0) or (18,4,14,1); the other seventeen rows and the prior conditional B/C/D plateau remain unchanged. The result retains the original seventeen binders, fourteen premises, and five conclusion implications. It asserts neither actual occurrence nor a global contradiction for196.
