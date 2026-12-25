# FourthPhysical: exact instance-bind simplification repair

Original source98c3213f7eea26657a9c99c3646b763c09f748d6 failed its first compilation in run51837947536, job160261787157. Root reported a single remaining proof goal at candidate_of_rows, source195: the do-bind of some(row1) remained after the existing simplification. The nine step equations, six prefix equations and terminal LowQuad evidence were already present. No new object, replay or audit was produced. The original log was collected once by root; this task did not fetch it.

Only candidate_of_rows changes. A local equation
`have hbind {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl`
is introduced, then hbind is added to the original simp-only set. This exposes the exact typeclass bind form emitted by the do expression. Its proof is definitional, and each subsequent row is supplied by the original he/hp hypotheses.

The complete public declaration and proof, all nine private statements, the other eight private proof bodies, imports, options, limits and full1407-byte audit remain unchanged. The full source is reconstructed both forward and backward by two substitutions inside one private proof. No linter, native method or resource bound is changed.

This is a source-only repair, not a successful native compilation or measured performance result. Root owns the authoritative original-failure publication, independent delta review and any later activation. The new source must pass the original strict compile, same-object replay and full imported audit before native acceptance.
