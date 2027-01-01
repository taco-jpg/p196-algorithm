# Permanent zero-inflow guard obstruction

Original physical folded semantics, strict Lean4.19.0 and independent root official lean4checker PASS7, standard axioms only. Exact proof source blob 48b6f42c29c6e268e6aef86443265442017dc3ef.

A permanently present fixed symmetric guard prefix of positive width cannot have low carry zero at its right cut at every age and high carry zero there at every flat age, when the actual head is positive and flat clocks occur cofinally. This follows directly from original Transition and emit: its last column has q≤9, is nondecreasing at each true step, and doubles or more at every F. Four flat clocks force that column to be zero. Its emitted zero gives zero low carry at the preceding cut; its raw zero gives zero high carry there. Inducting back through the fixed prefix forces the true head to vanish. The delay lemma also gives delay1 on G at a zero guard column with high=g.

This excludes standard lower-radix carry lifts with fixed symmetric guards, zero lower-radix incoming carry, and shared high carry equal to the lower-radix growth clock (in particular high=0 on F). It does not exclude padded data with varying boundary carry, asynchronous/moving cuts, independent carry macros or the original reverse-add dynamics itself. No Lychrel conclusion.
