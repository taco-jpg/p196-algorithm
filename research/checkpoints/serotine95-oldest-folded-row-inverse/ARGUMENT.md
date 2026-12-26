# Oldest folded-prefix predecessor obstruction

Status: SOURCE_ONLY_NATIVE_PENDING. Original decimal196 remains unresolved.

The accepted28-digit witness3049191999135602001740806000 has first27 folded coefficients

[3,0,4,15,1,17,1,13,16,10,1,3,7,6,6,7,3,1,10,16,13,1,17,1,15,4,0].

This source concerns every canonical digit splitting of that prefix. It retains a genuine admissible predecessor p and its actual low/reflected carries.

## Nongrowing transition

At position i set a=carry(p,i), b=carry(p,L-i), x=p(i), y=carry(p,L-1-i). Accepted Foundation gives carry(p,i+1)=(x+a)/10, b=(x+y)/10, and q(i)=(x+a)%10+(x+y)%10.26 closed38-case implications transfer the actual carry states from(0,0). After column25 the next state is(1,0). Required column26 output0 is impossible for x<=18,y<=1 with(x+y)/10=0. Each finite implication uses ordinary Lean decide. ACTUAL_SEARCH.json retains the actual state trace.

## Growing transition

The actual outer output3 and final carry1 force p(0)=12. The next reflected digit is(12+carry(p,L-1))%10>=2, contradicting required next folded output0. Actual row symmetry and reflected carries are retained.

## Scope

The complete public type is repeated in the full imported audit. It excludes this specific oldest prefix for every predecessor width>=27. No whole-window exclusion or original196 occurrence follows. The concrete pumping-seed image lemma fixes a digit splitting; this stronger prefix statement allows every splitting. Strict compile, same-object replay and full imported audit remain pending.

## SAME original196 attachment

The additive endpoint actual196_row_cannot_have_oldest_prefix retains the canonical representation of orbit196(k), width>=28, and the same27 folded-prefix equalities. k=0 contradicts width3. For k+1, canonical_exists supplies the actual predecessor orbit196(k); representation_next supplies its actual successor. Canonical width and digit uniqueness identify that successor with the supplied row, and nextWidth<=L+1 supplies L>=27 before applying the generic obstruction. No alternative orbit or digit realization is substituted.

This source/full2 audit remains uncompiled. The preceding generic proof body is exact.
