# Nonnegative additive physical carry-category invariant: exact doomed-witness obstruction

A possible weighted safe invariant would assign nonnegative weights to ordinary cells keyed by actual F/G and carry modes, plus center weights, so a total W(row)>0 implies the actual next integer nonpal and W never decreases. Restrict to these11 safe-supported categories:
F_hi (ordinary q10..17 in F), F_18, F_cent (actual odd center c≥10 in F);
G_hi (ordinary q10..17 except11), G_18, G_lo (ordinary q1..8), G9_00/G9_01/G9_10/G9_11 (ordinary q9 classified by actual low outgoing and high outgoing carries), G_cent (actual odd center c>0 in G).
All other weights fixed0. This support gives W(Bad)=0: original Bad either all raw q≤9, with actual F and no carries, or exceptional q∈{0,11}, head11, true center0, actual G. No claim about signed weights or other nonlocal state classes.

If W is nonnegative and nondecreasing under every actual step, every physical source whose later actual trajectory reaches a palindrome must have W=0: just before palindrome, original Bad exact gives W=0, so previous W≤0. Hence each nonnegative local weight occurring in any such actual source must itself be0.

Checker 28642bf4347392da419d9bf168b799470d9ab434 contains precisely eleven explicit literal reverse-add witness paths (no search in checker). Each source contains the corresponding category as computed from actual full outgoing carry tape, each step exactly original n+rev n, each final target truly palindrome. Together they force all eleven weights0, eliminating a nonzero invariant of this proposed category family independent of any Bellman vertex potential or LP formulation. Example categories: F_18 at1990→2981→4873→8657→16225→68486; G9_01 at198→1089→10890→20691→40293→79497; G9_10 on actual 89 trajectory at85189247→...→8813200023188. Full literal paths in checker.

No statement for arbitrary adjacent/memory weights, signed potentials, restricted source languages, or global Markov domination. This is an exact scoped infeasibility certificate, not an attempted universal no-go and not a proof of existence.