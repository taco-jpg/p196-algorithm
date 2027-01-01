# Allflip T18 normalized center: corrected scope

**Correction:** The earlier version omitted the units overflow sent to a deeper ordinary layer when its outer pair sum is at least ten. The conclusion for the second calendar and its two-layer scalar3 induction are withdrawn. The previous source remains in Git history, but is not a valid theorem for that case. The first-calendar nonpeeling obstruction survives because the first inner layer receives no incoming units carry, and its deeper carry was already allowed arbitrary 0/1.

The allflip opposite-port normalization gives the padded reverse-complement map (K' = P-2-K-R(K)) with a zero prepended at each true growth, and requires (K+R(K)+1<P). Removing a pair of sum nine commutes with this map when the guard holds. Once no further sum-nine peel is made, the outer pair sum (s<9) evolves by (s'=17-2s-c) at flat clocks, (s'=8-s) at growth, with (c) the true carry from the interior.

For `001001010101010101`, the outer nonpeeling waveform is uniquely recurrent. The first inner ordinary layer has a 494-edge exact necessary carry graph, with incoming units carry zero and arbitrary deeper carry (including any deeper units overflow). Its recurrent trim is empty. Thus this calendar cannot sustain an infinite nonpeeling normalized core of increasing width, irrespective of deeper digits. In particular a fixed cut with bounded cap over a permanent scalar3 stock fails.

For the primitive T9 `001010101`, the outer waveform is again uniquely recurrent. However the corrected generalized two-layer graph over a scalar pair-sum-six stock has 4,845 edges, 22 recurrent-trim states/40 edges, six nonscalar inner states. The previous stronger induction does not follow. No exclusion of this second calendar is claimed here.

The general corrected ordinary-layer equations are: incoming low carry (e), deeper carry (d), outer pair sum (u); outgoing low carry (e_{next}=\lfloor(u+e)/10\rfloor), high carry (c=\lfloor(u+d)/10\rfloor), complemented digits (9-((u+d)\bmod 10)) and (9-((u+e)\bmod10)). In a growth the outer prepended digit replaces the first complemented digit and that digit is prepended to the deeper payload.

Run `node bounded-cap-obstruction.js`. This corrected scope does not establish decimal Lychrel existence or its negation, and does not exclude variable-cut recurrent peels.
