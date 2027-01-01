# Exact factor-modulus skip and raw two-growth ancestry

Source: `FactorSkipRaw.lean`, Git blob `96ba92418b1160b8bfd46378a8d172fea9889763`. Original decimal arithmetic and physical folded transducer. Independently replayed by the root researcher with Lean 4.19.0, warnings as errors, and official lean4checker: all nine printed endpoints passed, only standard axioms. The two physical growth theorems use propext alone. The exact arithmetic target and folded reconstruction use propext and Quot.sound; actual realizability/safety uses the standard three.

For r,t ≥ 0, any actual realization of ordinary pair sums [10] followed by r nines, [8], and t eighteens, with doubled center 18, has reverse-and-add value

`11*10^(r+1)*(10^(r+2*t+3)-1)`.

For r≥1 the source and target are nonpalindromes. The actual preceding even row is 9^(r+1)18^(t+1), and two original **growth** clocks yield the exact target; for the safe version all three actual rows are nonpalindromes. Both stock parameters are independent. The proof has no claimed recursive return or bounded-root selector, and does not prove a Lychrel number.

A concrete arithmetic interpretation: Q=10^p, 1≤s≤p/2, j∈{1,…,9}, f a padded (p−1)-digit palindrome whose exact number of terminal zeros is s−1. Then N=(jQ+10f+j)(Q−1) has the displayed raw source with r=p−s−1,t=s−1. Its original next value is 11·10^(p−s)(10^(p+s)−1). The parent independently verified 1,278 actual integer examples and 435 raw-family examples; these numerical checks supplement, not replace, the all-width Lean theorem. The modulus jump can be large despite only one digit growth, because the multiplicative cap changes.

Replay in the original Lean 4.19 workspace with the archived `FoldedAliasHitTime.lean` dependency from `../centered-stock-relay/` (exact blob `47bcc6c4c5095f670ff30669294b31403e02fd0d`) and its original dependency closure. Compile using `lean -DwarningAsError=true -o FactorSkipRaw.olean FactorSkipRaw.lean`, and replay with official Lean kernel checker. The split lemma is reproduced from ScalarRayDigits, source c3b8b15e85722298dd7e5bf545b6ad29b7e8ca90, avoiding a separate import.
