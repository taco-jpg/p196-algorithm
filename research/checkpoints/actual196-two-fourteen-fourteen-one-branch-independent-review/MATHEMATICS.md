# Independent mathematical review — v1 incoming profile

Exact source authority: f100ac6622ff2ee881373b786c066f445e8b94f7. The complete43576-byte source and6873-byte imported audit were read. This is a source and paper-argument review; Lean acceptance remains pending.

1. The public target is an actual canonical representation of orbit196(k), with width at least9 and prefix[9,16,12,6+9h], h<=1. The first consumer has11 explicit arguments. The full21414 consumer keeps its original nine arguments; it does not add a hypothetical occurrence premise.

2. The predecessor helper constructs a canonical representation of orbit196(k-1), derives its width from decimal-length uniqueness, and uses canonical digit uniqueness to obtain the full forward-column join to the supplied current digits. A local admissible image is never substituted for an actual earlier orbit state.

3. The old clock inequality2W<=k+7 gives k>=11. A reverse-and-add step increases width by at most1, so the actual predecessor has L>=8. Nongrowth gives L=W; growth gives L+1=W. Every subsequent nongrowing link in the exclusion chains retains the same width, so its canonical positive-clock hypothesis remains available.

4. In nongrowth, successive exact digit/carry equations force prefix[4,18,5,13+4h], lower cuts[0,0,1,0,1] and reflected cuts[0,1,0,1,h]. The independent necessary-cell model confirms both h cases, including all four columns and five cuts.

5. Before actual-history exclusions, growth gives prefix[18,7+9b,5+9c,1+9z-h], lower cuts[0,1,b,c,z-h], reflected cuts[1,b,c,z,t], and h<=z. The h=1 corner forces c=0,z=1,t=1. The finite model independently confirms this larger local profile; it does not silently discard the mixed bits.

6. The mixed case b=0,c=1 is exactly[18,7,14]. Its actual nongrowing predecessor is[9,3,17], whose actual nongrowing predecessor is[4,11,18]. The latter has no admissible incoming image in either mode. In growth its delayed third contribution is at most8 and the other remainder at most9; in nongrowth the forced carries bound the third output below18. Canonical actual predecessors supply the contradiction.

7. The mixed case b=1,c=0 has[18,16,5] and fourth<=10. Actual nongrowing predecessors successively have[9,8,2] fourth<=15, [4,14,0] fourth<=17, [2,7,0] fourth<=8, then[1,3,10] fourth<=3. The last prefix requires growth, whose delayed fourth contribution is at least7. The complete argument therefore excludes this actual case without assuming that a compatible local predecessor occurs in the orbit.

8. With both mixed cases excluded, b=c is justified by the actual-history argument. The public growing row is consequently[18,7+9b,5+9b,1+9z-h], with all corresponding carry equalities retained. The h=1 corner now also forces b=0.

9. If L=8, the fourth lower and reflected cuts refer to the same carry index. For h=1 these cuts would be z-h=0 and t=1, contradicting equality. The public implication L=8 -> h=0 is therefore a true centre condition; it is not inferred merely from a short prefix.

10. The full21414 consumer uses the parent's actual r@(k-3) witness and W-2 width, and supplies the complete incoming theorem conditionally on v=1. Natural-number clock subtraction is normalized by Nat.sub_sub, yielding the exact(k-4) predecessor. The new quantified row is forward-joined to that same r.

11. Removing the single1664-byte v=1 insertion recovers all2712 raw bytes of the parent public type. The old v0 condition, p/q/r witnesses, widths, clocks, all three joins, column prefixes and all low/reflected carry lists remain literal. The unchanged caller and complete imported examples guard against a vacuous weakened statement.

12. Both source-level and imported selected axiom prints are present, with no sorry, admit, custom axiom, unsafe declaration or native_decide. All30 private theorem bodies were read. Compilation, official same-object verification and expanded-type/axiom audits are still necessary before either endpoint is considered established.

The finite-cell checker provides15 independent necessary-constraint checks. It is computational cross-checking of the paper argument, not a separate proof of actual occurrence, P196, original196 entry, First228 existence or global palindrome avoidance. Current native8 scope is unchanged; this source and its width parent are future-only.
