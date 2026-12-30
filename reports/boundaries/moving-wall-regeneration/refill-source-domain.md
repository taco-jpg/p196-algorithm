# V3RefillDomain

Label: **LEAN-VERIFIED**. This package continues the actual source-domain obligations left by [V3ReturnContract](physical-return-contract.md). Its six modules expose11 audited endpoints. The full-fibre inverse, original-word classification, ordinary-domain interpretation, and source-derived next LEFT port are separate statements; none assumes a returned class.

## Complete phase5 inverse of the refund fibre

For eight binary gauge coefficients, write

```text
H(a,m)=[a,y1,y2,y3,y4,y5,y6,y7,y8]
(y1,...,y8)=(1+9k1,8+9k2,3+9k3,1+9k4,4+9k5,1+9k6,1+9k7,4+9k8).
```

The valid source range is a≤7. Set g8=g9=0 and recursively, from i=8 down to1,

```text
g(i-1) = (yi+g(i+1)) mod2.
```

The Lean definitions `g0` through `g7` spell out that recursion. These are forced carries determined by the target word, not independent carry choices. The reconstructed precursor is

```text
B0 = r+10*g0
Bi = (yi-g(i-1)-g(i+1))/2 +10*gi,  1≤i≤8,
a = 2*r+(1-g0)+g1,  r≤3.
```

The arithmetic is natural-number arithmetic as in the Lean definition. The parity relation makes each displayed tail reconstruction exact.

`GaugeInverse.odd_preimage_classification` starts with an arbitrary bounded actual cap R at phase t mod6=5, the equality `capNext t R=H(a,m)`, and the original RIGHT port `capPort t R=V(t+1)`. It infers width9, then proves that R is the displayed precursor for some r satisfying the exact parameter equation. No input-width hypothesis is supplied. The terminal port fixes the outgoing carry0; moving backwards through the target columns determines all remaining carries. Since every tail target lies in1..17 and differs from9, each inverse column has the required quotient reset.

`GaugeInverse.odd_preimage_cap` proves the converse with actual bounded coefficients, high carry g0, inlet1−g0, the complete cap image, and the actual physical RIGHT port. This is the whole bounded refund fibre, including all gauges; it does not supply the preceding phase4 cap.

## The inverse forced by one complete original splice

`OriginalInverse.original_odd_preimage_classification` replaces the separate cap-image and RIGHT-port premises with one original word equation:

```text
mwNextJ_t(correlated(P,q,R))
 = U(t+1) ++ correlated(Pnext,q,H(a,m)) ++ V(t+1).
```

The hypotheses retain bounded source P,R, actual outside-prefix opposition, the same neutral count q, and `length(Pnext)=length(P)`. The proof obtains the actual LEFT port by comparing equal-length outer blocks. The published `OriginalReturn.extract_cut` lemma then derives the complete RIGHT cut; its lengths give width9, and cancellation gives both cap image and actual RIGHT port. The symbolic inverse follows. No equality of represented integers is substituted for equality of coefficient words.

The converse `original_odd_preimage_splice` constructs the exact correlated splice from the reconstructed precursor. It still requires the actual whole-prefix LEFT normalization and outside-prefix carry condition. This retained condition is the precise remaining boundary obligation, not a selected carry history.

## Ordinary meaning of the full acceptance domain

For arbitrary bounded A, the published four-block condition is `firstCarry A+secondCarry A≤1`, with both carries evaluated on complete computed remainders. `Ordinary.accepted_edges_iff` proves this condition equivalent to the four original `mwedgeOK` Boolean checks for source prefix2::A, every producer gauge, and every neutral count q.

The initial source bound follows from the coefficient bounds. Every subsequent junction bound is derived from the preceding complete original equation: `mwNextJ` is a sum of two normalized digit words, and the displayed next junction is a literal part of that output. No later boundedness or invariant is inserted into the checker equivalence.

`ordinary_block_of_remainders` applies original MovingWall soundness to the accepted domain. For a≥2 and k≥2, it proves the four ordinary decimal sources nonpalindromic and identifies the fourth reverse-and-add iterate with the displayed final template. Outer a stays fixed. Inner counts are exactly k,k+1,k,k+2,k+2; the neutral counts remain those of the original q+2→q construction. This is a symbolic local-domain interpretation, not a finite-survival experiment or proof that the domain returns.

## Actual head18 ancestry and the next physical port

For a bounded initial source2::A accepted by the original four-block condition, suppose its finish prefix starts with18. `OuterEighteen.eighteen_source_constraint` proves

```text
A=[] or A.head=8 or A.head=17.
```

Define e and k by normalizing the complete remainders after dropping their first two coefficients from `firstWhole A` and `finalMiddle A`. `eighteen_actual_remainders` proves e+k≤1 and the exact leading pairs

```text
qPrefix A       : [8,e]
finalMiddle A   : [9,8+e]
finishPrefix A  : [18,16+2*e+k].
```

The neighboring coefficient is therefore in16..18 and is correlated with the same actual remainders. The source ancestry and neighbor are consequences of the accepted construction.

`OuterEighteenStep` handles every bounded complete suffix D and 16≤y≤18. The actual phase8 even prefix of18::y::D starts13::y. Its next phase9 odd prefix begins `[8,2*y-19+e]`, where e is the normalization exit from the complete even successor remainder. This successor supplies the required physical odd LEFT port. The complete phase9 odd splice is equivalent to its *actual* RIGHT low exit being zero; no RIGHT cap return is inferred.

`OuterEighteenActual.actual_successor_port` connects that result to any complete original phase8 splice

```text
mwNextJ_8(18::y::D)=U9++K++R.
```

R is arbitrary, allowing variable appended RIGHT suffixes. K retains explicit coefficient bounds and minimum length2. The proof derives `K.take2=[13,y]` from the complete original equation, then supplies the actual phase9 LEFT port. Its full odd-splice iff still leaves the actual low exit zero. Thus this is a physically sourced class with a proved next port, not a freely chosen temporal itinerary.

## Verification, reuse, and remaining work

All six frozen public sources compiled under Lean4.19 and passed fresh official lean4checker replay, with one CPU,8GiB address space, and the existing per-module1200-second bound. Eleven printed endpoint audits contain only `propext`, `Classical.choice`, and `Quot.sound`. Independent semantic review of root's Ordinary and OriginalInverse adapters passed; root reviewed the contributed inverse and all three head18 modules. Private successful checks were not repeated for novelty. OriginalInverse's first missing-namespace elaboration failure is retained separately.

The coefficient gauge, original moving-wall soundness, complete-block acceptance predicate, complementary normalizations, generic prefix projection, and original cut-extraction lemma are imported. The head18 analysis explicitly credits reused private normalization-bound and middle-reassociation helpers; those helpers are not new endpoints. External V3RefillIncoming concerns its separate non-correlated terminal13 incoming family and is not rederived here.

The outstanding constructive obligation is a full source-return relation: an actual phase4 producer from the forward image of G(a), with compatible complete LEFT remainders and a nondepleting neutral/tile ledger. Interior coefficient9 may transmit a carry, so reset-only inverse assumptions cannot be imposed without proof. No closed cycle, all-time decimal certificate, or conclusion about196 has been obtained.

Current continuation boundary: [V3RefillSupply](refill-left-buffer-supply.md) now excludes the immediate four-original-splice opposed return to the full gauge source, including arbitrary natural cut counts, under its exact actual-prefix, bound and ledger hypotheses. The inverse/domain results above remain valid; an eventual source return must extend beyond that excluded immediate route or use a different physical interface.

## Original repository gate

Original changed gate: PASS6builds/6fresh official replays/11audits,105.992227s,639936KiB,oneCPU/8GiB. Verifier SHA256 `4f1a3b68fef309d5a0daca574e220f07504031ec091338fb346796c77c5b6a9e` remained unchanged. Command: `python3 tools/verify.py --changed 5932c45b6c13c659ffe94ca7a5141df71f90b376`; log SHA256 `ceb3e5ae6ed31a5fa7bbda359c48dae48f9c27247fb3527201bb23a514035075`.
