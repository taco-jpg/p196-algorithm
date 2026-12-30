# An all-time mod-11 invariant of guarded X07 quotient continuation

**LEAN-VERIFIED** for the scalar congruence, arbitrary scalar iteration, varying containing widths, and the exact five-step source obstruction. The application to guarded decimal trajectories uses the existing X07 identity.

 Let `m=digits(q)` and let `R_m` reverse exactly m decimal digits, retaining leading zeroes before reversal. Define

`F(q)=q+R_m(10^m-q)+1`.

For every positive integer q,

- if m is odd, `F(q)=0 (mod11)`;
- if m is even, `F(q)=2q (mod11)`.

Consequently the set of positive multiples of 11 is forward-invariant under every scalar iterate of F. This is an all-iteration statement, with no bound on digit length or iteration count.

## Proof

Write `a=sum_{i=0}^{m-1} a_i*10^i`, including padded leading zeroes. Since `10=-1 (mod11)`,

`R_m(a)=sum_i a_i*10^(m-1-i)=(-1)^(m-1)*a (mod11)`.

The m-digit word for `10^m-q` is the digitwise nine-complement of the padded m-digit word for `q-1`. Therefore the following identity is exact over the integers:

`R_m(10^m-q)=10^m-1-R_m(q-1)`.

Substitution into F gives

`F(q)=10^m+q-R_m(q-1)`.

If m is odd, the residue is `-1+q-(q-1)=0`. If m is even, it is `1+q+(q-1)=2q`. In either case `11|q` implies `11|F(q)`, and induction proves forward invariance for every scalar iterate.

## Consequence for the five-addition return

The exact five-addition family proved in [`X07FiveReturn.md`](five-addition-return.md) starts at exponent h>=5 with the quotient

`q_5(h)=9*10^(h-1)-52`.

Its residues are

`q_5(h)=1 (mod11)` for odd h,

`q_5(h)=5 (mod11)` for even h.

Both are nonzero. The previously proved three-addition family and this five-addition family end with quotient `11*10^(h-1)`. The eleven-addition doubling family ends with quotient `17039=11*1549`. Thus all three endpoint types have quotient divisible by 11.

Starting from any of these endpoints, every subsequent guarded quotient remains divisible by 11. Therefore the exact five-addition family cannot begin at the next exit after any of these endpoints, at any width. More generally, it cannot begin at any stage reached solely by guarded continuation from a quotient divisible by 11.

Here a bridge begins at its last guarded input before the exit addition. The contradiction is already present at that input; no assertion about the unguarded subsequent dynamics is needed.

## Scope

The invariant is unconditional for the scalar map F. Its application to the actual decimal reverse-and-add orbit uses the existing X07 identity only while the fixed exponent's guard `0<q<10^h`, `q=2 (mod9)` is satisfied. Once the orbit exits, repeated scalar applications of F need not describe the actual decimal orbit. An intervening, different unguarded bridge could return with a different quotient residue. This theorem does not exclude such bridges, does not exclude every other five-addition family, and does not prove or disprove existence of a decimal Lychrel number.

The source-residue obstruction concerns the exact quotient `9*10^(h-1)-52`. At even h it also applies to every source with the same full signed-difference word `(1,5,0^(h-4),-5,-1)`, because paired changes of the source digits leave their alternating digit sum modulo 11 unchanged. No such extension to arbitrary odd-width gauge variants is asserted.

## Independent arithmetic checks

Run `python3 calculation/bands/complementary-piston/five-return/quotient_mod11.py`. It imports no P196 code and uses Python integers and literal decimal-string reversal. The completed run checked:

- all 99,999 positive q<100,000, including padded power-of-ten cases, against the reversal sign and both parity formulas;
- all 9,090 multiples of 11 in that interval for the forward-invariant residue;
- 10,101 actual whole-decimal guarded additions with q=11 (mod99), using `N+reverse10(N)` independently of the quotient expression;
- source residues at every h=5,...,1000, and divisibility of all three endpoint types.

All checks passed. They are controls for the displayed arbitrary-width proof, not a replacement for it. The modular lemma is formalized in `lean/P196/Dynamics/RepunitQuotients/Mod11/Basic.lean` and registered by `lean/registry.d/dynamics/repunit-quotients/mod11/RepunitQuotientMod11Dynamics.json`.

## Formalization

The formal map is `X07QuotientMod11.quotientStep`. It uses the existing executable `decimalLength` and `value (reflected (paddedDigits a) m) m`. It fixes zero solely to make the map total; for positive q it is the displayed X07 scalar map.

Registered endpoints cover the padded reversal congruence, one-step formula, arbitrary scalar iteration, arbitrary valid varying widths, the exact source residue, and the source-unreachability corollary. The varying-width result assumes each width contains its positive quotient; it does not identify arbitrary scalar updates with unguarded ordinary decimal additions.

## Constructive limit of this obstruction

The original checkpoint left odd-width digit-gauge variants open. The new companion result `reports/dynamics/repunit-quotients/gauge-return-closure.md` resolves that narrow question positively: `q_g(h)=575*10^(h-3)+525` is a valid source of the SAME five-step return for every h>=6, and `11 | q_g(h)` whenever h is odd. It even has an explicit 11-divisible guarded predecessor at every odd h>=7. Therefore the exact-source Lean corollary must not be promoted to a claim that every five-step source is excluded. The separate full-gauge transition argument still prevents the five specified return families from composing with each other.


## Six-step scalar absorption (LEAN-VERIFIED)

For every positive q with q=2 modulo9, every scalar iterate F^t(q) with t>=6 is divisible by11, whether or not q started in that class. This deduction reuses the existing ordinary-decimal theorem `AstraModular.orbit_six_dvd11` in `lean/P196/Foundations/LychrelDigitSums.lean`; it is not a new proof of that foundation theorem.

Let d be the decimal length of q. Choose an odd exponent h>d+6. The known X07 scalar law preserves charge2 and increases digit length by at most one per addition. Hence the first six scalar steps remain guarded at h, so ordinary decimal iteration gives `S^j((10^h-1)q)=(10^h-1)F^j(q)` for 0<=j<=6. The existing theorem makes the j=6 integer divisible by11. Because h is odd, `10^h-1=9 (mod11)` is coprime to11. Therefore 11 divides F^6(q). The formal scalar invariant proved above supplies every later time.

This theorem is formalized in `lean/P196/Dynamics/RepunitQuotients/Mod11Absorption/Basic.lean`, importing the newly published `P196.Dynamics.RepunitQuotients.OrdinaryBridge.Guard`. The six registered endpoints include exact equivalence of the two positive scalar maps, an odd-exponent embedding of any finite scalar prefix, absorption at time six and every later time, and the canonical-source ancestry bound. For each requested time t the formal proof chooses the auxiliary odd exponent h=2*F^t(q)+1; it does not assert that one auxiliary exponent works forever. An actual bridge may still leave the scalar11 class, as the explicit four-step counterexample in [`X07GaugeReturnClosure.md`](gauge-return-closure.md) demonstrates; guarded continuation then re-enters it within six scalar additions, unless it exits sooner.

The registered corollary `original_five_source_ancestry_bound` states that `F^t(q)=9*10^(h-1)-52` with positive charge-two q and h>=5 forces t<6. The odd-width gauge family avoids this exact-source obstruction.
