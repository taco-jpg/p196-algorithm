# Full T5 next-exit entrance exclusion

Status: **SOURCE_ONLY**. The complete Lean proof attempts are preserved in `Nonrestart.lean.txt`; native compilation, official replay, 和 imported axiom audit remain pending. This continuation is excluded from the frozen initial four-module gate.

## Exact source

`Nonrestart.lean.txt` SHA256:
`07bb646960bc3f6b171afa3b70b394b2f109f8a4e067fe0dad8421b24475ad8b`

The file imports `P196.X07FiveReturnFullGauge.Exit` 和 `P196.PaperX07NextExit.Orbit`. The pending `Exit.lean.txt` dependency has SHA256 `d0d024b081336f61e562168516f7a825fc94fcc7a320e35fa24123a795f82df4`. All four original FullGauge snapshots retain their previous hashes; the sealed canonical packet is untouched.

## New formal statements

```lean
X07FiveReturnFullGauge.familySource_scalar_step_formula
  (h q : Nat) (hs : FamilySource h q) :
  X07GuardBridge.quotientStep q = 115 * 10 ^ (h - 2) - 50

X07FiveReturnFullGauge.next_exit_no_full_five_source
  (h : Nat) (hh : 5 <= h) :
  ¬ FamilySource (h + 1) (88 * 10 ^ (h - 1) + 22)
```

The first statement cancels the positive factor `10^h-1` between the pending exact ordinary first-sum formula 和 the accepted guarded-step identity. The second applies accepted `PaperX07NextExit.param_step`, `last_quotient_value`, 和 `exit_value` at `n=h-3`, obtaining the actual scalar successor `176*10^(h-1)-66`. Membership in the full T5 family at exponent `h+1` would instead force successor `115*10^(h-1)-50`. Positivity of `10^(h-1)` makes those natural-number expressions unequal; the draft closes this arithmetic with `omega`.

This exclusion covers both parities at the same actual quotient 和 exponent. It rules out restarting the complete specified T5 signed-word family at the accepted next-exit input. It does not classify arbitrary five-addition returns, change exponents, or resolve P196.

## Reused results 和 coordination

Existing `PaperX07NextExit` arithmetic is used directly; the finite quotient chain is not reproved. A source search of the existing NextExit, ShortReturns, FiveReturnGauge, 和 PalindromicSources groups found no equivalent full-family exclusion. Existing fixed-source residue exclusions have narrower scopes.

The independently assigned `Continuation.lean.txt` exposes `familySource_ninth_state`: for an initial `FamilySource h q`, the same original ordinary orbit at time nine has value `(10^(h+1)-1)*(88*10^(h-1)+22)` 和 that quotient is guarded at exponent `h+1`. Its source hash at review was `6cdbc1cf9e7dba3e1a3a216e61444214b3709e89e0b7b92a352fb5442017efa1`. The new exclusion joins this interface without any factorization change. The continuation owner independently reviewed the two new API joins 和 found no static blocker.

## Verification boundary

Direct source checks covered the exact signatures of `guarded_step`, `repunit_pos`, `decimal_step_eq`, `param_step`, `last_quotient_value`, `exit_value`, 和 `Nat.eq_of_mul_eq_mul_left`. The complete proof terms are attempts pending elaboration. There are zero native executions 和 no claims of compiled acceptance. The draft contains no `sorry`, `admit`, new axiom, or `native_decide`.

The accepted dependency expansion is recorded separately by the continuation owner in `Continuation.dependencies.json`: the combined continuation requires 21 additional existing modules beyond the initial 38. The present Nonrestart import ends at `PaperX07NextExit.Orbit`, while the original-time consumer imports its `Main`; future verification must bind the actual chosen closure.
