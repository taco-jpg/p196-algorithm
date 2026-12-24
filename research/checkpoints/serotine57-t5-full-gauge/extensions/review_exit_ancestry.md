# Optional Exit 和 ancestry continuation review

**Static/API review: PASS; no definite mathematical or Lean API blocker found.** No Lean execution occurred. Both continuations remain uncompiled 和 excluded from the sealed initial four-module gate; this review did not modify that packet.

Reviewed `Exit.lean.txt`: SHA256 `d0d024b081336f61e562168516f7a825fc94fcc7a320e35fa24123a795f82df4`.

`reference_first_sum_formula` matches the accepted canonical phase-zero coefficient word 和 the existing `value_nines` identity. Its proof follows the accepted `seed_formula`/`endpoint_formula` expansion pattern: unfold the existing template, eliminate natural-number subtractions using `val(replicate n 9)+1=10^n`, expand products, 和 normalize multiplication. This is a plausible source proof; its tactic behavior still requires compilation.

`realization_first_sum_formula` correctly joins pending `realization_first_sum`, accepted `X07FiveReturn.first_step`, 和 the proposed closed form. For width `h=n+5`, the ordinary first sum is proposed as `(10^h-1)*(115*10^(h-2)-50)`.

`realization_exits_guard` uses the positive common factor 和 `10^(n+5)=100*10^(n+3)`. Since `10^(n+3)>=1000`, its remaining strict inequality follows. The pinned Lean4.19 signature of `Nat.mul_lt_mul_of_pos_left` matches the supplied arguments. No parity restriction is needed.

`familySource_exits_guard` keeps the same exponent 和 quotient, uses the existing decimal-step equivalence, 和 rewrites `h-5+5=h`. Its conclusion is the actual ordinary first-step threshold inequality. A general `Realizes` witness does not itself assert the charge-two guard; the `FamilySource` consumer supplies that initial guard. Thus the final theorem describes an actual first exit for guarded family sources, while the preceding general theorem gives the numerical threshold for every realization. Neither theorem excludes later changes of exponent or supplies an infinite-orbit conclusion.

Reviewed updated `Ancestry.lean.txt`: SHA256 `3e72932f5e26c2003b921faa73e548194bacd219f8932be421843c66bf794c9d`. Reversing exactly the opening two-line wording change reconstructs the previously reviewed SHA256 `9baed3bb4039b51c5135168d3e9a05df1b525c7b3d36f6b3b7bcb09d52fe5d70`. Mathematical statements 和 proof bytes are unchanged. The new wording correctly specifies scalar depth below six from a charge-two start, resolving the earlier ambiguity about counting distinct ancestors.
