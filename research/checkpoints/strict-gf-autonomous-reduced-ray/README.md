# Autonomous whole-number strict-GF reduced ray

For a padded decimal deficit (A) of width (m>0), put (B=10^m), (Q=A+\operatorname{rev}_m(A)), and define (D) digitwise by subtracting nine times the mirrored actual addition carry from each symmetric raw sum column. These reduced digits are in 0–9; paired digits are equal or opposite 0/9.

The exact two-clock strict-GF deficit result, including its true overflow, is
[
  J+\operatorname{carry}(J)10B=B+11D+2.
]
Here (J) is the retained normalized width-(m+1) deficit. The next macro is valid precisely when (11D+2<9B).

`StrictGFReducedRay.lean` proves the digitwise reduction, the integer identity by signed carry telescoping, the exact gate, and the autonomous recurrence. For any finite padded initial ray (r), define (A'=\operatorname{normalize}(10^m+11r+2)), then (r'=\operatorname{reduced}(A'+\operatorname{rev}(A'))), increasing the ray width by one. `autonomous_ray_existence` proves original decimal Lychrel existence if every recursive ray obeys the explicit reduced gate. No exterior/center separation, artificial clock choice, or preimage assumption is made.

**No initial ray satisfying the infinite sequence of gates is established here.** This is an exact constructive criterion, not a proof of existence.

## Replay / exact manifest

- `StrictGFDeficit.lean`: original verified provider blob `b2ebe8ea9477ec297519092ebfaa194c4038d7c3` (PASS4).
- `StrictGFReducedRay.lean`: exact updated endpoint blob `be82078422859bfb97cbe464385f28833ea59fc1` (PASS8).
- Original dependency `ScalarRenewalMacroNumeric.lean` `1ffdc87982a49848ed8f418a040d175ca659e156`; `ScalarRenewalFiniteCore.lean` `18c845e86270edc1521e5e33c6f1924f9ef9b9b7`; `ScalarRenewalProfile.lean` `b520d61319129474f3861a51009e04f2eb2e5f61`; unmodified original arithmetic/foundations. Use the original published dependency closure; compile the provider before the endpoint.

Root independently hash-matched both exact files, strict Lean 4.19.0 warnings-as-errors, then official lean4checker exit 0. All twelve reported endpoints use only propext, Classical.choice and Quot.sound as needed.
