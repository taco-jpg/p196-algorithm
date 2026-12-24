# Independent review delta: width, scalar binding, 和 guarded continuation

Status: STATIC SOURCE/API REVIEW. No compiler, official replay, imported
axiom audit, numerical search, or graph census was executed by this reviewer.
No definite mathematical or API blocker was found. Actual elaboration
remains pending.

## Exact reviewed inputs

| File | SHA256 |
| --- | --- |
| Source.lean.txt | 66ff8eb72ea74109c60235552c57b6e64024bb1b6fee9fa5f6ba1060ebff96c7 |
| Width.lean.txt | 9fce7897590158318843449f45e65e156bf6b1d1a3d251e77c11ad76390b5c67 |
| Residue.lean.txt | 3e75a61a6d104788e494ffc5cb49804daf8ae2828677f1b7b13d49911ce7bbf7 |
| Main.lean.txt | 845f6808abd86cdbcf0e4f886043a88162999b9ba6247afe4c4e652b2e3cb841 |

Source differs from the initial review by the new reference_quotient
nonempty-control component. Main includes canonical_family_source.

## Width

The complete signed word gives first signed difference one. For the first
digit a 和 last digit b of the arbitrary complement A, this forces
a-b=1, a>0, 和 b<=8. Writing A as its remaining prefix followed by b
retains every interior digit. The bounded prefix has value below its next
decimal power, so A has value below nine times that power. Consequently
the quotient 10^length(A)-val(A) is strictly above the previous decimal
power. Its upper bound follows from val(A)>0.

This establishes full width without a charge-two assumption. The original
ModularAutonomy.canonical_of_pow_bounds 和
DecimalQuantitativeMass.decimalLength_of_canonical APIs match the supplied
arguments. Natural subtraction underflow is excluded by the displayed
numeric bounds.

## Actual first sum to scalar first sum

Main.realization_scalar_step now imports the accepted DecimalBridge.
Both ordinary inputs have the SAME exponent n+5 和 actual quotient width
n+5. The strict lower bounds required by step_repunit_mul are proved for
both inputs. Source's first-sum equality is transferred through the exact
decimal_step_eq theorem twice, then the positive common repunit factor is
cancelled. The remaining equality is precisely the original executable
quotientStep equality after replacing both actual decimal lengths.

The two decimal implementations are therefore joined explicitly. Neither
the old guard predicate nor an equality of unrelated scalar tracks is
silently substituted.

## Full family, nonempty control, 和 parity

FamilySource retains h>=5, the actual X07 guard, 和 an existential witness
for the complete bounded complement word. The source's numeric quotient
is bound to the SAME q. The conversion n=h-5 preserves all exponents.

reference_quotient identifies the reference realization with the existing
canonical five-step quotient by positive-factor cancellation.
canonical_family_source gives a witness for every n, including n=0.
It proves positivity, the strict upper guard, 和 residue two modulo nine;
the new family predicate is therefore nonempty at every permitted width.

familySource_even_mod11 applies only at even h. The existing odd-width
multiple-of-eleven realization remains outside this obstruction. The
five-step return 和 nonpalindromicity results retain the original ordinary
orbit, including the initial term.

## T11 continuation

multiple11_scalar_no_even_family quantifies over arbitrary scalar time
from any positive multiple of eleven. t11_scalar_no_full_five_source
specializes to quotient17039 和 even fixed exponent2h.

t11_guarded_orbit_no_full_five_source supplies the exact ordinary guarded
prefix premise for every j<t. It imports guarded_orbit_eq, cancels the
same positive repunit, 和 reaches the exact scalar-family contradiction.
The t=0 case remains sound: the guarded-prefix premise is empty, while
the target family's h>=5 premise still supplies positive-factor
cancellation. No unguarded excursion is identified with the scalar orbit.

Scope remains the same fixed exponent2h. This theorem does not classify
possible new exponent factorizations after an unguarded excursion, prove
the entire five-family compatibility matrix, or establish a196 result.

## Rewrite/API inspection

The pinned Lean4.19 Rewrite/KAbstract source was inspected, without
executing Lean. Its accepted first match commits pattern metavariable
assignments. Thus Source's uninstantiated step_eq_val_pairs fixes N at
the first source input; a distinct right-side input is not rewritten
by that SAME theorem instance. Main's two separate decimal_step_eq
rewrites handle the two different ordinary inputs. No concrete
both-sides-rewrite defect was found. Explicit N arguments would document
the intended occurrence, but are not a required mathematical repair.

The exact cancellation API Nat.eq_of_mul_eq_mul_left expects the positive
common left multiplier followed by the equality; both Main applications
match it. The list reversal, append, source-width, scalar-map, 和 guard
APIs were directly inspected. This review cannot predict every tactic
elaboration outcome or replace actual verification.
