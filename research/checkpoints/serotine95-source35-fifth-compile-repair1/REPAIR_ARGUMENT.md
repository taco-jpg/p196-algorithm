# Source35 fifth-column compile repair

The saved original run 51931467512 / job 160561254940 / attempt 1 accepted NineFourteenOneElevenIncomingProfile through its compile, official same-object replay and full1 audit. Source35FifthColumnConstraint then failed compilation. NineTwoSevenAffineIncomingProfile was unattempted. The original terminal is closed; this repair reads only the saved Git text. The error-recovery axiom print containing sorryAx is not acceptance.

## Exact source change

The paired repair is f2ead26d6bbf3e20180516952c836bc8d37152b3. SOURCE_DELTA.json records two insertion frames and their complete inverse. No declaration signature or hypothesis changes. Both public types, all 22/16 original callers, the complete imported audit, imports, options and axiom commands remain exact. The growing-parent theorem and both other private helper bodies are unchanged.

The private fifth_scalar retains hX, hY and hZ and now uses each directly:
`Nat.le_trans (by omega : X <= X+r) hX`, with the corresponding Y/s and Z/t terms. These are the actual digit-sum upper bounds X<=9, Y<=9 and Z<=9. No parameter is deleted or renamed, and no linter is disabled. Lean 4.19's existing unused-variable linter uses explicit parameter references in its information tree; the unchanged default tactic-local analysis policy was inspected from the tagged Core source. No compiler run is inferred from that inspection.

The public three_nongrowing proof inserts the closed equality `hfour : 4+1=5 := rfl`, then `simp only [hfour, Nat.add_zero]` at the fifteen obtained carry facts. This normalizes the same actual indices before omega: carry p (4+1) becomes carry p 5, and carry p (W-(4+1)) becomes carry p (W-5). It also removes the zero additions supplied to folded_step. The helper itself is unchanged.

## Resulting arithmetic interface

Writing X=x 4, Y=y 4, Z=z 4, r=carry x (W-5), s=carry y (W-5), t=carry z (W-5), the normalized backward facts are
`0=(X+r)/10`, `0=(Y+s)/10`, and `0=(Z+t)/10`.
They provide the existing bounds X+r<=9, Y+s<=9 and Z+t<=9.

The normalized low facts identify the literal same carries:
`carry x 5=X/10`, `carry y 5=(Y+1)/10`, `carry z 5=Z/10`.
Thus the first and third low carries are zero. The unchanged emission equations then give
`Y=2X+r`,
`Z+10*(carry y 5)=2Y+1+s`,
and `2Z+t=2+9e`.
Those are exactly the existing fifth_scalar inputs. Its conclusion and the public conclusion are unchanged.

The original diagnostic displayed carry x (W-(4+1)) and carry x (W-5) as distinct arithmetic atoms, and similarly separated the literal fifth low carries. The repair addresses that syntax/interface mismatch before invoking the existing arithmetic proofs.

## Verification status and remaining scope

The author verifier executed 55 text, pin, inverse, signature, audit, diagnostic and original-partition checks with zero failures. This is SOURCE_ONLY_NATIVE_PENDING. Genuine incremental source/API review is assigned to R134; strict compilation, same-object replay and full2 imported audit still require the root-owned native process.

The theorem still gives conditional local constraints only. Original source35 caller attachment is not supplied here, and the growing-parent L>=5 guard remains explicit. No occurrence, exclusion or P196 resolution is claimed. No accepted NineOne compilation or replay is selected by this source repair.
