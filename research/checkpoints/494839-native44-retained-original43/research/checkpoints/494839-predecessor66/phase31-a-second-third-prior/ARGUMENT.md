# Original A2 third-prior earlier histories

Status: complete Lean source; independent review pending; compilation, canonical SAME-object replay and imported endpoint audit have not run. P196 remains undecided.

## Exact premises

The generic endpoint assumes original caps, one original independent offset b in {0,80,160}, actual23.take7=[16,11,8,10,9,12,9], and actual21.take5=[9,5,17,11,12]. The A2 wrapper obtains its23 premise from source07a734 under the existing actual31/27A/25A2 premises. The selected21 premise is explicit in the wrapper; this is one of three earlier A2 branches.

## Earlier sixth coordinates

Reviewed sourceec07 selects actual22.take5=[18,11,15,4,5] and actualH21(5)=0. The other two ec07 alternatives have21 third13, contradicting the supplied actual21 third17.

Shared source7f8be with V=12 yields actual20.take6=[12,15,9,7,13,8] with H20(5)=0, or the same prefix with sixth17 and H20(5)=1. H20(4)=1 is common. Its V=13 arm is impossible here.

Actual22 depth6 and target23 sixth12 give22 sixth7 or16. Actual21 depth6, using the same H21(5)=0, pairs these as (22six7,21six3,H21(6)=0) or (22six16,21six7,H21(6)=1).

Actual20 depth7 forces20six17,20seven9,H20(7)=0 and21six7. Thus22six16 and H21(6)=1. The actual high recurrence gives H20(6)=0; H20(5)=1 remains bound to the shared producer. No carry is independently selected.

## Seventh and eighth coordinates

Width7 follows directly from the actual23 seven-prefix and its original physical row length. Width7 equality would make actual20 seventh9 the scalar tail, but the three original offsets give scalar20 values14,2,8. Hence width>=8 without an extra premise.

Actual22 depth7 and target23 seventh9 give (22seven2,H22(6)=0) or (22seven11,H22(6)=1). Actual21 depth7 and actualH21(6)=1 pair these with (21seven11,H21(7)=0) or (21seven15,H21(7)=1).

Actual20 depth8 and actualH20(7)=0 then force20eighth1 or5, paired with21seven11 or15. All source/target coefficients and depth carries come from the same original rows.

## Final two profiles

Common: width>=8; H20(4)=H20(5)=1; H20(6)=H20(7)=0; H21(5)=0; H21(6)=1.

1. Q20.take8=[12,15,9,7,13,17,9,1], Q21.take7=[9,5,17,11,12,7,11], Q22.take7=[18,11,15,4,5,16,2], H21(7)=H22(6)=0.
2. Q20.take8=[12,15,9,7,13,17,9,5], Q21.take7=[9,5,17,11,12,7,15], Q22.take7=[18,11,15,4,5,16,11], H21(7)=H22(6)=1.

H20(8) and H22(7) remain unspecified. The original20 seventh9 does not trigger the regular moving-nine exclusion because its targetH21(6)=1. Neither final branch is excluded by this packet.

## Lean construction

Six complete structural helpers are exact source07a734 copies. Six scalar lemmas from checkpointd34a45 are unchanged. One generalized getD-from-take helper and one pure finite logical join are new. The generic actual20–23 adapter and the A2 composition endpoint are complete. The original caps, rows, carries, offsets and239-to-0 boundary are unchanged.

Remaining work: independent source review, native Lean4.19 compilation, canonical replay of the same compiled objects, endpoint audits, and further mathematical exclusion or strengthening of the two surviving branches. Earlier incomplete scalar/argument artifacts remain preserved.
