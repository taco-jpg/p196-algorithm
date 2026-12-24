# Independent source review: eleven-four sixth scalar

Status: SOURCE_ONLY_REVIEW_PASS. No native build, official checker replay, imported audit execution, or new finite enumeration was performed. This review leaves the original source 和 expanded audit unchanged.

## Frozen source identity

- Original commit: `13ade132a045860c5857149342d40e18a8dd7c89`.
- Source: `OuterElevenElevenFourSixthScalar.lean.txt`, Git blob `590ae773efcd3f0acbfb3153d9e99595c8e84a6a`, 1691 bytes, SHA256 `43a40f14ea612c13d47e538442615d39afca9cd57d4aaac09a7452bcb1fab2ca`.
- Expanded audit: `ImportedAuditScalar.lean.txt`, Git blob `0c15af816729a1dabeaef9c58397bd7cac851b3a`, 749 bytes, SHA256 `bf302a082a43f958ceae21d560e1d70f7f434b985d34874be060c6eec6c6f756`.
- Reviewed accepted definition: `ThirdData` in `P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn`, original accepted source at `e5c76cd0899fcf83427101fa0a9c1e90bcdfea79`, Git blob `cde10ab13769b30d8fb86d703be5d52df7709b2c`.

## Exact public claim

```lean
P196.Actual196NongrowthAdjacency.OuterElevenElevenFourSixthScalar.sixth_bounds
  (x y v w hn kn jn : Nat)
  (hd : ThirdData 4 9 9 0 1 0 x y v w hn kn jn)
  (hne : w ≠ 18) :
  5 ≤ x ∧ x ≤ 7
```

All seven variables are retained. The result is a conditional scalar projection, without a physical history or actual196 membership claim.

## Expanded audit comparison

The accepted definition has six bounds followed by six alternating high-carry 和 emission equations. Substitution of `a=4,b=9,c=9,h=0,k=1,j=0` makes all three literal preceding quotients `a/10,b/10,c/10` zero. The audit spells out exactly:

```lean
x ≤ 18 ∧ y ≤ 18 ∧ v ≤ 18 ∧ hn ≤ 1 ∧ kn ≤ 1 ∧ jn ≤ 1 ∧
0 = (x + hn) / 10 ∧ y = x % 10 + (x + hn) % 10 ∧
1 = (y + kn) / 10 ∧ v = y % 10 + (y + kn) % 10 ∧
0 = (v + jn) / 10 ∧ w = v % 10 + (v + jn) % 10
```

The audit retains the separate premise `w ≠ 18`, the complete conclusion, all seven variables, 和 the exact public endpoint. The literal quotient reductions needed for the audit's `hd` argument 和 the proof's three `change` commands are definitional natural-number reductions.

## Arithmetic review

From `(x+hn)/10=0`, obtain `x+hn≤9`; hence both first-stage residues equal their inputs 和 `y=2*x+hn`. From `(y+kn)/10=1` with `kn≤1`, obtain `y≥9`. The last zero high carry gives `v+jn≤9`, hence `v≤9`.

If `y=9`, the middle high carry forces `kn=1`. The second emission then gives `v=9`; the last zero high carry forces `jn=0`; the last emission gives `w=18`, contradicting the explicit premise.

Otherwise `10≤y≤18`. Consequently `y%10=y-10` 和 `(y+kn)%10=y+kn-10`, since `kn≤1`. Thus `v=2*y+kn-20`. Its upper bound `v≤9` implies `y≤14`. Combining `10≤2*x+hn≤14` with `hn≤1` yields `5≤x≤7`.

These are precisely the proof's two branches 和 final obligations. All divisions 和 remainders have the positive constant divisor ten; after the stated rewrites, the final obligations are linear natural-number arithmetic. No assumption about an omitted high bit or a different row is needed.

## Syntax 和 scope review

The source imports only the accepted ThirdColumn module, uses its existing `ThirdData` definition, declares every variable under `autoImplicit false`, 和 uses the established Std tactics `rcases`, `change`, `rw`, `by_cases`, 和 `omega`. No `by_contra`, proof placeholder, custom axiom, native decision procedure, or extra endpoint was introduced.

No concrete syntax or specification defect was found. Compiler success is not asserted by this source review. The separate physical proof must still bind the same actual sixth-row data, low carries `000`, reflected high carries `010`, 和 the actual `w≠18` future obstruction. The excluded general envelope model is not a dependency of this scalar proof 和 was not validated here.
