# Original43 C-prefix exclusion

Status: PENDING CANONICAL VERIFICATION.

The complete candidate is [Terminal43FourteenFifteenCut.lean.txt](Terminal43FourteenFifteenCut.lean.txt). Its only public endpoint is:

```lean
caps_phase43_fourteen_fifteen_excluded
  (width : Nat) (rows : List (List Nat))
  (hc : capsB width rows = true)
  (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) :
  (rows.getD (b + 43) []).take 4 ≠ [11,12,14,15]
```

The statement has no B14, fifth-coordinate, chosen inlet, or mask premise. Existing cap necessity supplies width at least4. It uses the same actual rows40,41,42,43 at each of the three independent offsets.

## First classify the actual42 predecessor

Write its actual four-prefix as [4,a,z,d], with its actual suffix carry c. The accepted physical-prefix projection gives the original42 stationary edge to [11,12,14,15]. The target second coefficient12 forces a=8 or17. The target third coefficient14 forces z=6 or15. When z=15, the target fourth coefficient15 forces d=18.

These are symbolic digit/carry deductions. All four source coefficients are bounded by18 and the actual inlet by1 through the partial-edge guards. No new prefix table is generated.

## Remove second17 using original40

If actual42 second is17, the same actual41 edge has head2 and target head4. Its first two output equations force actual41 second8. The original moving40 edge to that same actual41 prefix then forces actual40 second0 and actual40 third at least8.

The separately reviewed Terminal40ZeroThird endpoint bounds that same actual40 third by7 under its original caps premise and actual second0. The contradiction removes the entire second17 branch. Its earlier38/39 proof is imported, not repeated.

## Remove third6 by the existing new exclusion

With actual42 second8, its third6 case is exactly actual42.take3=[4,8,6]. Terminal42EightSixCut excludes this under the same original caps premise. That imported proof uses the accepted moving-nine-tail obstruction at original40 depth4. No second copy of that inverse or tail induction appears here.

## Close the remaining branch at original41

Only actual42.take4=[4,8,15,18] remains. Project the same original41 edge with four source and four target coefficients, writing its source as [2,a,z,x] and retaining its actual depth4 inlet c.

The target head4 fixes the first inward quotient to0. Target second8 then forces a=4 and the next quotient0. Target third15 forces z=7 and the internal quotient (x+c)/10=1. The low carry into x is0. Therefore the target fourth is x%10+(x+c)%10. With x≤18, c≤1 and that same quotient1, this value is at most17. It cannot equal the actual target18.

Using one actual four-prefix edge keeps the internal quotient linked to its actual depth4 inlet; no separately selected depth3 bit or extra carry-transport hypothesis is needed. This also avoids a longer fourth-coordinate inversion of original40.

## Dependencies and status

The two imported mathematical continuations, Terminal40ZeroThird and Terminal42EightSixCut, have source-only independent reviews and remain pending canonical verification. HeadDomains, PrefixWindowCaps and WidthFour are existing accepted foundations. [MANIFEST.json](MANIFEST.json) binds the exact source and dependency pins.

The packet consists of one module and one registered endpoint. [REGISTRY.preview.json](REGISTRY.preview.json) is a future registry fragment; [REPORT.md](REPORT.md) describes its formal scope. No compiler, official replay, census, solver, or ref mutation occurred. Frozen23, later31 and checkpoint22 are unchanged. This candidate removes one actual original43 prefix; it makes no whole B14 realization or global P196 decision claim.
