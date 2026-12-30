# Twelfth coefficient 3 under the original guarded LOW/N12 contract

Status: SOURCE_MATH_API_PEER_PASS_NOT_INVOKED; native verification pending.

## Exact claim

The new public endpoint preserves the original LOW/N12 hypotheses, including width at least 11, the same actual rows, base offset in {0,80,160}, the phase27 seventh-coefficient exclusion, 和 the phase36 fifth-coefficient equality. It concludes that the twelfth coefficient of the original phase20 row is not 3.

```lean
theorem caps_phase20_low_twelve_twelfth_not_three
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160) (hw11 : 11 ≤ width)
    (h20 : (rows.getD (b+20) []).take 4 = [12,15,9,3])
    (hA : (rows.getD (b+20) []).getD 4 0 = 3)
    (hB : (rows.getD (b+20) []).getD 5 0 = 5 ∨
      (rows.getD (b+20) []).getD 5 0 = 14)
    (hC : (rows.getD (b+20) []).getD 6 0 = 2 ∨
      (rows.getD (b+20) []).getD 6 0 = 11)
    (hD : (rows.getD (b+20) []).getD 7 0 = 7 ∨
      (rows.getD (b+20) []).getD 7 0 = 16)
    (h18 : (rows.getD (b+18) []).take 4 = [1,15,12,8])
    (hN : (rows.getD (b+20) []).getD 8 0 = 15)
    (h21 : (rows.getD (b+21) []).getD 8 0 = 12)
    (h27 : (rows.getD (b+27) []).getD 6 0 ≠ 10)
    (h36 : (rows.getD (b+36) []).getD 4 0 = 15) :
    (rows.getD (b+20) []).getD 11 0 ≠ 3
```

## Width transport uses the original row

The retained FiveOneForced endpoint supplies the original phase21 pair (5,1). Its first component is the exact premise required by the official WidthTwelve endpoint 和 the retained FiveBackward endpoint. Their conclusions supply width at least 12 和 the full actual phase20 eleven-prefix [12,15,9,3,3,14,2,16,15,15,9].

Assume the original twelfth coefficient equals 3. If width were exactly 12, the accepted scalar-tail theorem would identify that very coefficient with scalar(b+20). The three permitted base offsets give scalar values 14, 2, 和 8; each differs from 3. Therefore width is at least 13 inside this contrary case. The public theorem adds no width13 premise.

## Exact saved finite states

The source generator serializes the original retained diagnostic 11fd1bc9ae0372eba83f851ac36927b2179151a5. It does not call a transition model. The phase20 seed consists of the fixed twelve-prefix followed by each value 0 through 18. The 16 complete source lists at phases20 through35 contain 2,111 rows. Their crop lengths are 13; twelve at21 through24; eleven at25 through28; ten at29 through32; nine at33 through35.

The original phase36 diagnostic retains all 740 head-valid rows, whose fifth coefficients are 0, 9, or 13. These original rows remain verbatim in original/Z3_EXTENDED_OBSTRUCTION.json. The final finite tree is empty only under the explicit phase36 guard requiring fifth coefficient15. The final certificate therefore proves an implication with that guard, rather than treating the head-valid list itself as empty.

There are 271 contiguous pieces of at most eight saved rows, spread across 16 phase modules. Each piece states the complete treeStepClaim for both finite inward carries. The source uses unfold treeStepClaim followed by decide +kernel; no certificate has been invoked. Each phase aggregate joins the complete literal partition with the unchanged List.all_append identity.

## Actual forward transport

The generic endpoint caps_phase20_three_prefix_impossible starts with the actual phase20 twelve-prefix 和 width at least13. It takes the thirteenth coefficient from that same row. The accepted actual partial-edge API gives its bound in Fin19; the boundary carry is the actual norm of the omitted suffix, not a freely chosen substitute.

At each of the 16 stages, caps_tree_forward_mem supplies the actual edge. The source uses the exact crop length, the same rows, the same base offset, 和 the actual successor row. The head guard is supplied by caps_head_domain at the actual base-adjusted phase. The two exceptional guards are transported from the original phase27 index6 和 phase36 index4 hypotheses using a crop lemma with an explicit bound on the crop length. Membership in the empty final tree yields the contradiction.

## Source dependencies 和 status

The packet pins 13 complete called APIs, 613 complete declaration types/bodies, 和 a source import graph of 190 modules (19 new,171 inherited). The private crop helper is referenced through the preserved retainedLowTenth% resolver, whose defining import is explicit. The graph includes no z8 source or uncompiled V5 Twelfth source.

The author performed 737 source-structure checks 和 108 comparisons of saved data records. Those checks neither evaluate transitions nor invoke Lean. All19 source files are remote with exact byte readback. No compiler result, object, observed axiom list, canonical replay, or ledger adoption exists for this packet. Independent full source/math/API/metadata review 976a3e234fa336216bfcd1763adaa1e78077a4cc 和 its complete comparison 891c9ff600e87992ab35a004cb4fd503cc8e5b57 passed. Their 1,740 checks bind all 19 sources, 613 declarations, 271 partitions, 13 imported APIs, 16 actual transports, 和 all 75 original packet files. A separately coordinated native run remains pending.
