# Actual carry at the physical phase79 boundary

## Result and exact scope

For any original `capsB width rows = true` and `b` equal to `0`, `80`, or `160`, the actual source row at `b+79` has head `8`, its actual successor at `(b+80)%240` has head `17`, and its actual omitted-suffix high carry at depth one equals `1`:

```
(norm ((rows.getD (b+79) []).drop 1).reverse (scalarCarry (b+79))).2 = 1
```

The new source `Terminal79ClosingCarry.lean.txt` contains three public endpoints: the joint head/carry statement, the explicit omitted-suffix statement, and the actual physical one-cell partial edge. It is source only and has not been compiled. No width threshold, N12 profile, phase36 premise, saved census membership, or periodic-row assumption is added. The original cap premise supplies positive width. In particular, the third physical edge is `239 -> 0`; it is not replaced by a fictitious row240 or an identification with row80.

## Reused proofs and the short carry argument

The accepted [HeadDomains source](https://github.com/taco-jpg/p196-algorithm/blob/f98a763728417ccc5f61fe36d665e9be778e3acd/lean/P196/W20ScalarT240/HeadDomains.lean) already obtains the two heads from the original cap, including its genuine closing edge. The accepted [OuterHead source](https://github.com/taco-jpg/p196-algorithm/blob/f98a763728417ccc5f61fe36d665e9be778e3acd/lean/P196/W20ScalarT240/OuterHead.lean) supplies the nonmoving head equation and the bound on the actual suffix carry. At all three physical offsets, `advance=0`, `clock=0`, and the low inlet is zero. If the actual high inlet is `c`, these existing facts give

```
17 = 8 % 10 + (8+c) % 10,     c <= 1.
```

The zero case contradicts this equality, so `c=1`. The definition of `headHigh` uses `src.tail`; a list case split identifies it exactly with `src.drop 1`. Finally, [PrefixPhysical.edge_partial_prefix](https://github.com/taco-jpg/p196-algorithm/blob/f98a763728417ccc5f61fe36d665e9be778e3acd/lean/P196/W20ScalarT240/PrefixPhysical.lean) is reused on the same actual modular edge. No primitive normalization or prefix theorem is reproved.

The source's private three-case port check is only a fixed definitional statement. No Lean evaluator, transition model, census, query, or original object was invoked during authoring. There is no new standalone finite enumeration of `[8] -> [17]`.

## What this does and does not exclude

The complete, previously reviewed phase65-to79 result has 45 saved live starting prefixes. The present saved-data projection reads those same witnesses: all 45 end at the single physical prefix `[8]`, and every recorded final edge at phase78 uses inward carry zero. Their outgoing phase79 carry was intentionally unspecified by that result.

The actual closing head equation now supplies carry one. At the one-cell level this is compatible with `[8] -> [17]`: the low digit is `8`, the high digit is `9`, and the high exit is zero. Consequently this one-cell closing constraint alone removes none of the 45 saved phase65 families. This is a statement about the retained projection, not about the existence of any complete cap or compatible unknown suffix. Further relations involving additional actual coefficients or carries can still be stronger.

The existing `CyclicPrefixPhysical.caps_cyclic_prefix_chain` already handles the true modular closing edge and can be reused instead of extending the unwrapped `s<=78` adapter. Its retained-depth premise is essential: from depth one, one phase79 edge has moving count zero, while a second edge crosses the moving phase80 (or160 or0) and consumes that sole retained cell. Thus the current depth-one endpoint does not provide a nonempty two-edge cyclic continuation premise.

## Why older row239 cuts are not an unconditional substitute

The existing [Row239Application](https://github.com/taco-jpg/p196-algorithm/blob/f98a763728417ccc5f61fe36d665e9be778e3acd/lean/P196/W20ScalarT240/Row239Application.lean) and [Row239Downstream](https://github.com/taco-jpg/p196-algorithm/blob/f98a763728417ccc5f61fe36d665e9be778e3acd/lean/P196/W20ScalarT240/Row239Downstream.lean) retain an explicit `DomainsFit rows` hypothesis. Their [finite source](https://github.com/taco-jpg/p196-algorithm/blob/f98a763728417ccc5f61fe36d665e9be778e3acd/lean/P196/W20ScalarT240/Row239JointCertificate.lean) fixes width23 and the complete frozen eight-field domain masks. The current width-at-least formulation and four-prefix result do not supply that exact-width frozen-domain hypothesis. Those accepted proofs are preserved and not rerun; their stronger premises are not silently imported.

## Coordination and status

The current [owned Issue505 comment](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8075880930) and the existing [cyclic-prefix direction](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8068470306) were inspected together with the [separate phase53 lane](https://github.com/taco-jpg/p196-algorithm/issues/505#issuecomment-8090518820). No new census or competing closing search was claimed. The exact selected comments are retained in `ISSUE505_SNAPSHOT.json`.

The new source depends only on eleven existing original modules. It does not depend on pending LateForward, the new terminal census certificates, the stronger79 continuation, or any newly acquired native object. The static author comparison and complete API packet do not constitute Lean verification or an independent peer review. Those remain pending.
