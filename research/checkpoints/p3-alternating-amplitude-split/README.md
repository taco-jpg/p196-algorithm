# Alternating amplitude mosaic to complementary stock split

**Verified finite conversion, not a Lychrel existence proof.**

For all independently chosen natural parameters `u,w,v`, put

```
A = [10,8,9], B = [12,6,9],
U = [18,9,0], V = [0,9,18].
```

The source ordinary folded word is

```
[15,11] · A^(u+10) · (BA)^(w+2) · B · A^(v+10), center = 10.
```

Eleven original physical clocks G,F,G,F,F,G,F,G,F,F,F (four genuine growths) give the destination

```
[11,10,10,0,1,15,11,7]
 · U^(u+7) · [17,18,18,18,18,17]
 · V^(2w+4) · [1,0,0,0,0,1]
 · U^(v+7) · [16,10,9,4,17], center = 14.
```

Here `U` and `V` are exact reflected complementary three-column bodies. The two finite guards are also complementary. Thus arbitrary alternating amplitude tile material becomes a macroscopic complement stock, with independent outer reserves and a true odd terminal.

The eleven `CompleteStep` endpoints use original physical carries, a true center, and independently repeatable loops of lengths 3, 6, 3 at the explicit cuts. `safe_row` gives a raw high nonexceptional coefficient at every actual row 0–11, for every choice of all three exponents. The source and target closed formulas are proved for all exponents.

## Verification

- Source Git blob `b9461d0cbaf0782e3c4a28b668ffbab40f24b9d0`.
- Native Lean 4.19.0 warnings-as-errors PASS14; independent root strict replay and official lean4checker v4.19.0 exit 0. Eleven steps use only `propext`; source shape, target shape, and safe row use `propext, Quot.sound`.
- Existing imported module `SingletonRelay` is [here](../centered-stock-relay/SingletonRelay.lean), blob `094db366945652bf40a87d6d6115d0d86435de61`. Its exact original `MultiwallRechargeEndpoints` and `MultiwallCutMacro` providers are bound in the existing [dependency/replay manifest](../multiwall-variable-recharge/manifest.json), blobs `75932ab0c391ae32e8d3db6969a8e54d49e7dc61` and `68c422c70fd640346ec6eb57060d3cf16dd856ec`. No semantic definitions are changed.
- Receipt `receipt.json` includes the full raw rows, actual numerical witness, original port walks, repeat cuts, and exact local pair contact data.

The guards initially act as complementary virtual reflection centers. Their independent trajectories have the same movement, but their collars can expand and eventual contact is not yet proved regenerative. This checkpoint does not establish a finite-seed infinite-safe trajectory.
