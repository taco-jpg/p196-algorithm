# Six alternating carry sums on the ordinary 196 orbit

**Lean checked. P196 remains undecided.** These independent modules are outside the active build and are ready for review. All paths in the verification record are relative to the isolated compiler directory. Use the exact source and object hashes in [the manifest](evidence/manifest.json).

## Scope

For six consecutive input rows, let W(i) be the canonical decimal width and K(i) the integer c₁ − c₂ + c₃ − … of all outgoing carries from the units end. Include the final carry even on growth. Use two integers O and E initialized to zero. On each row replace O by twice its old value for odd W and by zero for even W. Replace E by twice its old value for even W and by zero for odd W. Then subtract 11 K from **each**.

* [Alternating121](Alternating121.lean.in) proves the exact signed carry balance and ordinary reflection law modulo 121. For 11 dividing n and A the alternating sum of its digits, step n is congruent to 2 A for odd width and 2(n − A) for even width.
* [CarryMemory](CarryMemory.lean.in) proves that every such six-row window includes both width parities. Each register has therefore discarded its initial value. For any starting integer divisible by 11 admitting this window, O gives the **exact** final alternating digit sum and O − E gives the ordinary final integer modulo 121. Only the six width parities and carry sums enter the two recursions.
* `Canonical121.actual196_window` supplies a window at every orbit time. `Canonical121.actual196_memory` applies to **every** observation starting at s ≥ 3 and every canonical representation at time s + 6. It uses 11 dividing the third iterate and preservation under ordinary addition. There is no palindrome or fixed-width assumption.

The recurrences use only six scalar measurements, without reconstructing full words. No density estimate, claim of minimal window length, or global exclusion is made.

## Verification

Base commit `24312e308a8bac32b6d3105f1531c98e688690c3`. Shared matching objects for the two imports and their dependencies were read only. With Lean 4.19.0, prepare the pinned imports in the base tree via `cd lean && lake build P196.Foundations.LychrelDigitSums P196.PaperMod11.Words` if they are unavailable. In a separate directory put each `.lean.in` file under its name without the final `.in`. Place the checker pinned in the manifest on PATH. Use the current directory and that base build directory as LEAN_PATH. Run the following with LEAN_NUM_THREADS=1.

```sh
for module in Alternating121 CarryMemory
do
  lean -DwarningAsError=true -DElab.async=false -j1 -o "$module.olean" "$module.lean"
  lean4checker "$module"
  lean -DwarningAsError=true -DElab.async=false -j1 "${module}Audit.lean"
done
```

The [first log](evidence/Alternating121.log) and [second log](evidence/CarryMemory.log) record actual commands, timings, identities, exits and all imported axiom outputs. Both checked on the first proof attempt. All 16 public theorems have only the standard axioms listed in the manifest. Original replayed objects are preserved as Base64-encoded gzip files under evidence. Decode with `base64 -d < file.olean.gz.b64 | gzip -dc > file.olean` and verify the resulting hash before reuse.

