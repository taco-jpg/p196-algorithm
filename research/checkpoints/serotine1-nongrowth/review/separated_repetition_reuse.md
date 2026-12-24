# Existing separated repetition source reuse

The bounded lookup located exact accepted concatenation/reversal, fixed-carry repetition, canonical digit, 和 palindrome-iff building blocks. It did not locate an existing theorem combining reverse10(x*F)=reverse10(x)*F, finite-prefix orbit replication, 和 palindrome iff for arbitrary separated copies.

## Acceptance binding

Recorded receipt: `/workspace/scratch/07e75ec900ea/p196/docs/audit/active_full_92af_verification.json`. Source commit `92af573a93dc23479019fd189ca711318fb086a1`; status `passed`, full mode, Lean4.19.0; build return code0, kernel replay passed with incomplete count0, axiom audit passed. Every source below matches its recorded SHA256 和 has an accepted module key. Historical accepted unchanged modules are included in that receipt; no gate was rerun.

Receipt SHA256: `8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d`.

`PaperX07Rigidity.reverse_blocks` 和 `PaperX07Rigidity.ordinary_reverse_three_blocks` explicitly record only `propext` 和 `Quot.sound`. The broader allowed set also contains `Classical.choice`.

## Numeric block reversal — closest direct reuse

Source: `/workspace/scratch/07e75ec900ea/p196/lean/P196/PaperX07Rigidity/Padded.lean`

SHA256: `3ba44cc4a1b5f051a4467c53050e5b3595b6c07345c17093985f547d787d887f`.

Original Lychrel196.reverse10 numeric block concatenation; bounded padded reversal handles zero blocks. No arbitrary repetition-factor or orbit theorem is stated here.

```lean
theorem reverse_blocks (m n a b : Nat) (ha : a < 10 ^ m) (hb : b < 10 ^ n) :
    paddedReverse (m + n) (a + 10 ^ m * b) =
      paddedReverse n b + 10 ^ n * paddedReverse m a
```

```lean
theorem reverse_low_zeros (z n x : Nat) (hx : x < 10 ^ n) :
    paddedReverse (z + n) (10 ^ z * x) = paddedReverse n x
```

```lean
theorem reverse_high_zeros (n z x : Nat) (hx : x < 10 ^ n) :
    paddedReverse (n + z) x = 10 ^ z * paddedReverse n x
```

```lean
theorem reverse_canonical (n x : Nat) (hn : 0 < n)
    (hlo : 10 ^ (n - 1) ≤ x) (hhi : x < 10 ^ n) :
    reverse10 x = paddedReverse n x
```

```lean
theorem ordinary_reverse_three_blocks (m n k a b c : Nat)
    (ha : a < 10 ^ m) (hb : b < 10 ^ n) (hc : c < 10 ^ k)
    (hk : 0 < k) (hcl : 10 ^ (k - 1) ≤ c) :
    reverse10 (a + 10 ^ m * (b + 10 ^ n * c)) =
      paddedReverse k c + 10 ^ k * (paddedReverse n b + 10 ^ n * paddedReverse m a)
```

```lean
theorem reverse_involution (n x : Nat) (hx : x < 10 ^ n) :
    paddedReverse n (paddedReverse n x) = x
```

## Existing word-level reuse

### `P196.DigitSumElevenClassification.BlockArithmetic`

Source: `/workspace/scratch/07e75ec900ea/p196/lean/P196/DigitSumElevenClassification/BlockArithmetic.lean`

SHA256: `1fd530accbaabdaa53174c4c7eb7a3c82157e12fadc6ccb5806a52d5ee9b4d5a`.

Three arbitrary digit blocks with equal zero gaps. step_gapWord assumes the actual addition identity; palindrome_gapWord is one direction only.

```lean
def gapWord (g : Nat) (lo mid hi : List Nat) : List Nat
```

```lean
theorem evalL_gapWord (g : Nat) (lo mid hi : List Nat) :
    Agent109.evalL (gapWord g lo mid hi) =
      Agent109.evalL lo +
        (10 ^ lo.length * Agent109.evalL mid) * 10 ^ g +
        (10 ^ (lo.length + mid.length) * Agent109.evalL hi) * 10 ^ (g + g)
```

```lean
theorem reverse_gapWord (g : Nat) (lo mid hi : List Nat) :
    (gapWord g lo mid hi).reverse = gapWord g hi.reverse mid.reverse lo.reverse
```

```lean
theorem canon_gapWord (g : Nat) (lo mid hi : List Nat)
    (hl : ∀ x ∈ lo, x < 10) (hm : ∀ x ∈ mid, x < 10)
    (hh : Agent109.Canon hi) (hne : hi ≠ []) :
    Agent109.Canon (gapWord g lo mid hi)
```

```lean
theorem reverse10_evalL_gapWord (g : Nat) (lo mid hi : List Nat)
    (hc : Agent109.Canon (gapWord g lo mid hi)) :
    reverse10 (Agent109.evalL (gapWord g lo mid hi)) =
      Agent109.evalL (gapWord g hi.reverse mid.reverse lo.reverse)
```

```lean
theorem step_gapWord (g : Nat) (lo mid hi lo' mid' hi' : List Nat)
    (hc : Agent109.Canon (gapWord g lo mid hi))
    (hv : Agent109.evalL (gapWord g lo mid hi) +
      Agent109.evalL (gapWord g hi.reverse mid.reverse lo.reverse) =
      Agent109.evalL (gapWord g lo' mid' hi')) :
    step (Agent109.evalL (gapWord g lo mid hi)) =
      Agent109.evalL (gapWord g lo' mid' hi')
```

```lean
theorem palindrome_gapWord (g : Nat) (lo mid hi : List Nat)
    (hc : Agent109.Canon (gapWord g lo mid hi))
    (hs : (gapWord g lo mid hi).reverse = gapWord g lo mid hi) :
    Palindrome (Agent109.evalL (gapWord g lo mid hi))
```

### `P196.LatticeBand.Band`

Source: `/workspace/scratch/07e75ec900ea/p196/lean/P196/LatticeBand/Band.lean`

SHA256: `acc3b2e85ea35d6ee18f11f3e396a0219f635f54bf9b1e73309c149770f53730`.

Generic list repetition/reversal. No equality with a decimal geometric-sum factor is stated here.

```lean
def rp (W : List Nat) : Nat → List Nat
  | 0 => []
  | q + 1 => W ++ rp W q
```

```lean
theorem length_rp (W : List Nat) : ∀ q, (rp W q).length = W.length * q
  | 0 => by simp
  | q + 1 => by
      simp only [rp_succ, List.length_append, length_rp W q]
      rw [Nat.mul_succ]; omega

theorem rp_succ' (W : List Nat) : ∀ q, rp W (q + 1) = rp W q ++ W
  | 0 => by simp
  | q + 1 => by
      have ih
```

```lean
theorem reverse_rp (W : List Nat) : ∀ q, (rp W q).reverse = rp W.reverse q
  | 0 => rfl
  | q + 1 => by
      rw [rp_succ', List.reverse_append, reverse_rp W q, rp_succ]

theorem getElem_rp (W : List Nat) (hW : W ≠ []) :
    ∀ (q i : Nat) (h : i < (rp W q).length), (rp W q)[i] = W[i % W.length]'(
      Nat.mod_lt _ (List.length_pos_iff.mpr hW))
  | 0, i, h => by simp at h
  | q + 1, i, h => by
      have hm : 0 < W.length
```

### `P196.LatticeBand.Digits`

Source: `/workspace/scratch/07e75ec900ea/p196/lean/P196/LatticeBand/Digits.lean`

SHA256: `58ba266c07832249cad7b2c06862b6beb2d556cbecb03aa7d4748a3849d3071a`.

Generic normalization of repeated blocks at a fixed terminal carry, or with one transient first copy. The required fixed carry hypotheses remain explicit.

```lean
theorem norm_rp_fix {b : Nat} {W : List Nat} {cs : Nat} (hfix : (norm b W cs).2 = cs) :
    ∀ q, norm b (rp W q) cs = (rp (norm b W cs).1 q, cs)
  | 0 => rfl
  | q + 1 => by
      rw [rp_succ, norm_append, hfix, norm_rp_fix hfix q, rp_succ]

/-- An absorbing run swallows its incoming carry (only the first copy sees it). -/
theorem norm_rp_absorb {b : Nat} {W : List Nat} {cs e : Nat} (he : (norm b W e).2 = cs)
    (hfix : (norm b W cs).2 = cs) (q : Nat) :
    norm b (rp W (q + 1)) e = ((norm b W e).1 ++ rp (norm b W cs).1 q, cs)
```

```lean
theorem norm_rp_absorb {b : Nat} {W : List Nat} {cs e : Nat} (he : (norm b W e).2 = cs)
    (hfix : (norm b W cs).2 = cs) (q : Nat) :
    norm b (rp W (q + 1)) e = ((norm b W e).1 ++ rp (norm b W cs).1 q, cs)
```

### `P196.Foundations.Agent1RepeatedBlock`

Source: `/workspace/scratch/07e75ec900ea/p196/lean/P196/Foundations/Agent1RepeatedBlock.lean`

SHA256: `a962ec896a3e3982a24733bff761ae9a3ef466a40d807db4af885ba1538db8b1`.

Original Agent8 decimal normalizer: exact repeated coefficient blocks, retaining the first-copy transient 和 terminal carry. This is one normalization, not a numeric orbit replication theorem.

```lean
def pow (w : Word) : Nat → Word
  | 0 => []
  | k + 1 => w ++ pow w k
```

```lean
theorem terminalCarry_pow_succ (w : Word) (e k : Nat)
    (hw : Bounded w 18) (he : e ≤ 1) :
    terminalCarry (pow w (k + 1)) e = terminalCarry w e
```

```lean
theorem fixedDigits_pow_succ (w : Word) (e k : Nat)
    (hw : Bounded w 18) (he : e ≤ 1) :
    fixedDigits (pow w (k + 1)) e =
      fixedDigits w e ++ pow (fixedDigits w (terminalCarry w e)) k
```

```lean
theorem normalize_pow_succ (w : Word) (e k : Nat)
    (hw : Bounded w 18) (he : e ≤ 1) :
    normalize (pow w (k + 1)) e =
      fixedDigits w e ++ pow (fixedDigits w (terminalCarry w e)) k ++
        (if terminalCarry w e = 0 then [] else [terminalCarry w e])
```

### `P196.Foundations.Agent1RepeatedBlockContext`

Source: `/workspace/scratch/07e75ec900ea/p196/lean/P196/Foundations/Agent1RepeatedBlockContext.lean`

SHA256: `62ba7140558a080351d4b581367c5209e454fac1867c2a025f30af63cb6bdf09`.

Original decimal normalizer with prefix/repeated block/suffix. Bounded coefficient blocks 和 bit input carry are explicit.

```lean
theorem normalize_context (B w H : Word) (e k : Nat)
    (hB : Bounded B 18) (hw : Bounded w 18) (he : e ≤ 1) :
    normalize (B ++ pow w (k+1) ++ H) e =
      fixedDigits B e ++ fixedDigits w (terminalCarry B e) ++
      pow (fixedDigits w (terminalCarry w (terminalCarry B e))) k ++
      normalize H (terminalCarry w (terminalCarry B e))
```

```lean
theorem terminalCarry_context (B w H : Word) (e k : Nat)
    (hB : Bounded B 18) (hw : Bounded w 18) (he : e ≤ 1) :
    terminalCarry (B ++ pow w (k+1) ++ H) e =
      terminalCarry (B ++ w ++ H) e
```

### `P196.Agent2SaturatedProfile.TemplateStep`

Source: `/workspace/scratch/07e75ec900ea/p196/lean/P196/Agent2SaturatedProfile/TemplateStep.lean`

SHA256: `76ad132fec23f9da8733f72a6baf22c3dbfe68d402a8165766bd8d163549d2ed`.

Existing digit-word evaluation/reversal 和 exact palindrome iff. Canonical word hypotheses are explicit at digits_evalL; these are Agent109 semantics.

```lean
theorem evalL_append (a b : Word) :
    evalL (a ++ b) = evalL a + 10 ^ a.length * evalL b
```

```lean
theorem digits_evalL (D : Word) (h : Canon D) : digits (evalL D) = D
```

```lean
theorem reverse10_eq (n : Nat) : reverse10 n = evalL (digits n).reverse
```

```lean
theorem palindrome_iff (m : Nat) : Palindrome m ↔ (digits m).reverse = digits m
```

### `P196.Agent101ProtectedFamily.Compat`

Source: `/workspace/scratch/07e75ec900ea/p196/lean/P196/Agent101ProtectedFamily/Compat.lean`

SHA256: `faafdfba95aa7a6ac7affd692cac204157536f07444320bae1236d9be4d35310`.

Existing bridges from the original Lychrel196 definitions to Agent109 definitions.

```lean
theorem reverse10_eq (n : Nat) : Lychrel196.reverse10 n = Agent109.reverse10 n
```

```lean
theorem step_eq (n : Nat) : Lychrel196.step n = Agent109.step n
```

```lean
theorem palindrome_eq (n : Nat) : Lychrel196.Palindrome n ↔ Agent109.Palindrome n
```

```lean
theorem orbit_eq (n k : Nat) : Lychrel196.orbit n k = Agent109.orbit n k
```

## Scope boundary

Source/report lookup only. No new theorem, mathematical census, compiler run, replay, or external publication. Researcher11 retains the numeric repeated-control investigation.

Proposal supplied by parent; this audit does not verify its trajectory, residues, first-hit time, or replication claim.

The four initially checked objects (Padded, BlockArithmetic, LatticeBand.Band, Compat) are absent in the shared publication_common_repair attempt5 object directory. Historical acceptance is source-bound in the receipt above; local object availability is a separate matter.

The file records reusable existing statements. It does not supply the proposed eleven-copy multiplication, cross-block carry, first-hit preservation, or mod99 result. These remain in researcher11’s assigned investigation.
