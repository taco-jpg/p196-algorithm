import P196.NeutralNineCap.EightBulkMass

/-! Bounded scalar obstruction for a proposed width-two completion.
No E8 boundary equation, crop value, physical return, or width bound is
derived here. Each physical application must use the SAME cap and its
two consecutive actual edges. The binary carries may vary with the row.
The expression (a + 22 - b) % 11 represents (a - b) mod 11 for a,b <= 18.
The charge c is arbitrary. Nine-residue coverage is an explicit hypothesis.
The accepted Mass/Period recurrence is not reproved.
-/
namespace NeutralNineCap.EightBulkWidthTwoScalarObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- The lower representative of the terminal coefficient fiber. -/
def terminalBase (y h : Nat) : Nat :=
  if y - h <= 9 then y - h else 9

/-- This includes both exceptional x=9 carry choices. -/
theorem terminal_fiber (y h x l : Nat)
    (hh : h <= 1) (hx : x <= 18) (hl : l <= 1)
    (he : y = (x + l) / 10 + (x + h) % 10) :
    terminalBase y h <= 9 ∧
      (x = terminalBase y h ∨ x = terminalBase y h + 9) := by
  constructor
  · unfold terminalBase
    split <;> omega
  · by_cases hs : x <= 8
    · have hq : (x + l) / 10 = 0 := by omega
      have hr : (x + h) % 10 = x + h := by omega
      have hd : y - h = x := by omega
      have hv : y - h <= 9 := by omega
      left
      unfold terminalBase
      rw [if_pos hv, hd]
    · by_cases heq : x = 9
      · subst x
        by_cases hh0 : h = 0
        · subst h
          have hy : y = 9 ∨ y = 10 := by omega
          left
          unfold terminalBase
          split <;> omega
        · have hh1 : h = 1 := by omega
          subst h
          have hy : y <= 1 := by omega
          have hd : y - 1 = 0 := by omega
          right
          unfold terminalBase
          simp [hd]
      · have hx10 : 10 <= x := by omega
        have hq : (x + l) / 10 = 1 := by omega
        have hq' : (x + h) / 10 = 1 := by omega
        have hr : (x + h) % 10 = x + h - 10 := by omega
        have hd : y - h = x - 9 := by omega
        have hv : y - h <= 9 := by omega
        right
        unfold terminalBase
        rw [if_pos hv, hd]
        omega

private theorem odd_regular_preimage (x b l h : Nat)
    (hb : b <= 18) (hl : l <= 1) (hh : h <= 1)
    (hodd : x = (b + l) % 10 + (b + h) % 10)
    (hne : b ≠ 9) :
    b = (x - h) / 2 ∨ b = (x - h) / 2 + 10 := by
  by_cases hs : b <= 8
  · omega
  · have ht : 10 <= b := by omega
    omega

private def fourB (v h i : Nat) : Nat :=
  if i = 0 then (v - h) / 2
  else if i = 1 then (v - h) / 2 + 10
  else if i = 2 then (v + 9 - h) / 2
  else (v + 9 - h) / 2 + 10

private theorem generic_b_code (v h x b l : Nat)
    (hv0 : 0 < v) (hv9 : v < 9)
    (hh : h <= 1) (hb : b <= 18) (hl : l <= 1)
    (hodd : x = (b + l) % 10 + (b + h) % 10)
    (hpair : x = v ∨ x = v + 9) :
    ∃ j : Nat, j < 4 ∧ b = fourB v h j := by
  have hne : b ≠ 9 := by
    intro he
    subst b
    omega
  have hp := odd_regular_preimage x b l h hb hl hh hodd hne
  cases hpair with
  | inl he =>
    rw [he] at hp
    cases hp with
    | inl hb0 => exact ⟨0, by decide, by simpa [fourB] using hb0⟩
    | inr hb1 => exact ⟨1, by decide, by simpa [fourB] using hb1⟩
  | inr he =>
    rw [he] at hp
    cases hp with
    | inl hb2 => exact ⟨2, by decide, by simpa [fourB] using hb2⟩
    | inr hb3 => exact ⟨3, by decide, by simpa [fourB] using hb3⟩

private theorem charge_digit (a b c : Nat)
    (ha : a <= 18) (hb : b <= 18)
    (hc : (a + 22 - b) % 11 = c) :
    ∃ t : Nat, t < 2 ∧ a = (b + c) % 11 + 11 * t := by
  have hp : a = (b + c) % 11 ∨ a = (b + c) % 11 + 11 := by
    omega
  cases hp with
  | inl h0 => exact ⟨0, by decide, by simpa using h0⟩
  | inr h1 => exact ⟨1, by decide, by simpa using h1⟩

private def genericMass (c v h i : Nat) : Nat :=
  let b := fourB v h (i / 2)
  ((b + c) % 11 + 11 * (i % 2) + b) % 9

private theorem generic_mass_code (c v h a b x l : Nat)
    (hv0 : 0 < v) (hv9 : v < 9)
    (hh : h <= 1) (ha : a <= 18) (hb : b <= 18) (hl : l <= 1)
    (hodd : x = (b + l) % 10 + (b + h) % 10)
    (hpair : x = v ∨ x = v + 9)
    (hc : (a + 22 - b) % 11 = c) :
    ∃ i : Nat, i < 8 ∧ (a + b) % 9 = genericMass c v h i := by
  obtain ⟨j, hj, hjb⟩ :=
    generic_b_code v h x b l hv0 hv9 hh hb hl hodd hpair
  obtain ⟨t, ht, hta⟩ := charge_digit a b c ha hb hc
  refine ⟨2 * j + t, by omega, ?_⟩
  have hd : (2 * j + t) / 2 = j := by omega
  have hm : (2 * j + t) % 2 = t := by omega
  simp only [genericMass, hd, hm]
  rw [← hjb, ← hta]


private theorem zero_pair_preimage (x b l h : Nat)
    (hb : b <= 18) (hl : l <= 1) (hh : h <= 1)
    (hodd : x = (b + l) % 10 + (b + h) % 10)
    (hpair : x = 0 ∨ x = 9) :
    b = 0 ∨ b = 4 ∨ b = 9 ∨ b = 10 ∨ b = 14 := by
  by_cases he : b = 9
  · omega
  · have hp := odd_regular_preimage x b l h hb hl hh hodd he
    omega

private theorem nine_pair_preimage (x b l h : Nat)
    (hb : b <= 18) (hl : l <= 1) (hh : h <= 1)
    (hodd : x = (b + l) % 10 + (b + h) % 10)
    (hpair : x = 9 ∨ x = 18) :
    b = 4 ∨ b = 8 ∨ b = 9 ∨ b = 14 ∨ b = 18 := by
  by_cases he : b = 9
  · omega
  · have hp := odd_regular_preimage x b l h hb hl hh hodd he
    omega

private def specialMass (c i : Nat) : Nat :=
  if i = 0 then c % 9
  else if i = 1 then (c + 2) % 9
  else if i = 2 then (c + 8) % 9
  else if i = 3 then
    if c <= 4 then (c + 1) % 9 else (c + 6) % 9
  else if i = 4 then c % 9
  else (c + 7) % 9

private theorem zero_ten_mass (a b c : Nat)
    (ha : a <= 18)
    (hc : (a + 22 - b) % 11 = c)
    (hb : b = 0 ∨ b = 10) :
    (a + b) % 9 = c % 9 ∨ (a + b) % 9 = (c + 2) % 9 := by
  cases hb with
  | inl hb0 =>
      subst b
      by_cases hs : a < 11
      · have he : a + 0 = c := by omega
        exact Or.inl (congrArg (fun n : Nat => n % 9) he)
      · have he : a + 0 = c + 11 := by omega
        right
        rw [he]
        simp [Nat.add_mod]
  | inr hb10 =>
      subst b
      by_cases hs : a < 10
      · have he : a + 10 = c + 9 := by omega
        left
        rw [he]
        simp [Nat.add_mod]
      · have he : a + 10 = c + 20 := by omega
        right
        rw [he]
        simp [Nat.add_mod]

private theorem four_fourteen_mass (a b c : Nat)
    (ha : a <= 18)
    (hc : (a + 22 - b) % 11 = c)
    (hb : b = 4 ∨ b = 14) :
    (a + b) % 9 = (c + 8) % 9 ∨
      (a + b) % 9 = (if c <= 4 then (c + 1) % 9 else (c + 6) % 9) := by
  cases hb with
  | inl hb4 =>
      subst b
      by_cases hs : a < 4
      · have he : a + 4 + 9 = c + 6 := by omega
        have hc4 : ¬c <= 4 := by omega
        right
        rw [if_neg hc4, ← he]
        simp [Nat.add_mod]
      · by_cases ht : a < 15
        · have he : a + 4 = c + 8 := by omega
          exact Or.inl (congrArg (fun n : Nat => n % 9) he)
        · have he : a + 4 = c + 19 := by omega
          have hc4 : c <= 4 := by omega
          right
          rw [if_pos hc4, he]
          simp [Nat.add_mod]
  | inr hb14 =>
      subst b
      by_cases hs : a < 3
      · have he : a + 14 = c + 6 := by omega
        have hc4 : ¬c <= 4 := by omega
        right
        rw [if_neg hc4, he]
      · by_cases ht : a < 14
        · have he : a + 14 = c + 17 := by omega
          left
          rw [he]
          simp [Nat.add_mod]
        · have he : a + 14 = c + 28 := by omega
          have hc4 : c <= 4 := by omega
          right
          rw [if_pos hc4, he]
          simp [Nat.add_mod]

private theorem nine_mass (a c : Nat)
    (ha : a <= 18) (hc : (a + 22 - 9) % 11 = c) :
    (a + 9) % 9 = c % 9 ∨ (a + 9) % 9 = (c + 7) % 9 := by
  by_cases hs : a < 9
  · have he : a + 9 = c + 7 := by omega
    exact Or.inr (congrArg (fun n : Nat => n % 9) he)
  · have he : a + 9 = c + 18 := by omega
    left
    rw [he]
    simp [Nat.add_mod]

private theorem special_zero_code (a b c : Nat)
    (ha : a <= 18)
    (hc : (a + 22 - b) % 11 = c)
    (hb : b = 0 ∨ b = 4 ∨ b = 9 ∨ b = 10 ∨ b = 14) :
    ∃ i : Nat, i < 6 ∧ (a + b) % 9 = specialMass c i := by
  by_cases h01 : b = 0 ∨ b = 10
  · have hm := zero_ten_mass a b c ha hc h01
    cases hm with
    | inl h0 => exact ⟨0, by decide, by simpa [specialMass] using h0⟩
    | inr h1 => exact ⟨1, by decide, by simpa [specialMass] using h1⟩
  · by_cases h9 : b = 9
    · subst b
      have hm := nine_mass a c ha hc
      cases hm with
      | inl h4 => exact ⟨4, by decide, by simpa [specialMass] using h4⟩
      | inr h5 => exact ⟨5, by decide, by simpa [specialMass] using h5⟩
    · have h23 : b = 4 ∨ b = 14 := by omega
      have hm := four_fourteen_mass a b c ha hc h23
      cases hm with
      | inl h2 => exact ⟨2, by decide, by simpa [specialMass] using h2⟩
      | inr h3 => exact ⟨3, by decide, by simpa [specialMass] using h3⟩

private def mirroredMass (c i : Nat) : Nat :=
  (9 - specialMass ((11 - c) % 11) i) % 9

private theorem special_nine_code (a b c : Nat)
    (ha : a <= 18) (hb : b <= 18)
    (hc : (a + 22 - b) % 11 = c)
    (hs : b = 4 ∨ b = 8 ∨ b = 9 ∨ b = 14 ∨ b = 18) :
    ∃ i : Nat, i < 6 ∧ (a + b) % 9 = mirroredMass c i := by
  let aa := 18 - a
  let bb := 18 - b
  let cc := (11 - c) % 11
  have haa : aa <= 18 := by dsimp only [aa]; omega
  have hcc : (aa + 22 - bb) % 11 = cc := by
    dsimp only [aa, bb, cc]
    omega
  have hbb : bb = 0 ∨ bb = 4 ∨ bb = 9 ∨ bb = 10 ∨ bb = 14 := by
    dsimp only [bb]
    omega
  obtain ⟨i, hi, hm⟩ := special_zero_code aa bb cc haa hcc hbb
  have hm9 : specialMass cc i < 9 := by
    rw [← hm]
    exact Nat.mod_lt _ (by decide)
  refine ⟨i, hi, ?_⟩
  change (a + b) % 9 = (9 - specialMass cc i) % 9
  dsimp only [aa, bb] at hm
  omega

/-- A code list of length eight. The two exceptional terminal fibers use
only six codes. Repetitions among these codes are allowed. -/
def massCode (c h y h2 i : Nat) : Nat :=
  if terminalBase y h2 = 0 then specialMass c i
  else if terminalBase y h2 = 9 then mirroredMass c i
  else genericMass c (terminalBase y h2) h i

/-- Two coupled scalar edges and a common alternating residue restrict
the row mass to eight codes. All binary carry hypotheses are explicit. -/
theorem two_edge_mass_codes (c y h h2 a b x l l2 : Nat)
    (hh : h <= 1) (hh2 : h2 <= 1)
    (ha : a <= 18) (hb : b <= 18) (hx : x <= 18)
    (hl : l <= 1) (hl2 : l2 <= 1)
    (hodd : x = (b + l) % 10 + (b + h) % 10)
    (hterm : y = (x + l2) / 10 + (x + h2) % 10)
    (hc : (a + 22 - b) % 11 = c) :
    ∃ i : Nat, i < 8 ∧ (a + b) % 9 = massCode c h y h2 i := by
  obtain ⟨hv, hp⟩ := terminal_fiber y h2 x l2 hh2 hx hl2 hterm
  by_cases hz : terminalBase y h2 = 0
  · have hpair : x = 0 ∨ x = 9 := by omega
    have hs := zero_pair_preimage x b l h hb hl hh hodd hpair
    obtain ⟨i, hi, hm⟩ := special_zero_code a b c ha hc hs
    exact ⟨i, by omega, by simpa only [massCode, if_pos hz] using hm⟩
  · by_cases hn : terminalBase y h2 = 9
    · have hpair : x = 9 ∨ x = 18 := by omega
      have hs := nine_pair_preimage x b l h hb hl hh hodd hpair
      obtain ⟨i, hi, hm⟩ := special_nine_code a b c ha hb hc hs
      exact ⟨i, by omega,
        by simpa only [massCode, if_neg hz, if_pos hn] using hm⟩
    · have hv0 : 0 < terminalBase y h2 := by omega
      have hv9 : terminalBase y h2 < 9 := by omega
      obtain ⟨i, hi, hm⟩ :=
        generic_mass_code c (terminalBase y h2) h a b x l
          hv0 hv9 hh ha hb hl hodd hp hc
      exact ⟨i, hi,
        by simpa only [massCode, if_neg hz, if_neg hn] using hm⟩

private theorem bounded_injective_le (n m : Nat) (f : Nat → Nat)
    (hb : ∀ i, i < m → f i < n)
    (hinj : ∀ i j, i < m → j < m → f i = f j → i = j) :
    m <= n := by
  induction n generalizing m f with
  | zero =>
      by_cases hm : m = 0
      · omega
      · have hf := hb 0 (by omega)
        omega
  | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
          let p := f 0
          let g : Nat → Nat := fun i =>
            if f (i + 1) < p then f (i + 1) else f (i + 1) - 1
          have hp : p < n + 1 := hb 0 (by omega)
          have hne : ∀ i, i < m → f (i + 1) ≠ p := by
            intro i hi he
            have hf : f (i + 1) = f 0 := by simpa only [p] using he
            have hz := hinj (i + 1) 0 (by omega) (by omega) hf
            omega
          have hgb : ∀ i, i < m → g i < n := by
            intro i hi
            have hfi := hb (i + 1) (by omega)
            have hni := hne i hi
            dsimp only [g]
            split <;> omega
          have hgi : ∀ i j, i < m → j < m → g i = g j → i = j := by
            intro i j hi hj he
            have hni := hne i hi
            have hnj := hne j hj
            have hf : f (i + 1) = f (j + 1) := by
              dsimp only [g] at he
              split at he <;> split at he <;> omega
            have hij := hinj (i + 1) (j + 1) (by omega) (by omega) hf
            omega
          have hm := ih m g hgb hgi
          omega

/-- Nine separately witnessed mass residues cannot satisfy the common
two-edge scalar constraints. This theorem asserts no physical boundary
or periodicity premise: those must be supplied by an actual application. -/
theorem nine_residue_family_impossible (c y h h2 : Nat)
    (hh : h <= 1) (hh2 : h2 <= 1)
    (a b x l l2 : Fin 9 → Nat)
    (ha : ∀ r, a r <= 18) (hb : ∀ r, b r <= 18)
    (hx : ∀ r, x r <= 18)
    (hl : ∀ r, l r <= 1) (hl2 : ∀ r, l2 r <= 1)
    (hodd : ∀ r, x r = (b r + l r) % 10 + (b r + h) % 10)
    (hterm : ∀ r, y = (x r + l2 r) / 10 + (x r + h2) % 10)
    (hc : ∀ r, (a r + 22 - b r) % 11 = c)
    (hmass : ∀ r, (a r + b r) % 9 = r.val) : False := by
  classical
  have hcodes : ∀ r : Fin 9, ∃ i : Nat, i < 8 ∧ massCode c h y h2 i = r.val := by
    intro r
    obtain ⟨i, hi, hm⟩ :=
      two_edge_mass_codes c y h h2 (a r) (b r) (x r) (l r) (l2 r)
        hh hh2 (ha r) (hb r) (hx r) (hl r) (hl2 r)
        (hodd r) (hterm r) (hc r)
    exact ⟨i, hi, hm.symm.trans (hmass r)⟩
  let f : Nat → Nat := fun r =>
    if hr : r < 9 then Classical.choose (hcodes ⟨r, hr⟩) else 0
  have hspec : ∀ r, r < 9 → f r < 8 ∧ massCode c h y h2 (f r) = r := by
    intro r hr
    have hs := Classical.choose_spec (hcodes ⟨r, hr⟩)
    simpa only [f, dif_pos hr] using hs
  have hbound : ∀ r, r < 9 → f r < 8 := by
    intro r hr
    exact (hspec r hr).1
  have hinj : ∀ r s, r < 9 → s < 9 → f r = f s → r = s := by
    intro r s hr hs he
    exact (hspec r hr).2.symm.trans
      ((congrArg (massCode c h y h2) he).trans (hspec s hs).2)
  have himpossible := bounded_injective_le 8 9 f hbound hinj
  omega

#print axioms terminal_fiber
#print axioms two_edge_mass_codes
#print axioms nine_residue_family_impossible

end NeutralNineCap.EightBulkWidthTwoScalarObstruction
