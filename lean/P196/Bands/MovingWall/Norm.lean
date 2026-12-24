import P196.Bands.Lattice.Band
import P196.Bands.Lattice.Digits

/-!
# Moving-wall two-band templates: carry normalization and exact digit word

Template (least significant first, base `b ≥ 2`):

  `mwtm B U J V C a k = B ++ U^a ++ J ++ V^k ++ C ++ rev(V)^k ++ rev(J) ++ rev(U)^a ++ rev(B)`

Every monotone function on `{0, 1}` is idempotent, so for *every* nonempty block `W` (whether
neutral like a `(b-1)`-wire or absorbing like a periodic lattice/band) and every carry `e ≤ 1`,
the carry map `c ↦ (norm b W c).2` satisfies `f_W (f_W e) = f_W e`.  Hence `norm` through `rp W (q + 1)`
uniformly splits into one entry copy `X1` followed by `q` steady copies `Y`, for both neutral and
absorbing bands alike.
-/

namespace MovingWall

open Agent120.Neutral LatticeBand

/-- Two-band moving-wall template coefficient word (right-associated). -/
def mwtm (B U J V C : List Nat) (a k : Nat) : List Nat :=
  B ++ (rp U a ++ (J ++ (rp V k ++ (C ++ (rp V.reverse k ++ (J.reverse ++ (rp U.reverse a ++ B.reverse)))))))

/-- Monotonicity of the outgoing carry in the incoming carry. -/
theorem norm_carry_mono (b : Nat) (hb : 0 < b) :
    ∀ (w : List Nat) (c1 c2 : Nat), c1 ≤ c2 → (norm b w c1).2 ≤ (norm b w c2).2
  | [], _, _, h => h
  | v :: w, c1, c2, h => by
      rw [norm_cons, norm_cons]
      have hd : (v + c1) / b ≤ (v + c2) / b := by
        rw [Nat.le_div_iff_mul_le hb]
        have := Nat.div_mul_le_self (v + c1) b
        omega
      exact norm_carry_mono b hb w _ _ hd

/-- Every block's carry map on `{0, 1}` is idempotent (covers both neutral and absorbing blocks). -/
theorem norm_carry_idem (b : Nat) (hb : 0 < b) (w : List Nat)
    (hw : ∀ v ∈ w, v ≤ 2 * (b - 1)) (e : Nat) (he : e ≤ 1) :
    (norm b w (norm b w e).2).2 = (norm b w e).2 := by
  have hc0 : (norm b w 0).2 ≤ 1 := norm_carry_le_one b hb w 0 hw (by omega)
  have hc1 : (norm b w 1).2 ≤ 1 := norm_carry_le_one b hb w 1 hw (by omega)
  have hmono : (norm b w 0).2 ≤ (norm b w 1).2 := norm_carry_mono b hb w 0 1 (by omega)
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · rcases (by omega : (norm b w 0).2 = 0 ∨ (norm b w 0).2 = 1) with h0 | h0
    · rw [h0]; exact h0
    · have h1 : (norm b w 1).2 = 1 := by omega
      rw [h0, h1]
  · rcases (by omega : (norm b w 1).2 = 0 ∨ (norm b w 1).2 = 1) with h1 | h1
    · have h0 : (norm b w 0).2 = 0 := by omega
      rw [h1, h0]
    · rw [h1]; exact h1

/-- Carry normalization through a nonempty repeated block `rp W (q + 1)`. -/
theorem norm_rp_idem (b : Nat) (hb : 0 < b) (W : List Nat)
    (hW : ∀ v ∈ W, v ≤ 2 * (b - 1)) (e : Nat) (he : e ≤ 1) (q : Nat) :
    norm b (rp W (q + 1)) e =
      ((norm b W e).1 ++ rp (norm b W (norm b W e).2).1 q, (norm b W e).2) :=
  norm_rp_absorb rfl (norm_carry_idem b hb W hW e he) q

/-- Hypotheses for a single moving-wall template state. -/
structure MWHyp (b : Nat) (B U J V C : List Nat) : Prop where
  base : 2 ≤ b
  boundB : ∀ v ∈ B, v ≤ 2 * (b - 1)
  boundU : ∀ v ∈ U, v ≤ 2 * (b - 1)
  boundJ : ∀ v ∈ J, v ≤ 2 * (b - 1)
  boundV : ∀ v ∈ V, v ≤ 2 * (b - 1)
  boundC : ∀ v ∈ C, v ≤ 2 * (b - 1)
  neB : B ≠ []
  extB : B.head? ≠ some 0
  neU : U ≠ []
  neV : V ≠ []

/-! ## Component normalizations (left to right) -/

def mwDB (b : Nat) (B : List Nat) : List Nat := (norm b B 0).1
def mweB (b : Nat) (B : List Nat) : Nat := (norm b B 0).2

def mwXU1 (b : Nat) (B U : List Nat) : List Nat := (norm b U (mweB b B)).1
def mwcU (b : Nat) (B U : List Nat) : Nat := (norm b U (mweB b B)).2
def mwYU (b : Nat) (B U : List Nat) : List Nat := (norm b U (mwcU b B U)).1

def mwDJ (b : Nat) (B U J : List Nat) : List Nat := (norm b J (mwcU b B U)).1
def mweJ (b : Nat) (B U J : List Nat) : Nat := (norm b J (mwcU b B U)).2

def mwXV1 (b : Nat) (B U J V : List Nat) : List Nat := (norm b V (mweJ b B U J)).1
def mwcV (b : Nat) (B U J V : List Nat) : Nat := (norm b V (mweJ b B U J)).2
def mwYV (b : Nat) (B U J V : List Nat) : List Nat := (norm b V (mwcV b B U J V)).1

def mwDC (b : Nat) (B U J V C : List Nat) : List Nat := (norm b C (mwcV b B U J V)).1
def mweC (b : Nat) (B U J V C : List Nat) : Nat := (norm b C (mwcV b B U J V)).2

def mwXVb1 (b : Nat) (B U J V C : List Nat) : List Nat := (norm b V.reverse (mweC b B U J V C)).1
def mwcVb (b : Nat) (B U J V C : List Nat) : Nat := (norm b V.reverse (mweC b B U J V C)).2
def mwYVb (b : Nat) (B U J V C : List Nat) : List Nat := (norm b V.reverse (mwcVb b B U J V C)).1

def mwDJb (b : Nat) (B U J V C : List Nat) : List Nat := (norm b J.reverse (mwcVb b B U J V C)).1
def mweJb (b : Nat) (B U J V C : List Nat) : Nat := (norm b J.reverse (mwcVb b B U J V C)).2

def mwXUb1 (b : Nat) (B U J V C : List Nat) : List Nat := (norm b U.reverse (mweJb b B U J V C)).1
def mwcUb (b : Nat) (B U J V C : List Nat) : Nat := (norm b U.reverse (mweJb b B U J V C)).2
def mwYUb (b : Nat) (B U J V C : List Nat) : List Nat := (norm b U.reverse (mwcUb b B U J V C)).1

def mwDBb (b : Nat) (B U J V C : List Nat) : List Nat := (norm b B.reverse (mwcUb b B U J V C)).1
def mwGam (b : Nat) (B U J V C : List Nat) : Nat := (norm b B.reverse (mwcUb b B U J V C)).2

/-! ## Grouped fixed-length digit blocks -/

def mwLext (b : Nat) (B U : List Nat) : List Nat := mwDB b B ++ mwXU1 b B U
def mwMlo (b : Nat) (B U J V : List Nat) : List Nat := mwDJ b B U J ++ mwXV1 b B U J V
def mwKmid (b : Nat) (B U J V C : List Nat) : List Nat := mwDC b B U J V C ++ mwXVb1 b B U J V C
def mwMhi (b : Nat) (B U J V C : List Nat) : List Nat := mwDJb b B U J V C ++ mwXUb1 b B U J V C
def mwRext (b : Nat) (B U J V C : List Nat) : List Nat :=
  mwDBb b B U J V C ++ (if mwGam b B U J V C = 0 then [] else [1])

section
variable {b : Nat} {B U J V C : List Nat}

theorem MWHyp.eB_le (h : MWHyp b B U J V C) : mweB b B ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) B 0 h.boundB (by omega)

theorem MWHyp.cU_le (h : MWHyp b B U J V C) : mwcU b B U ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) U _ h.boundU h.eB_le

theorem MWHyp.eJ_le (h : MWHyp b B U J V C) : mweJ b B U J ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) J _ h.boundJ h.cU_le

theorem MWHyp.cV_le (h : MWHyp b B U J V C) : mwcV b B U J V ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) V _ h.boundV h.eJ_le

theorem MWHyp.eC_le (h : MWHyp b B U J V C) : mweC b B U J V C ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) C _ h.boundC h.cV_le

theorem MWHyp.cVb_le (h : MWHyp b B U J V C) : mwcVb b B U J V C ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) V.reverse _
    (fun v hv => h.boundV v (List.mem_reverse.mp hv)) h.eC_le

theorem MWHyp.eJb_le (h : MWHyp b B U J V C) : mweJb b B U J V C ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) J.reverse _
    (fun v hv => h.boundJ v (List.mem_reverse.mp hv)) h.cVb_le

theorem MWHyp.cUb_le (h : MWHyp b B U J V C) : mwcUb b B U J V C ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) U.reverse _
    (fun v hv => h.boundU v (List.mem_reverse.mp hv)) h.eJb_le

theorem MWHyp.gam_le (h : MWHyp b B U J V C) : mwGam b B U J V C ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) B.reverse _
    (fun v hv => h.boundB v (List.mem_reverse.mp hv)) h.cUb_le

theorem length_mwYU : (mwYU b B U).length = U.length := norm_length b U _
theorem length_mwYV : (mwYV b B U J V).length = V.length := norm_length b V _
theorem length_mwYVb : (mwYVb b B U J V C).length = V.length := by simp [mwYVb, norm_length]
theorem length_mwYUb : (mwYUb b B U J V C).length = U.length := by simp [mwYUb, norm_length]
theorem length_mwLext : (mwLext b B U).length = B.length + U.length := by
  simp [mwLext, mwDB, mwXU1, norm_length]
theorem length_mwMlo : (mwMlo b B U J V).length = J.length + V.length := by
  simp [mwMlo, mwDJ, mwXV1, norm_length]
theorem length_mwKmid : (mwKmid b B U J V C).length = C.length + V.length := by
  simp [mwKmid, mwDC, mwXVb1, norm_length]
theorem length_mwMhi : (mwMhi b B U J V C).length = J.length + U.length := by
  simp [mwMhi, mwDJb, mwXUb1, norm_length]
theorem length_mwRext (h : MWHyp b B U J V C) :
    (mwRext b B U J V C).length = B.length + mwGam b B U J V C := by
  have hg := h.gam_le
  unfold mwRext mwDBb
  rcases (by omega : mwGam b B U J V C = 0 ∨ mwGam b B U J V C = 1) with h0 | h1
  · simp [h0, norm_length]
  · simp [h1, norm_length]

/-- Exact canonical digit word of the moving-wall template for all `a = a' + 1`, `k = k' + 1`. -/
theorem digits_mwtm (h : MWHyp b B U J V C) (a' k' : Nat) :
    digits b (val b (mwtm B U J V C (a' + 1) (k' + 1))) =
      mwLext b B U ++ (rp (mwYU b B U) a' ++ (mwMlo b B U J V ++
        (rp (mwYV b B U J V) k' ++ (mwKmid b B U J V C ++
          (rp (mwYVb b B U J V C) k' ++ (mwMhi b B U J V C ++
            (rp (mwYUb b B U J V C) a' ++ mwRext b B U J V C))))))) := by
  have hb := h.base
  have hb0 : 0 < b := by omega
  have hUrev : ∀ v ∈ U.reverse, v ≤ 2 * (b - 1) := fun v hv => h.boundU v (List.mem_reverse.mp hv)
  have hVrev : ∀ v ∈ V.reverse, v ≤ 2 * (b - 1) := fun v hv => h.boundV v (List.mem_reverse.mp hv)
  have hnorm : norm b (mwtm B U J V C (a' + 1) (k' + 1)) 0 =
      (mwLext b B U ++ (rp (mwYU b B U) a' ++ (mwMlo b B U J V ++
        (rp (mwYV b B U J V) k' ++ (mwKmid b B U J V C ++
          (rp (mwYVb b B U J V C) k' ++ (mwMhi b B U J V C ++
            (rp (mwYUb b B U J V C) a' ++ mwDBb b B U J V C))))))),
       mwGam b B U J V C) := by
    unfold mwtm
    rw [norm_append, norm_append, norm_append, norm_append, norm_append, norm_append, norm_append, norm_append]
    change ((norm b B 0).1 ++ _, _) = _
    rw [show (norm b B 0).2 = mweB b B from rfl,
      norm_rp_idem b hb0 U h.boundU (mweB b B) h.eB_le a',
      show (norm b U (mweB b B)).2 = mwcU b B U from rfl,
      show (norm b J (mwcU b B U)).2 = mweJ b B U J from rfl,
      norm_rp_idem b hb0 V h.boundV (mweJ b B U J) h.eJ_le k',
      show (norm b V (mweJ b B U J)).2 = mwcV b B U J V from rfl,
      show (norm b C (mwcV b B U J V)).2 = mweC b B U J V C from rfl,
      norm_rp_idem b hb0 V.reverse hVrev (mweC b B U J V C) h.eC_le k',
      show (norm b V.reverse (mweC b B U J V C)).2 = mwcVb b B U J V C from rfl,
      show (norm b J.reverse (mwcVb b B U J V C)).2 = mweJb b B U J V C from rfl,
      norm_rp_idem b hb0 U.reverse hUrev (mweJb b B U J V C) h.eJb_le a',
      show (norm b U.reverse (mweJb b B U J V C)).2 = mwcUb b B U J V C from rfl]
    simp only [mwLext, mwMlo, mwKmid, mwMhi, mwDB, mwXU1, mwYU, mwDJ, mwXV1, mwYV,
      mwDC, mwXVb1, mwYVb, mwDJb, mwXUb1, mwYUb, mwDBb, mwGam, List.append_assoc]
  have hlast : mwGam b B U J V C = 0 →
      (mwLext b B U ++ (rp (mwYU b B U) a' ++ (mwMlo b B U J V ++
        (rp (mwYV b B U J V) k' ++ (mwKmid b B U J V C ++
          (rp (mwYVb b B U J V C) k' ++ (mwMhi b B U J V C ++
            (rp (mwYUb b B U J V C) a' ++ mwDBb b B U J V C)))))))).getLast? ≠ some 0 := by
    intro h0
    obtain ⟨x, hx⟩ : ∃ x, B.head? = some x := by
      cases B with
      | nil => exact absurd rfl h.neB
      | cons y ys => exact ⟨y, rfl⟩
    have hx0 : x ≠ 0 := by intro h'; subst h'; exact h.extB hx
    have hrx : B.reverse.getLast? = some x := by rw [List.getLast?_reverse]; exact hx
    obtain ⟨d, hd, hxd⟩ := norm_getLast?_ge b hb0 B.reverse (mwcUb b B U J V C) x hrx h0
    have hDBb : (mwDBb b B U J V C).getLast? = some d := hd
    simp only [List.getLast?_append, hDBb, Option.some_or]
    intro hd0
    simp only [Option.some.injEq] at hd0
    omega
  have hdig := digits_of_norm b hb _ _ _ hnorm h.gam_le hlast
  rw [hdig]
  unfold mwRext
  rcases (by have := h.gam_le; omega : mwGam b B U J V C = 0 ∨ mwGam b B U J V C = 1) with h0 | h1
  · simp [h0]
  · simp [h1, List.append_assoc]

end

end MovingWall
