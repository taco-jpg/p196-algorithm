import P196.Bands.Lattice.Digits

/-!
# Exact one-step dynamics of the two-level hierarchical (`NestedBand`) template

For a base `b ≥ 2`, finite blocks `B, W, J, V, C` and independent symbolic copy counts `q, r`,
the two-level coefficient word (least significant first) is

  `tm2 B W J V C q r = B ++ W^q ++ J ++ V^r ++ C ++ (rev V)^r ++ rev J ++ (rev W)^q ++ rev B`.

Both `W` and `V` are *absorbing* in both orientations: their outgoing carries are independent
of the incoming carry.  Then for every `q ≥ 1` and `r ≥ 1`, normalization decouples `B`, `J`,
and `C`, and for every `q ≥ 2` and `r ≥ 2`, mirroring produces an exact 9-piece decomposition
into `tm2 B_raw W_raw J_raw V_raw C_raw (q - 2) (r - 2)`, independent of `q` and `r`.

Nothing here is specific to any base or to 196.
-/

namespace NestedBand

open Agent120.Neutral LatticeBand

/-- Two-level hierarchical template coefficient word (right-associated). -/
def tm2 (B W J V C : List Nat) (q r : Nat) : List Nat :=
  B ++ (rp W q ++ (J ++ (rp V r ++ (C ++ (rp V.reverse r ++
    (J.reverse ++ (rp W.reverse q ++ B.reverse)))))))

theorem rp_add (W : List Nat) : ∀ a b, rp W (a + b) = rp W a ++ rp W b
  | 0, b => by simp [rp]
  | a + 1, b => by
      rw [Nat.succ_add, rp_succ, rp_succ, rp_add W a b, List.append_assoc]

theorem rp_rot_split (a b : List Nat) :
    ∀ n, rp (a ++ b) (n + 1) = a ++ rp (b ++ a) n ++ b
  | 0 => by simp [rp]
  | n + 1 => by
      calc rp (a ++ b) (n + 1 + 1)
          = (a ++ b) ++ rp (a ++ b) (n + 1) := rfl
        _ = (a ++ b) ++ (a ++ rp (b ++ a) n ++ b) := by rw [rp_rot_split a b n]
        _ = a ++ ((b ++ a) ++ rp (b ++ a) n) ++ b := by simp [List.append_assoc]
        _ = a ++ rp (b ++ a) (n + 1) ++ b := rfl

theorem rp_zipWith_add (u w : List Nat) (hl : u.length = w.length) :
    ∀ n, List.zipWith (· + ·) (rp u n) (rp w n) = rp (List.zipWith (· + ·) u w) n
  | 0 => rfl
  | n + 1 => by
      simp only [rp_succ]
      rw [List.zipWith_append hl, rp_zipWith_add u w hl n]

/-- Hypotheses of the two-level one-step theorem. -/
structure NHyp (b : Nat) (B W J V C : List Nat) : Prop where
  base : 2 ≤ b
  boundB : ∀ v ∈ B, v ≤ 2 * (b - 1)
  boundW : ∀ v ∈ W, v ≤ 2 * (b - 1)
  boundJ : ∀ v ∈ J, v ≤ 2 * (b - 1)
  boundV : ∀ v ∈ V, v ≤ 2 * (b - 1)
  boundC : ∀ v ∈ C, v ≤ 2 * (b - 1)
  neB : B ≠ []
  extB : B.head? ≠ some 0
  neW : W ≠ []
  neV : V ≠ []
  absW : (norm b W 1).2 = (norm b W 0).2
  absWr : (norm b W.reverse 1).2 = (norm b W.reverse 0).2
  absV : (norm b V 1).2 = (norm b V 0).2
  absVr : (norm b V.reverse 1).2 = (norm b V.reverse 0).2

def cWp (b : Nat) (W : List Nat) : Nat := (norm b W 0).2
def cWm (b : Nat) (W : List Nat) : Nat := (norm b W.reverse 0).2
def cVp (b : Nat) (V : List Nat) : Nat := (norm b V 0).2
def cVm (b : Nat) (V : List Nat) : Nat := (norm b V.reverse 0).2

def XW (b : Nat) (B W : List Nat) : List Nat := (norm b W (e1 b B)).1
def YW (b : Nat) (W : List Nat) : List Nat := (norm b W (cWp b W)).1

def DJ (b : Nat) (W J : List Nat) : List Nat := (norm b J (cWp b W)).1
def eJ (b : Nat) (W J : List Nat) : Nat := (norm b J (cWp b W)).2
def XV (b : Nat) (W J V : List Nat) : List Nat := (norm b V (eJ b W J)).1
def YV (b : Nat) (V : List Nat) : List Nat := (norm b V (cVp b V)).1

def DC2 (b : Nat) (V C : List Nat) : List Nat := (norm b C (cVp b V)).1
def eC2 (b : Nat) (V C : List Nat) : Nat := (norm b C (cVp b V)).2
def tXV (b : Nat) (V C : List Nat) : List Nat := (norm b V.reverse (eC2 b V C)).1
def tYV (b : Nat) (V : List Nat) : List Nat := (norm b V.reverse (cVm b V)).1

def tDJ (b : Nat) (J V : List Nat) : List Nat := (norm b J.reverse (cVm b V)).1
def teJ (b : Nat) (J V : List Nat) : Nat := (norm b J.reverse (cVm b V)).2
def tXW (b : Nat) (W J V : List Nat) : List Nat := (norm b W.reverse (teJ b J V)).1
def tYW (b : Nat) (W : List Nat) : List Nat := (norm b W.reverse (cWm b W)).1

def tDB (b : Nat) (B W : List Nat) : List Nat := (norm b B.reverse (cWm b W)).1
def gam2 (b : Nat) (B W : List Nat) : Nat := (norm b B.reverse (cWm b W)).2

def LB (b : Nat) (B W : List Nat) : List Nat := DB b B ++ XW b B W
def LJ (b : Nat) (W J V : List Nat) : List Nat := DJ b W J ++ XV b W J V
def MC (b : Nat) (V C : List Nat) : List Nat := DC2 b V C ++ tXV b V C
def RJ (b : Nat) (W J V : List Nat) : List Nat := tDJ b J V ++ tXW b W J V
def RB (b : Nat) (B W : List Nat) : List Nat :=
  tDB b B W ++ if gam2 b B W = 0 then [] else [1]

def UW (b : Nat) (W : List Nat) : List Nat := (tYW b W).reverse
def UV (b : Nat) (V : List Nat) : List Nat := (tYV b V).reverse

def UW1 (b : Nat) (B W : List Nat) : List Nat := (UW b W).take (W.length - gam2 b B W)
def UW2 (b : Nat) (B W : List Nat) : List Nat := (UW b W).drop (W.length - gam2 b B W)
def UWrot (b : Nat) (B W : List Nat) : List Nat := UW2 b B W ++ UW1 b B W

def UV1 (b : Nat) (B W V : List Nat) : List Nat := (UV b V).take (V.length - gam2 b B W)
def UV2 (b : Nat) (B W V : List Nat) : List Nat := (UV b V).drop (V.length - gam2 b B W)
def UVrot (b : Nat) (B W V : List Nat) : List Nat := UV2 b B W V ++ UV1 b B W V

def Braw (b : Nat) (B W : List Nat) : List Nat :=
  List.zipWith (· + ·) (LB b B W) ((RB b B W).reverse ++ UW1 b B W)

def Wraw (b : Nat) (B W : List Nat) : List Nat :=
  List.zipWith (· + ·) (YW b W) (UWrot b B W)

def Jraw (b : Nat) (B W J V : List Nat) : List Nat :=
  List.zipWith (· + ·) (YW b W ++ LJ b W J V)
    (UW2 b B W ++ ((RJ b W J V).reverse ++ UV1 b B W V))

def Vraw (b : Nat) (B W V : List Nat) : List Nat :=
  List.zipWith (· + ·) (YV b V) (UVrot b B W V)

def D5 (b : Nat) (B W V C : List Nat) : List Nat :=
  YV b V ++ (MC b V C ++ (UV2 b B W V).reverse)

def Craw (b : Nat) (B W V C : List Nat) : List Nat :=
  List.zipWith (· + ·) (D5 b B W V C) (D5 b B W V C).reverse

section
variable {b : Nat} {B W J V C : List Nat}

theorem NHyp.cWp_le (h : NHyp b B W J V C) : cWp b W ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) W 0 h.boundW (by omega)

theorem NHyp.cWm_le (h : NHyp b B W J V C) : cWm b W ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) W.reverse 0
    (fun v hv => h.boundW v (List.mem_reverse.mp hv)) (by omega)

theorem NHyp.cVp_le (h : NHyp b B W J V C) : cVp b V ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) V 0 h.boundV (by omega)

theorem NHyp.cVm_le (h : NHyp b B W J V C) : cVm b V ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) V.reverse 0
    (fun v hv => h.boundV v (List.mem_reverse.mp hv)) (by omega)

theorem NHyp.e1_le (h : NHyp b B W J V C) : e1 b B ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) B 0 h.boundB (by omega)

theorem NHyp.eJ_le (h : NHyp b B W J V C) : eJ b W J ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) J (cWp b W) h.boundJ h.cWp_le

theorem NHyp.eC2_le (h : NHyp b B W J V C) : eC2 b V C ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) C (cVp b V) h.boundC h.cVp_le

theorem NHyp.teJ_le (h : NHyp b B W J V C) : teJ b J V ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) J.reverse (cVm b V)
    (fun v hv => h.boundJ v (List.mem_reverse.mp hv)) h.cVm_le

theorem NHyp.gam2_le (h : NHyp b B W J V C) : gam2 b B W ≤ 1 :=
  norm_carry_le_one b (by have := h.base; omega) B.reverse (cWm b W)
    (fun v hv => h.boundB v (List.mem_reverse.mp hv)) h.cWm_le

theorem NHyp.absW_any (h : NHyp b B W J V C) {c : Nat} (hc : c ≤ 1) :
    (norm b W c).2 = cWp b W := by
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · rfl
  · exact h.absW

theorem NHyp.absWr_any (h : NHyp b B W J V C) {c : Nat} (hc : c ≤ 1) :
    (norm b W.reverse c).2 = cWm b W := by
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · rfl
  · exact h.absWr

theorem NHyp.absV_any (h : NHyp b B W J V C) {c : Nat} (hc : c ≤ 1) :
    (norm b V c).2 = cVp b V := by
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · rfl
  · exact h.absV

theorem NHyp.absVr_any (h : NHyp b B W J V C) {c : Nat} (hc : c ≤ 1) :
    (norm b V.reverse c).2 = cVm b V := by
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · rfl
  · exact h.absVr

theorem length_LB : (LB b B W).length = B.length + W.length := by
  simp [LB, DB, XW, norm_length]

theorem length_YW : (YW b W).length = W.length := by
  simp [YW, norm_length]

theorem length_LJ : (LJ b W J V).length = J.length + V.length := by
  simp [LJ, DJ, XV, norm_length]

theorem length_YV : (YV b V).length = V.length := by
  simp [YV, norm_length]

theorem length_MC : (MC b V C).length = C.length + V.length := by
  simp [MC, DC2, tXV, norm_length]

theorem length_tYV : (tYV b V).length = V.length := by
  simp [tYV, norm_length]

theorem length_RJ : (RJ b W J V).length = J.length + W.length := by
  simp [RJ, tDJ, tXW, norm_length]

theorem length_tYW : (tYW b W).length = W.length := by
  simp [tYW, norm_length]

theorem length_RB (h : NHyp b B W J V C) : (RB b B W).length = B.length + gam2 b B W := by
  have hg := h.gam2_le
  unfold RB
  rcases (by omega : gam2 b B W = 0 ∨ gam2 b B W = 1) with h0 | h1
  · simp [h0, tDB, norm_length]
  · simp [h1, tDB, norm_length]

theorem length_UW : (UW b W).length = W.length := by
  simp [UW, length_tYW]

theorem length_UV : (UV b V).length = V.length := by
  simp [UV, length_tYV]

theorem length_UW1 (h : NHyp b B W J V C) : (UW1 b B W).length = W.length - gam2 b B W := by
  have hg := h.gam2_le
  have hw : 1 ≤ W.length := List.length_pos_iff.mpr h.neW
  simp [UW1, length_UW]; omega

theorem length_UW2 (h : NHyp b B W J V C) : (UW2 b B W).length = gam2 b B W := by
  have hg := h.gam2_le
  have hw : 1 ≤ W.length := List.length_pos_iff.mpr h.neW
  simp [UW2, length_UW]; omega

theorem length_UWrot (h : NHyp b B W J V C) : (UWrot b B W).length = W.length := by
  have hg := h.gam2_le
  have hw : 1 ≤ W.length := List.length_pos_iff.mpr h.neW
  simp [UWrot, length_UW1 h, length_UW2 h]; omega

theorem length_UV1 (h : NHyp b B W J V C) : (UV1 b B W V).length = V.length - gam2 b B W := by
  have hg := h.gam2_le
  have hv : 1 ≤ V.length := List.length_pos_iff.mpr h.neV
  simp [UV1, length_UV]; omega

theorem length_UV2 (h : NHyp b B W J V C) : (UV2 b B W V).length = gam2 b B W := by
  have hg := h.gam2_le
  have hv : 1 ≤ V.length := List.length_pos_iff.mpr h.neV
  simp [UV2, length_UV]; omega

theorem length_UVrot (h : NHyp b B W J V C) : (UVrot b B W V).length = V.length := by
  have hg := h.gam2_le
  have hv : 1 ≤ V.length := List.length_pos_iff.mpr h.neV
  simp [UVrot, length_UV1 h, length_UV2 h]; omega

theorem length_Wraw (h : NHyp b B W J V C) : (Wraw b B W).length = W.length := by
  simp [Wraw, length_YW, length_UWrot h]

theorem length_Vraw (h : NHyp b B W J V C) : (Vraw b B W V).length = V.length := by
  simp [Vraw, length_YV, length_UVrot h]

/-- Exact digit word of `val b (tm2 B W J V C (q + 1) (r + 1))`. -/
theorem digits_tm2 (h : NHyp b B W J V C) (q r : Nat) :
    digits b (val b (tm2 B W J V C (q + 1) (r + 1))) =
      LB b B W ++ (rp (YW b W) q ++ (LJ b W J V ++ (rp (YV b V) r ++
        (MC b V C ++ (rp (tYV b V) r ++ (RJ b W J V ++ (rp (tYW b W) q ++ RB b B W))))))) := by
  have hb := h.base
  have hnorm : norm b (tm2 B W J V C (q + 1) (r + 1)) 0 =
      (LB b B W ++ (rp (YW b W) q ++ (LJ b W J V ++ (rp (YV b V) r ++
        (MC b V C ++ (rp (tYV b V) r ++ (RJ b W J V ++ (rp (tYW b W) q ++ tDB b B W))))))),
       gam2 b B W) := by
    unfold tm2
    rw [norm_append, norm_append, norm_append, norm_append,
        norm_append, norm_append, norm_append, norm_append]
    rw [show (norm b B 0).2 = e1 b B from rfl,
        norm_rp_absorb (h.absW_any h.e1_le) (h.absW_any h.cWp_le) q]
    rw [show (norm b J (cWp b W)).2 = eJ b W J from rfl,
        norm_rp_absorb (h.absV_any h.eJ_le) (h.absV_any h.cVp_le) r]
    rw [show (norm b C (cVp b V)).2 = eC2 b V C from rfl,
        norm_rp_absorb (h.absVr_any h.eC2_le) (h.absVr_any h.cVm_le) r]
    rw [show (norm b J.reverse (cVm b V)).2 = teJ b J V from rfl,
        norm_rp_absorb (h.absWr_any h.teJ_le) (h.absWr_any h.cWm_le) q]
    simp only [LB, DB, XW, YW, LJ, DJ, XV, YV, MC, DC2, tXV, tYV, RJ, tDJ, tXW, tYW, tDB, gam2,
      List.append_assoc]
  have hlast : gam2 b B W = 0 →
      (LB b B W ++ (rp (YW b W) q ++ (LJ b W J V ++ (rp (YV b V) r ++
        (MC b V C ++ (rp (tYV b V) r ++ (RJ b W J V ++ (rp (tYW b W) q ++ tDB b B W)))))))).getLast? ≠
        some 0 := by
    intro h0
    obtain ⟨a, ha⟩ : ∃ a, B.head? = some a := by
      cases B with
      | nil => exact absurd rfl h.neB
      | cons x xs => exact ⟨x, rfl⟩
    have ha0 : a ≠ 0 := by intro h'; subst h'; exact h.extB ha
    have hra : B.reverse.getLast? = some a := by rw [List.getLast?_reverse]; exact ha
    obtain ⟨d, hd, had⟩ := norm_getLast?_ge b (by omega) B.reverse (cWm b W) a hra h0
    have htDB : (tDB b B W).getLast? = some d := hd
    simp only [List.getLast?_append, htDB, Option.some_or]
    intro hd0
    simp only [Option.some.injEq] at hd0
    omega
  have hdig := digits_of_norm b hb _ _ _ hnorm h.gam2_le hlast
  rw [hdig]
  unfold RB
  rcases (by have := h.gam2_le; omega : gam2 b B W = 0 ∨ gam2 b B W = 1) with h0 | h1
  · simp [h0]
  · simp [h1, List.append_assoc]

/-- Exact 9-piece mirrored pair word of `tm2 B W J V C (q + 2) (r + 2)`. -/
theorem pairs_tm2 (h : NHyp b B W J V C) (q r : Nat) :
    pairs (digits b (val b (tm2 B W J V C (q + 2) (r + 2)))) =
      tm2 (Braw b B W) (Wraw b B W) (Jraw b B W J V) (Vraw b B W V) (Craw b B W V C) q r := by
  have hg := h.gam2_le
  have hw : 1 ≤ W.length := List.length_pos_iff.mpr h.neW
  have hv : 1 ≤ V.length := List.length_pos_iff.mpr h.neV
  have hUW : UW b W = UW1 b B W ++ UW2 b B W := (List.take_append_drop _ _).symm
  have hUV : UV b V = UV1 b B W V ++ UV2 b B W V := (List.take_append_drop _ _).symm
  have htYW_eq : tYW b W = (UW2 b B W).reverse ++ (UW1 b B W).reverse := by
    have := congrArg List.reverse hUW
    rw [UW, List.reverse_reverse, List.reverse_append] at this
    exact this
  have htYV_eq : tYV b V = (UV2 b B W V).reverse ++ (UV1 b B W V).reverse := by
    have := congrArg List.reverse hUV
    rw [UV, List.reverse_reverse, List.reverse_append] at this
    exact this
  have hD_eq :
      digits b (val b (tm2 B W J V C (q + 2) (r + 2))) =
        LB b B W ++
          (rp (YW b W) q ++
            ((YW b W ++ LJ b W J V) ++
              (rp (YV b V) r ++
                (D5 b B W V C ++
                  (rp (UVrot b B W V).reverse r ++
                    (((UV1 b B W V).reverse ++ (RJ b W J V ++ (UW2 b B W).reverse)) ++
                      (rp (UWrot b B W).reverse q ++
                        ((UW1 b B W).reverse ++ RB b B W)))))))) := by
    rw [show q + 2 = (q + 1) + 1 by omega, show r + 2 = (r + 1) + 1 by omega, digits_tm2 h (q + 1) (r + 1)]
    rw [rp_succ' (YW b W) q, rp_succ' (YV b V) r]
    have hrotV : rp (tYV b V) (r + 1) =
        (UV2 b B W V).reverse ++ rp (UVrot b B W V).reverse r ++ (UV1 b B W V).reverse := by
      rw [htYV_eq, rp_rot_split]
      congr 2; unfold UVrot; rw [List.reverse_append]
    have hrotW : rp (tYW b W) (q + 1) =
        (UW2 b B W).reverse ++ rp (UWrot b B W).reverse q ++ (UW1 b B W).reverse := by
      rw [htYW_eq, rp_rot_split]
      congr 2; unfold UWrot; rw [List.reverse_append]
    rw [hrotV, hrotW]
    unfold D5
    simp [List.append_assoc]
  have hrev_eq :
      (digits b (val b (tm2 B W J V C (q + 2) (r + 2)))).reverse =
        ((RB b B W).reverse ++ UW1 b B W) ++
          (rp (UWrot b B W) q ++
            ((UW2 b B W ++ ((RJ b W J V).reverse ++ UV1 b B W V)) ++
              (rp (UVrot b B W V) r ++
                ((D5 b B W V C).reverse ++
                  (rp (YV b V).reverse r ++
                    (((LJ b W J V).reverse ++ (YW b W).reverse) ++
                      (rp (YW b W).reverse q ++ (LB b B W).reverse))))))) := by
    rw [hD_eq]
    simp [List.reverse_append, reverse_rp, List.append_assoc]
  unfold pairs
  rw [hrev_eq, hD_eq]
  have hl1 : (LB b B W).length = ((RB b B W).reverse ++ UW1 b B W).length := by
    simp [length_LB, length_RB h, length_UW1 h]; omega
  have hl2 : (rp (YW b W) q).length = (rp (UWrot b B W) q).length := by
    simp [length_rp, length_YW, length_UWrot h]
  have hl3 : (YW b W ++ LJ b W J V).length =
      (UW2 b B W ++ ((RJ b W J V).reverse ++ UV1 b B W V)).length := by
    simp [length_YW, length_LJ, length_UW2 h, length_RJ, length_UV1 h]; omega
  have hl4 : (rp (YV b V) r).length = (rp (UVrot b B W V) r).length := by
    simp [length_rp, length_YV, length_UVrot h]
  have hl5 : (D5 b B W V C).length = (D5 b B W V C).reverse.length := by simp
  have hl6 : (rp (UVrot b B W V).reverse r).length = (rp (YV b V).reverse r).length := by
    simp [length_rp, length_YV, length_UVrot h]
  have hl7 : ((UV1 b B W V).reverse ++ (RJ b W J V ++ (UW2 b B W).reverse)).length =
      ((LJ b W J V).reverse ++ (YW b W).reverse).length := by
    simp [length_UV1 h, length_RJ, length_UW2 h, length_LJ, length_YW]; omega
  have hl8 : (rp (UWrot b B W).reverse q).length = (rp (YW b W).reverse q).length := by
    simp [length_rp, length_YW, length_UWrot h]
  rw [List.zipWith_append hl1, List.zipWith_append hl2, List.zipWith_append hl3,
      List.zipWith_append hl4, List.zipWith_append hl5, List.zipWith_append hl6,
      List.zipWith_append hl7, List.zipWith_append hl8]
  rw [rp_zipWith_add (YW b W) (UWrot b B W) (by rw [length_YW, length_UWrot h]) q]
  rw [rp_zipWith_add (YV b V) (UVrot b B W V) (by rw [length_YV, length_UVrot h]) r]
  have h6 : List.zipWith (· + ·) (rp (UVrot b B W V).reverse r) (rp (YV b V).reverse r) =
      rp (Vraw b B W V).reverse r := by
    rw [rp_zipWith_add _ _ (by simp [length_YV, length_UVrot h]) r]
    congr 1
    exact zipWith_add_reverse_swap (YV b V) (UVrot b B W V) (by rw [length_YV, length_UVrot h])
  have h7 : List.zipWith (· + ·) ((UV1 b B W V).reverse ++ (RJ b W J V ++ (UW2 b B W).reverse))
      ((LJ b W J V).reverse ++ (YW b W).reverse) = (Jraw b B W J V).reverse := by
    have eA : (UV1 b B W V).reverse ++ (RJ b W J V ++ (UW2 b B W).reverse) =
        (UW2 b B W ++ ((RJ b W J V).reverse ++ UV1 b B W V)).reverse := by
      simp [List.reverse_append, List.append_assoc]
    have eB : (LJ b W J V).reverse ++ (YW b W).reverse = (YW b W ++ LJ b W J V).reverse := by
      simp [List.reverse_append]
    rw [eA, eB]
    exact zipWith_add_reverse_swap _ _ hl3
  have h8 : List.zipWith (· + ·) (rp (UWrot b B W).reverse q) (rp (YW b W).reverse q) =
      rp (Wraw b B W).reverse q := by
    rw [rp_zipWith_add _ _ (by simp [length_YW, length_UWrot h]) q]
    congr 1
    exact zipWith_add_reverse_swap (YW b W) (UWrot b B W) (by rw [length_YW, length_UWrot h])
  have h9 : List.zipWith (· + ·) ((UW1 b B W).reverse ++ RB b B W) (LB b B W).reverse =
      (Braw b B W).reverse := by
    have eA : (UW1 b B W).reverse ++ RB b B W = ((RB b B W).reverse ++ UW1 b B W).reverse := by
      simp [List.reverse_append]
    rw [eA]
    exact zipWith_add_reverse_swap _ _ hl1
  rw [h6, h7, h8, h9]
  rfl

/-- One reverse-and-add step on a two-level template (raw output). -/
theorem step_tm2_raw (h : NHyp b B W J V C) (q r : Nat) :
    step b (val b (tm2 B W J V C (q + 2) (r + 2))) =
      val b (tm2 (Braw b B W) (Wraw b B W) (Jraw b B W J V) (Vraw b B W V) (Craw b B W V C) q r) := by
  rw [step_eq_val_pairs b h.base, pairs_tm2 h q r]

/-- The template value is not a palindrome whenever the outermost prefix differs from the mirrored suffix. -/
theorem not_isPal_tm2 (h : NHyp b B W J V C) (q r : Nat)
    (hnp : (LB b B W).take (RB b B W).length ≠ (RB b B W).reverse) :
    ¬ IsPal b (val b (tm2 B W J V C (q + 1) (r + 1))) := by
  unfold IsPal
  rw [digits_tm2 h q r]
  intro hpal
  have hg := h.gam2_le
  have hw : 1 ≤ W.length := List.length_pos_iff.mpr h.neW
  have hle : (RB b B W).length ≤ (LB b B W).length := by
    rw [length_RB h, length_LB]; omega
  apply hnp
  let tail := rp (YW b W) q ++ (LJ b W J V ++ (rp (YV b V) r ++
      (MC b V C ++ (rp (tYV b V) r ++ (RJ b W J V ++ rp (tYW b W) q)))))
  have hEq : LB b B W ++ (rp (YW b W) q ++ (LJ b W J V ++ (rp (YV b V) r ++
      (MC b V C ++ (rp (tYV b V) r ++ (RJ b W J V ++ (rp (tYW b W) q ++ RB b B W))))))) =
      LB b B W ++ tail ++ RB b B W := by
    simp [tail, List.append_assoc]
  rw [hEq] at hpal
  have hrev : (LB b B W ++ tail ++ RB b B W).reverse =
      (RB b B W).reverse ++ (tail.reverse ++ (LB b B W).reverse) := by
    simp [List.reverse_append, List.append_assoc]
  have h1 := congrArg (List.take (RB b B W).length) hpal
  rw [hrev, List.append_assoc, List.take_append_of_le_length hle,
      List.take_left' (by simp)] at h1
  exact h1

end

end NestedBand

#print axioms NestedBand.step_tm2_raw
#print axioms NestedBand.not_isPal_tm2
