import P196.Certificates.Graphs.ClosedWalkBound.Kernel
import P196.Periodic.AffineReturns.AffineRuns.Sums

/-! Common-denominator arithmetic and finite comparison of rational steps.
The proof uses only integers; division and real compactness are unnecessary. -/

namespace PaperClosedWalkBound

def dotOn (cols : List Nat) (a x : Nat → Int) : Int :=
  sumOn cols (fun j => a j*x j)

theorem dotOn_linear (cols : List Nat) (a x v : Nat → Int) (d s : Int) :
    dotOn cols a (fun j => d*x j+s*v j) = d*dotOn cols a x+s*dotOn cols a v := by
  unfold dotOn
  simp only [Int.mul_add,sumOn_add]
  have hx : (fun j => a j*(d*x j))=(fun j => d*(a j*x j)) := by
    funext j
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have hv : (fun j => a j*(s*v j))=(fun j => s*(a j*v j)) := by
    funext j
    simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  rw [hx,hv,sumOn_scale,sumOn_scale]

theorem dotOn_neg (cols : List Nat) (a v : Nat → Int) :
    dotOn cols a (fun j => -v j) = -dotOn cols a v := by
  have hh := dotOn_linear cols a (fun _ => 0) v 0 (-1)
  simpa only [Int.zero_mul,Int.zero_add,Int.neg_one_mul] using hh

theorem ratio_trans (x y z a b c : Int) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hxy : x*b≤y*a) (hyz : y*c≤z*b) : x*c≤z*a := by
  have h₁ := Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt hc)
  have h₂ := Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt ha)
  have hh : (x*c)*b≤(z*a)*b := by
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at h₁ h₂ ⊢
    omega
  exact Int.le_of_mul_le_mul_right hh hb

theorem minimum_ratio (rows : List Nat) (S D : Nat → Int)
    (hne : rows≠[]) (hp : ∀ i, i∈rows → 0<D i) :
    ∃ i, i∈rows ∧ ∀ j, j∈rows → S i*D j≤S j*D i := by
  induction rows with
  | nil => exact False.elim (hne rfl)
  | cons a as ih =>
    by_cases hz : as=[]
    · subst as
      refine ⟨a,by simp,?_⟩
      intro j hj
      have he : j=a := by simpa using hj
      subst j
      exact Int.le_refl _
    · obtain ⟨i,hi,hmin⟩ := ih hz (fun j hj => hp j (by simp [hj]))
      by_cases ha : S a*D i≤S i*D a
      · refine ⟨a,by simp,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with he | ht
        · subst j; exact Int.le_refl _
        · exact ratio_trans (S a) (S i) (S j) (D a) (D i) (D j)
            (hp a (by simp)) (hp i (by simp [hi])) (hp j (by simp [ht])) ha (hmin j ht)
      · refine ⟨i,by simp [hi],?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with he | ht
        · subst j; omega
        · exact hmin j ht

def Feasible (rows cols : List Nat) (A : Nat → Nat → Int) (b : Nat → Int)
    (q : Int) (x : Nat → Int) : Prop :=
  0<q ∧ ∀ r, r∈rows → q*b r≤dotOn cols (A r) x

def slack (cols : List Nat) (A : Nat → Nat → Int) (b : Nat → Int)
    (q : Int) (x : Nat → Int) (r : Nat) : Int := dotOn cols (A r) x-q*b r

def activeRows (rows cols : List Nat) (A : Nat → Nat → Int) (b : Nat → Int)
    (q : Int) (x : Nat → Int) : List Nat :=
  rows.filter (fun r => decide (slack cols A b q x r=0))

theorem mem_activeRows (rows cols : List Nat) (A : Nat → Nat → Int) (b : Nat → Int)
    (q : Int) (x : Nat → Int) (r : Nat) :
    r∈activeRows rows cols A b q x ↔ r∈rows ∧ slack cols A b q x r=0 := by
  simp only [activeRows,List.mem_filter,decide_eq_true_eq]

theorem slack_linear (cols : List Nat) (A : Nat → Nat → Int) (b : Nat → Int)
    (q d s : Int) (x v : Nat → Int) (r : Nat) :
    slack cols A b (d*q) (fun j => d*x j+s*v j) r =
      d*slack cols A b q x r+s*dotOn cols (A r) v := by
  simp only [slack,dotOn_linear,Int.mul_sub,Int.mul_assoc]
  omega

theorem oriented_kernel (cols : List Nat) (A : Nat → Nat → Int) (rows : List Nat)
    (v : Nat → Int) (t : Nat)
    (h : (∃ j, j∈cols ∧ v j≠0) ∧ ∀ r, r∈rows → dotOn cols (A r) v=0) :
    ∃ w : Nat → Int, 0≤w t ∧ (∃ j, j∈cols ∧ w j≠0) ∧
      ∀ r, r∈rows → dotOn cols (A r) w=0 := by
  by_cases ht : 0≤v t
  · exact ⟨v,ht,h⟩
  · refine ⟨fun j => -v j,(by change 0≤ -v t; omega),?_,?_⟩
    · obtain ⟨j,hj,hv⟩ := h.1
      exact ⟨j,hj,by change -v j≠0; omega⟩
    · intro r hr
      rw [dotOn_neg,h.2 r hr]
      rfl

theorem blocking_row (rows cols : List Nat) (A : Nat → Nat → Int) (b : Nat → Int)
    (q : Int) (x v : Nat → Int) (hf : Feasible rows cols A b q x)
    (hv : ∃ j, j∈cols ∧ v j≠0)
    (bounded : ∀ q x, Feasible rows cols A b q x →
      ∀ j, j∈cols → 0≤x j ∧ x j≤q) :
    ∃ r, r∈rows ∧ dotOn cols (A r) v<0 := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hD (r : Nat) (hr : r∈rows) : 0≤dotOn cols (A r) v := by
    by_cases hh : dotOn cols (A r) v<0
    · exact False.elim (hnone ⟨r,hr,hh⟩)
    · omega
  have hline (n : Nat) : Feasible rows cols A b q (fun j => x j+(n:Int)*v j) := by
    refine ⟨hf.1,?_⟩
    intro r hr
    have he := dotOn_linear cols (A r) x v 1 (n:Int)
    simp only [Int.one_mul] at he
    rw [he]
    have hn := Int.mul_nonneg (show 0≤(n:Int) by omega) (hD r hr)
    have hh := hf.2 r hr
    omega
  obtain ⟨j,hj,hv⟩ := hv
  apply hv
  apply PaperAffineRuns.bounded_slope_zero (v j) (x j) q
  intro n
  have hh := bounded q (fun j => x j+(n:Int)*v j) (hline n) j hj
  simpa only [Int.mul_comm,Int.add_comm] using hh

end PaperClosedWalkBound
