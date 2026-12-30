import P196.TemplateCertificates.ClosedWalkBound.Simplex

/-! Exact small positive integer solutions of bounded homogeneous
inequalities. Any selected inequalities can remain strictly positive. -/

namespace PaperClosedWalkBound

theorem sumOn_nonneg {α : Type} (xs : List α) (f : α → Int)
    (h : ∀ j, j∈xs → 0≤f j) : 0≤sumOn xs f := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a as ih =>
    have hh := h a (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [sumOn]
    omega

theorem term_le_sumOn {α : Type} (xs : List α) (f : α → Int)
    (h : ∀ j, j∈xs → 0≤f j) (j : α) (hj : j∈xs) : f j≤sumOn xs f := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil hj)
  | cons a as ih =>
    have ha := h a (by simp)
    have ht := sumOn_nonneg as f (fun k hk => h k (by simp [hk]))
    simp only [sumOn]
    rcases List.mem_cons.mp hj with he | hm
    · subst j; omega
    · have hh := ih (fun k hk => h k (by simp [hk])) hm
      omega

theorem dotOn_congr_right (cols : List Nat) (a x y : Nat → Int)
    (h : ∀ j, j∈cols → x j=y j) : dotOn cols a x=dotOn cols a y := by
  apply sumOn_congr
  intro j hj
  rw [h j hj]

def ConeValid (s r : Nat) (A : Nat → Nat → Int) (strict : Nat → Bool)
    (x : Nat → Int) : Prop :=
  ∀ i, i<r → 0≤dotOn (List.range s) (A i) x ∧
    (strict i=true → 0<dotOn (List.range s) (A i) x)

theorem cone_initial_point (s r : Nat) (A : Nat → Nat → Int) (strict : Nat → Bool)
    (m : Nat → Int) (hs : 0<s) (hm : ∀ j, j<s → 0<m j)
    (hcone : ConeValid s r A strict m) :
    ∃ q x, Feasible (List.range (lpTags s r).length) (List.range (s+1))
      (lpA s r A strict) (lpB s r) q x ∧ 0<x s := by
  let q := sumOn (List.range s) m
  let x := fun j => if j<s then m j else 1
  have hmn (j : Nat) (hj : j∈List.range s) : 0≤m j := by
    have hh := hm j (List.mem_range.mp hj)
    omega
  have hmq (j : Nat) (hj : j<s) : m j≤q := term_le_sumOn _ m hmn j (List.mem_range.mpr hj)
  have hq : 0<q := by have hh:=hm 0 hs; have ht:=hmq 0 hs; omega
  have hxs : x s=1 := by simp [x]
  have hxm (j : Nat) (hj : j<s) : x j=m j := by simp only [x,if_pos hj]
  refine ⟨q,x,(lp_conditions_iff s r A strict q x).mpr ?_,by rw [hxs]; decide⟩
  refine ⟨hq,?_,?_,?_,?_⟩
  · apply sumOn_congr
    intro j hj
    exact hxm j (List.mem_range.mp hj)
  · intro j hj
    by_cases hjs : j<s
    · rw [hxm j hjs]
      have hp:=hm j hjs
      have hu:=hmq j hjs
      omega
    · have he : j=s := by omega
      subst j
      rw [hxs]
      omega
  · intro j hj
    rw [hxs,hxm j hj]
    have hh:=hm j hj
    omega
  · intro i hi
    have hd : dotOn (List.range s) (A i) x=dotOn (List.range s) (A i) m :=
      dotOn_congr_right _ _ _ _ (fun j hj => hxm j (List.mem_range.mp hj))
    rw [hd,hxs]
    have hh:=hcone i hi
    cases he : strict i
    · simpa only [he,Bool.false_eq_true,if_false] using hh.1
    · have hp:=hh.2 he
      simp only [if_true]
      omega

theorem small_cone_vector (s r M : Nat) (A : Nat → Nat → Int) (strict : Nat → Bool)
    (hs : 0<s) (hM : 1≤M)
    (hA : ∀ i, i<r → ∀ j, j<s → (A i j).natAbs≤M)
    (initial : ∃ m : Nat → Int, (∀ j, j<s → 0<m j) ∧ ConeValid s r A strict m) :
    ∃ K : Nat, ∃ z : Nat → Int,
      0<K ∧ K≤((s+1)*M)^(s+1) ∧ sumOn (List.range s) z=(K:Int) ∧
      (∀ j, j<s → 0<z j) ∧ ConeValid s r A strict z := by
  obtain ⟨m,hm,hmc⟩ := initial
  obtain ⟨K,z,hK,hbound,hf,ht⟩ := small_integer_point
    (List.range (lpTags s r).length) (List.range (s+1)) (lpA s r A strict) (lpB s r) s M
    List.nodup_range List.nodup_range (List.mem_range.mpr (by omega))
    (by intro i hi j _; exact lp_coefficient_bound s r M A strict hM hA i j (List.mem_range.mp hi))
    (cone_initial_point s r A strict m hs hm hmc)
    (by
      intro q x hf j hj
      exact ((lp_conditions_iff s r A strict q x).mp hf).2.2.1 j (List.mem_range.mp hj))
  obtain ⟨_,hn,_,hsp,hcn⟩ := (lp_conditions_iff s r A strict (K:Int) z).mp hf
  refine ⟨K,z,hK,(by simpa only [List.length_range] using hbound),hn,?_,?_⟩
  · intro j hj
    have hh:=hsp j hj
    omega
  · intro i hi
    have hh:=hcn i hi
    cases he : strict i
    · simp only [he,Bool.false_eq_true,if_false] at hh
      exact ⟨hh,by intro hc; simp only [he,Bool.false_eq_true] at hc⟩
    · simp only [he,if_true] at hh
      exact ⟨by omega,by intro _; omega⟩

theorem small_cone_vector_source (s r E D : Nat) (A : Nat → Nat → Int)
    (strict : Nat → Bool) (hs : 0<s) (hsE : s≤E)
    (hA : ∀ i, i<r → ∀ j, j<s → (A i j).natAbs≤max 1 D)
    (initial : ∃ m : Nat → Int, (∀ j, j<s → 0<m j) ∧ ConeValid s r A strict m) :
    ∃ K : Nat, ∃ z : Nat → Int,
      0<K ∧ K≤walkBound E D ∧ sumOn (List.range s) z=(K:Int) ∧
      (∀ j, j<s → 0<z j) ∧ ConeValid s r A strict z := by
  obtain ⟨K,z,hK,hbound,hz,hp,hc⟩ := small_cone_vector s r (max 1 D) A strict hs
    (by omega) hA initial
  have hbase : (s+1)*max 1 D≤(E+1)*max 1 D := Nat.mul_le_mul_right _ (by omega)
  have hp1 := Nat.pow_le_pow_left hbase (s+1)
  have hp2 := Nat.pow_le_pow_right
    (Nat.mul_pos (by omega : 0<E+1) (by omega : 0<max 1 D)) (by omega : s+1≤E+1)
  exact ⟨K,z,hK,Nat.le_trans hbound (Nat.le_trans hp1 hp2),hz,hp,hc⟩

end PaperClosedWalkBound
