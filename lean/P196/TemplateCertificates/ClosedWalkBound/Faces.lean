import P196.TemplateCertificates.ClosedWalkBound.Fractions

/-! A bounded rational polyhedron has a full-rank active point preserving
one strictly positive coordinate. The finite active-set argument constructs
the boundary step with a positive common denominator. -/

namespace PaperClosedWalkBound

theorem boundary_step (rows cols : List Nat) (A : Nat → Nat → Int) (b : Nat → Int)
    (q : Int) (x v : Nat → Int) (t : Nat)
    (hf : Feasible rows cols A b q x) (ht : 0<x t) (hvt : 0≤v t)
    (hv : ∃ j, j∈cols ∧ v j≠0)
    (ha : ∀ r, r∈activeRows rows cols A b q x → dotOn cols (A r) v=0)
    (bounded : ∀ q x, Feasible rows cols A b q x →
      ∀ j, j∈cols → 0≤x j ∧ x j≤q) :
    ∃ q' x', Feasible rows cols A b q' x' ∧ 0<x' t ∧
      activeRows rows cols A b q x ⊆ activeRows rows cols A b q' x' ∧
      ∃ r, r∈activeRows rows cols A b q' x' ∧ r∉activeRows rows cols A b q x := by
  let S := slack cols A b q x
  let D := fun r => dotOn cols (A r) v
  let blockers := rows.filter (fun r => decide (D r<0))
  have hbmem (r : Nat) : r∈blockers ↔ r∈rows ∧ D r<0 := by
    simp only [blockers,List.mem_filter,decide_eq_true_eq]
  obtain ⟨a,har,hDa⟩ := blocking_row rows cols A b q x v hf hv bounded
  have hba : a∈blockers := (hbmem a).mpr ⟨har,hDa⟩
  have hbne : blockers≠[] := by intro he; rw [he] at hba; exact List.not_mem_nil hba
  obtain ⟨i,hib,hmin⟩ := minimum_ratio blockers S (fun r => -D r) hbne
    (by intro r hr; have hh := (hbmem r).mp hr; change 0< -D r; omega)
  obtain ⟨hir,hDi⟩ := (hbmem i).mp hib
  have hS (r : Nat) (hr : r∈rows) : 0≤S r := by
    have hh := hf.2 r hr
    dsimp only [S,slack]
    omega
  have hSi : 0<S i := by
    have hh := hS i hir
    by_cases hz : S i=0
    · have hai : i∈activeRows rows cols A b q x := (mem_activeRows _ _ _ _ _ _ _).mpr ⟨hir,hz⟩
      have hDz : D i=0 := ha i hai
      omega
    · omega
  let d := -D i
  let s := S i
  let q' := d*q
  let x' := fun j => d*x j+s*v j
  have hd : 0<d := by dsimp only [d]; omega
  have hs : 0<s := hSi
  have hsl (r : Nat) : slack cols A b q' x' r=d*S r+s*D r :=
    slack_linear cols A b q d s x v r
  have hf' : Feasible rows cols A b q' x' := by
    refine ⟨Int.mul_pos hd hf.1,?_⟩
    intro r hr
    have hh : 0≤d*S r+s*D r := by
      by_cases hDr : D r<0
      · have hm := hmin r ((hbmem r).mpr ⟨hr,hDr⟩)
        dsimp only [d,s]
        simp only [Int.mul_neg,Int.neg_mul,Int.mul_comm] at hm ⊢
        omega
      · have h₁ := Int.mul_nonneg (Int.le_of_lt hd) (hS r hr)
        have h₂ := Int.mul_nonneg (Int.le_of_lt hs) (show 0≤D r by omega)
        omega
    rw [←hsl r] at hh
    unfold slack at hh
    omega
  have ht' : 0<x' t := by
    have h₁ := Int.mul_pos hd ht
    have h₂ := Int.mul_nonneg (Int.le_of_lt hs) hvt
    dsimp only [x']
    omega
  have hsub : activeRows rows cols A b q x⊆activeRows rows cols A b q' x' := by
    intro r hr
    obtain ⟨hrr,hSr⟩ := (mem_activeRows _ _ _ _ _ _ _).mp hr
    apply (mem_activeRows _ _ _ _ _ _ _).mpr
    refine ⟨hrr,?_⟩
    rw [hsl]
    have hDr : D r=0 := ha r hr
    change d*S r+s*D r=0
    rw [hDr,show S r=0 from hSr]
    simp
  have hi' : i∈activeRows rows cols A b q' x' := by
    apply (mem_activeRows _ _ _ _ _ _ _).mpr
    refine ⟨hir,?_⟩
    rw [hsl]
    dsimp only [d,s]
    simp only [Int.neg_mul,Int.mul_comm]
    omega
  have hiold : i∉activeRows rows cols A b q x := by
    intro hh
    have hz : S i=0 := ((mem_activeRows _ _ _ _ _ _ _).mp hh).2
    omega
  exact ⟨q',x',hf',ht',hsub,i,hi',hiold⟩

theorem positive_full_rank_point (rows cols : List Nat) (A : Nat → Nat → Int)
    (b : Nat → Int) (t : Nat) (hr : rows.Nodup) (hc : cols.Nodup)
    (initial : ∃ q x, Feasible rows cols A b q x ∧ 0<x t)
    (bounded : ∀ q x, Feasible rows cols A b q x →
      ∀ j, j∈cols → 0≤x j ∧ x j≤q) :
    ∃ q x is js, Feasible rows cols A b q x ∧ 0<x t ∧
      Minor A (activeRows rows cols A b q x) cols is js ∧
      cols⊆js ∧ js.length=cols.length := by
  classical
  let P (n : Nat) := ∃ q x, Feasible rows cols A b q x ∧ 0<x t ∧
    (activeRows rows cols A b q x).length=n
  have hinit : ∃ n, n≤rows.length ∧ P n := by
    obtain ⟨q,x,hf,ht⟩ := initial
    exact ⟨(activeRows rows cols A b q x).length,List.length_filter_le _ _,q,x,hf,ht,rfl⟩
  obtain ⟨n,_,⟨q,x,hf,ht,hn⟩,hmax⟩ := bounded_max_exists P rows.length hinit
  rcases full_minor_or_kernel A (activeRows rows cols A b q x) cols hc with hfull | hkernel
  · obtain ⟨is,js,hm,hs,hl⟩ := hfull
    exact ⟨q,x,is,js,hf,ht,hm,hs,hl⟩
  · obtain ⟨v,hv,ha⟩ := hkernel
    obtain ⟨w,hwt,hw,haw⟩ := oriented_kernel cols A (activeRows rows cols A b q x) v t ⟨hv,ha⟩
    obtain ⟨q',x',hf',ht',hsub,i,hi',hiold⟩ :=
      boundary_step rows cols A b q x w t hf ht hwt hw haw bounded
    have hN : (activeRows rows cols A b q x).Nodup := List.Pairwise.filter _ hr
    have hN' : (i::activeRows rows cols A b q x).Nodup := List.nodup_cons.mpr ⟨hiold,hN⟩
    have hS : i::activeRows rows cols A b q x⊆activeRows rows cols A b q' x' := by
      intro j hj
      rcases List.mem_cons.mp hj with he | hmem
      · exact he ▸ hi'
      · exact hsub hmem
    have hlen := PaperFiniteArithmetic.nodup_subset_length _ _ hN' hS
    have hmax' := hmax (activeRows rows cols A b q' x').length
      (List.length_filter_le _ _) ⟨q',x',hf',ht',rfl⟩
    simp only [List.length_cons] at hlen
    omega

end PaperClosedWalkBound
