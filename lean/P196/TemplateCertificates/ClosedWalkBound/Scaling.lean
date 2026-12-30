import P196.TemplateCertificates.ClosedWalkBound.Faces

/-! Scaling an active point by its nonzero integral determinant gives a
small integral point, with every original inequality and strict coordinate
preserved. -/

namespace PaperClosedWalkBound

theorem sumOn_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    sumOn xs (fun x => sumOn ys (f x))=sumOn ys (fun y => sumOn xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [sumOn,sumOn_zero]
  | cons a as ih => simp only [sumOn,ih,sumOn_add]

theorem sumOn_same_members {α : Type} [DecidableEq α]
    (xs ys : List α) (hx : xs.Nodup) (hy : ys.Nodup)
    (hxy : xs⊆ys) (hyx : ys⊆xs) (f : α → Int) : sumOn xs f=sumOn ys f := by
  have hl : sumOn xs f=sumOn xs (fun x => sumOn ys (fun y => if x=y then f x else 0)) := by
    apply sumOn_congr
    intro x hx'
    have hh := sumOn_single ys hy x (f x)
    rw [if_pos (hxy hx')] at hh
    simpa only [eq_comm] using hh.symm
  rw [hl,sumOn_swap]
  apply sumOn_congr
  intro y hy'
  rw [sumOn_congr _ _ (fun x => if x=y then f y else 0)]
  · rw [sumOn_single _ hx,if_pos (hyx hy')]
  · intro x _
    by_cases he : x=y
    · subst x; rfl
    · simp only [if_neg he]

theorem dotOn_scaled (cols : List Nat) (a x z : Nat → Int) (q K : Int)
    (h : ∀ j, j∈cols → q*z j=K*x j) :
    q*dotOn cols a z=K*dotOn cols a x := by
  unfold dotOn
  rw [←sumOn_scale,←sumOn_scale]
  apply sumOn_congr
  intro j hj
  calc
    q*(a j*z j)=a j*(q*z j) := by ac_rfl
    _=a j*(K*x j) := by rw [h j hj]
    _=K*(a j*x j) := by ac_rfl

theorem determinant_scaling (rows cols : List Nat) (A : Nat → Nat → Int)
    (b : Nat → Int) (q : Int) (x : Nat → Int) (is js : List Nat)
    (hc : cols.Nodup)
    (hf : Feasible rows cols A b q x)
    (hm : Minor A (activeRows rows cols A b q x) cols is js)
    (hcover : cols⊆js) :
    ∃ z : Nat → Int,
      (∀ j, j∈cols → q*z j=((det A is js).natAbs:Int)*x j) ∧
      Feasible rows cols A b ((det A is js).natAbs:Int) z := by
  let K := (det A is js).natAbs
  have hK : 0<(K:Int) := by have hh:=Int.natAbs_pos.mpr hm.nonzero; omega
  have he (r : Nat) (hr : r∈is) : sumOn js (fun c => A r c*x c)=q*b r := by
    have ha := hm.rows_subset hr
    have hz := ((mem_activeRows _ _ _ _ _ _ _).mp ha).2
    rw [sumOn_same_members js cols hm.cols_nodup hc hm.cols_subset hcover]
    unfold slack dotOn at hz
    omega
  have hd (j : Nat) (hj : j∈cols) : q∣(K:Int)*x j := by
    have hh := cramer_divisibility A is js x b q hm.cols_nodup he j (hcover hj)
    rcases Int.natAbs_eq (det A is js) with hpos | hneg
    · rw [hpos] at hh
      exact hh
    · rw [hneg,Int.neg_mul] at hh
      exact Int.dvd_neg.mp hh
  let z := fun j => ((K:Int)*x j)/q
  have hs (j : Nat) (hj : j∈cols) : q*z j=(K:Int)*x j :=
    Int.mul_ediv_cancel_of_dvd (hd j hj)
  refine ⟨z,hs,⟨hK,?_⟩⟩
  intro r hr
  have hi := Int.mul_le_mul_of_nonneg_left (hf.2 r hr) (Int.le_of_lt hK)
  have hz := dotOn_scaled cols (A r) x z q K hs
  have heq : (K:Int)*(q*b r)=q*((K:Int)*b r) := by ac_rfl
  rw [heq,←hz] at hi
  exact Int.le_of_mul_le_mul_left hi hf.1

theorem small_integer_point (rows cols : List Nat) (A : Nat → Nat → Int)
    (b : Nat → Int) (t M : Nat) (hr : rows.Nodup) (hc : cols.Nodup)
    (ht : t∈cols)
    (hA : ∀ r, r∈rows → ∀ j, j∈cols → (A r j).natAbs≤M)
    (initial : ∃ q x, Feasible rows cols A b q x ∧ 0<x t)
    (bounded : ∀ q x, Feasible rows cols A b q x →
      ∀ j, j∈cols → 0≤x j ∧ x j≤q) :
    ∃ K : Nat, ∃ z : Nat → Int,
      0<K ∧ K≤(cols.length*M)^cols.length ∧
      Feasible rows cols A b (K:Int) z ∧ 0<z t := by
  obtain ⟨q,x,is,js,hf,htx,hm,hcover,hlen⟩ :=
    positive_full_rank_point rows cols A b t hr hc initial bounded
  obtain ⟨z,hs,hz⟩ := determinant_scaling rows cols A b q x is js hc hf hm hcover
  have hK : 0<(det A is js).natAbs := Int.natAbs_pos.mpr hm.nonzero
  have hbound := determinant_power_bound A is js M hm.square (by
    intro r hr j hj
    exact hA r (((mem_activeRows _ _ _ _ _ _ _).mp (hm.rows_subset hr)).1)
      j (hm.cols_subset hj))
  rw [hm.square,hlen] at hbound
  refine ⟨(det A is js).natAbs,z,hK,hbound,hz,?_⟩
  have hprod := Int.mul_pos (show 0<((det A is js).natAbs:Int) by omega) htx
  rw [←hs t ht] at hprod
  apply Int.lt_of_mul_lt_mul_left (a:=q) (b:=0) (c:=z t) _ (Int.le_of_lt hf.1)
  simpa only [Int.mul_zero] using hprod

end PaperClosedWalkBound
