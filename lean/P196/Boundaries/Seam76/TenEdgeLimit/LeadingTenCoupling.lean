import P196.Boundaries.Seam76.TenEdgeLimit.LeadingTenTransport

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-- At phase11 the larger possible output head forces a small adjacent
coefficient. The two alternatives use the same actual reversed normalization. -/
theorem odd11_coupled_prefix (s : Nat) (A : List Nat)
    (hs0 : 7≤s) (hs1 : s≤10) (hA : ∀ x ∈ A, x≤18) :
    (∃ R, oddNineOut (11 :: s :: A)=3 :: R) ∨
      (∃ R m, m≤2 ∧ oddNineOut (11 :: s :: A)=4 :: m :: R) := by
  let e := (norm 10 A.reverse 0).2
  let c := (s+1)/10
  let d := (s+e)/10
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hd : d≤1 := by dsimp [d]; omega
  have dd : (11+d)/10=1 := by omega
  have dm : (11+d)%10=1+d := by omega
  have hlo : norm 10 (11 :: s :: A) 1=
      (2 :: (s+1)%10 :: (norm 10 A c).1,(norm 10 A c).2) := rfl
  have hhi : norm 10 (11 :: s :: A).reverse 0=
      ((norm 10 A.reverse 0).1 ++ [(s+e)%10,1+d],1) := by
    simp only [List.reverse_cons,List.append_assoc]
    rw [norm_append]
    change ((norm 10 A.reverse 0).1 ++ (norm 10 [s,11] e).1,
      (norm 10 [s,11] e).2)=_
    simp only [norm]
    change ((norm 10 A.reverse 0).1 ++ [(s+e)%10,(11+d)%10],(11+d)/10)=_
    rw [dd,dm]
  let F := List.zipWith (· + ·) (norm 10 A c).1 (norm 10 A.reverse 0).1.reverse
  let m := (s+1)%10+(s+e)%10
  have hform : oddNineOut (11 :: s :: A)=(3+d) :: m :: F := by
    unfold oddNineOut
    rw [hlo,hhi]
    simp only [Prod.fst,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.zipWith_cons_cons]
    change (2+(1+d)) :: m :: F=(3+d) :: m :: F
    rw [show 2+(1+d)=3+d by omega]
  have hd01 : d=0 ∨ d=1 := by omega
  rcases hd01 with hd0 | hd1
  · exact Or.inl ⟨m :: F,by simpa only [hd0,Nat.add_zero] using hform⟩
  · have hm : m≤2 := by dsimp [d] at hd1; dsimp [m]; omega
    exact Or.inr ⟨F,m,hm,by simpa only [hd1] using hform⟩

private theorem odd13_head5 (A : List Nat) (hA : ∀ x ∈ A, x≤18) :
    ∃ R h, 10≤h ∧ h≤12 ∧ oddThirteenOut (5 :: A)=h :: R := by
  let e := (norm 10 A.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have ed : (5+e)/10=0 := by omega
  have em : (5+e)%10=5+e := by omega
  have hlo : norm 10 (5 :: A) 0=(5 :: (norm 10 A 0).1,(norm 10 A 0).2) := rfl
  have hhi : norm 10 (5 :: A).reverse 0=
      ((norm 10 A.reverse 0).1 ++ [5+e],0) := by
    rw [List.reverse_cons,norm_append]
    change ((norm 10 A.reverse 0).1 ++ [(5+e)%10],(5+e)/10)=_
    rw [ed,em]
  let R := List.zipWith (· + ·) (norm 10 A 0).1 (norm 10 A.reverse 0).1.reverse
  refine ⟨R,10+e,by omega,by omega,?_⟩
  unfold oddThirteenOut
  rw [hlo,hhi]
  simpa [R,List.reverse_append,Nat.add_assoc] using
    (show (5+(5+e)) :: R=(10+e) :: R by congr 1 <;> omega)

private theorem odd13_head6_small (m : Nat) (A : List Nat)
    (hm : m≤6) (hA : ∀ x ∈ A, x≤18) :
    ∃ R, oddThirteenOut (6 :: m :: A)=12 :: R := by
  let e := (norm 10 A.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have md : m/10=0 := by omega
  have mm : m%10=m := by omega
  have ed : (m+e)/10=0 := by omega
  have em : (m+e)%10=m+e := by omega
  have hlo : norm 10 (6 :: m :: A) 0=
      (6 :: m :: (norm 10 A 0).1,(norm 10 A 0).2) := by
    simp [norm,md,mm]
  have hhi : norm 10 (6 :: m :: A).reverse 0=
      ((norm 10 A.reverse 0).1 ++ [m+e,6],0) := by
    simp only [List.reverse_cons,List.append_assoc]
    rw [norm_append]
    change ((norm 10 A.reverse 0).1 ++ (norm 10 [m,6] e).1,
      (norm 10 [m,6] e).2)=_
    simp [norm,ed,em]
  refine ⟨(m+(m+e)) :: List.zipWith (· + ·)
    (norm 10 A 0).1 (norm 10 A.reverse 0).1.reverse,?_⟩
  unfold oddThirteenOut
  rw [hlo,hhi]
  simp [List.reverse_append]

/-- The coupled phase12 alternatives survive its actual moving-window
successor and the phase13 normalization as heads only10..12. -/
theorem coupled12_next13_prefix (Q : List Nat)
    (hQ : ∀ x ∈ Q, x≤18)
    (hnext : ∀ x ∈ nextSeam 12 Q, x≤18)
    (hshape : (∃ R, Q=3 :: R) ∨ (∃ R m, m≤2 ∧ Q=4 :: m :: R)) :
    ∃ R h, 10≤h ∧ h≤12 ∧ oddThirteenOut (nextSeam 12 Q)=h :: R := by
  rcases hshape with ⟨A,rfl⟩ | ⟨A,m,hm,rfl⟩
  · have hA : ∀ x ∈ A, x≤18 := by
      intro x hx
      exact hQ x (List.mem_cons_of_mem _ hx)
    obtain ⟨D,hd⟩ := phase12_small_prefix 3 A (by decide) hA
    have hD : ∀ x ∈ D, x≤18 := by
      intro x hx
      apply hnext x
      rw [hd]
      exact List.mem_cons_of_mem _ hx
    rw [hd]
    exact odd13_head5 D hD
  · have hA : ∀ x ∈ A, x≤18 := by
      intro x hx
      exact hQ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    obtain ⟨D,hd⟩ := phase12_prefix4_small m A hm hA
    have hD : ∀ x ∈ D, x≤18 := by
      intro x hx
      apply hnext x
      rw [hd]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    obtain ⟨R,hr⟩ := odd13_head6_small (m+4) D (by omega) hD
    exact ⟨R,12,by decide,by decide,by rw [hd,hr]⟩

#print axioms odd11_coupled_prefix
#print axioms coupled12_next13_prefix

end N76FlexibleCaps
