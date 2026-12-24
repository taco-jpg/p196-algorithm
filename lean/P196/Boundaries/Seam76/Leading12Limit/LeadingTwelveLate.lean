import P196.Boundaries.Seam76.Leading12Limit.LeadingTwelveMiddle

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

private theorem next12_small_large_pair (h s : Nat) (A : List Nat)
    (hh0 : h≤8) (hs0 : 10≤s) (hs1 : s≤18) (hA : ∀ x ∈ A, x≤18) :
    ∃ R, nextSeam 12 (h :: s :: A)=(h+2) :: (s+h-9) :: R := by
  let e := (norm 10 A.reverse 1).2
  let c := (norm 10 A 1).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 1
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hd : h/10=0 := by omega
  have hm0 : h%10=h := by omega
  have sd : s/10=1 := by omega
  have sm : s%10=s-10 := by omega
  have ed : (s+e)/10=1 := by omega
  have hh1 : (h+1)/10=0 := by omega
  have hh2 : (h+1)%10=h+1 := by omega
  have hf := frames_checked ⟨12,by decide⟩
  have hl : lowInlet 12=0 := congrArg Frame.lowIn hf
  have hi : highInlet 12 0=1 := congrArg Frame.highIn hf
  have hm : seamMove 12=0 := congrArg Frame.move hf
  have hp : highLeft 12 0=[2] := congrArg Frame.highLeft0 hf
  have hlo : seamLow 12 (h :: s :: A)=
      (h :: (s-10) :: (norm 10 A 1).1,c) := by
    simp [seamLow,hl,norm,hd,hm0,sd,sm,c]
  have hhi : seamHigh 12 (h :: s :: A)=
      ((norm 10 A.reverse 1).1 ++ [(s+e)%10,h+1],0) := by
    simp only [seamHigh,hi,List.reverse_cons,List.append_assoc]
    rw [norm_append]
    change ((norm 10 A.reverse 1).1 ++ (norm 10 [s,h] e).1,(norm 10 [s,h] e).2)=_
    simp [norm,ed,hh1,hh2]
  let R := List.zipWith (· + ·) ((norm 10 A 1).1 ++ lowHead 12 c)
    ((s+e)%10 :: ((norm 10 A.reverse 1).1.reverse ++ highRight 12 c))
  have hw : middleWindow 12 (h :: s :: A)=(h+2) :: (s+h-9) :: R := by
    unfold middleWindow middleOut
    simp only [hlo,hhi,Prod.fst,Prod.snd,hp,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.cons_append,List.nil_append,List.zipWith_cons_cons]
    change (h+2) :: (s-10+(h+1)) :: R=(h+2) :: (s+h-9) :: R
    rw [show s-10+(h+1)=s+h-9 by omega]
  refine ⟨R.take A.length,?_⟩
  simp only [nextSeam,hm,hw,List.drop_zero,List.length_cons,List.take_succ_cons]

theorem leading12_phase13_prefix (Q : List Nat) (hQ : ∀ x ∈ Q, x≤18)
    (hshape : (∃ G n, 13≤n ∧ n≤18 ∧ Q=5 :: n :: G) ∨
      (∃ G m, 10≤m ∧ m≤12 ∧ Q=4 :: m :: G)) :
    (∃ G s, 9≤s ∧ s≤14 ∧ nextSeam 12 Q=7 :: s :: G) ∨
      (∃ G m, 5≤m ∧ m≤7 ∧ nextSeam 12 Q=6 :: m :: G) := by
  rcases hshape with ⟨G,n,hn0,hn1,rfl⟩ | ⟨G,m,hm0,hm1,rfl⟩
  · have hG : ∀ x ∈ G, x≤18 := by
      intro x hx
      exact hQ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    obtain ⟨R,hr⟩ := next12_small_large_pair 5 n G (by decide) (by omega) hn1 hG
    exact Or.inl ⟨R,n+5-9,by omega,by omega,hr⟩
  · have hG : ∀ x ∈ G, x≤18 := by
      intro x hx
      exact hQ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    obtain ⟨R,hr⟩ := next12_small_large_pair 4 m G (by decide) hm0 (by omega) hG
    exact Or.inr ⟨R,m+4-9,by omega,by omega,hr⟩

private theorem odd13_small_head (h : Nat) (A : List Nat)
    (hh : h≤8) (hA : ∀ x ∈ A, x≤18) :
    ∃ R, oddThirteenOut (h :: A)=(2*h+(norm 10 A.reverse 0).2) :: R := by
  let e := (norm 10 A.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hd : h/10=0 := by omega
  have hm : h%10=h := by omega
  have ed : (h+e)/10=0 := by omega
  have em : (h+e)%10=h+e := by omega
  let R := List.zipWith (· + ·) (norm 10 A 0).1 (norm 10 A.reverse 0).1.reverse
  refine ⟨R,?_⟩
  unfold oddThirteenOut
  simp only [List.reverse_cons,norm_append,norm,Nat.add_zero,hd,hm,Prod.fst,Prod.snd,
    List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,
    List.nil_append,List.zipWith_cons_cons]
  change (h+(h+e)%10) :: R=(2*h+e) :: R
  rw [em,show h+(h+e)=2*h+e by omega]

theorem leading12_phase14_prefix (Q : List Nat) (hQ : ∀ x ∈ Q, x≤18)
    (hshape : (∃ G s, 9≤s ∧ s≤14 ∧ Q=7 :: s :: G) ∨
      (∃ G m, 5≤m ∧ m≤7 ∧ Q=6 :: m :: G)) :
    ∃ R h, (h=12 ∨ h=14 ∨ h=15) ∧ oddThirteenOut Q=h :: R := by
  rcases hshape with ⟨G,s,hs0,hs1,rfl⟩ | ⟨G,m,hm0,hm1,rfl⟩
  · have hA : ∀ x ∈ s :: G, x≤18 := by
      intro x hx
      exact hQ x (List.mem_cons_of_mem _ hx)
    have he := norm_carry_le_one 10 (by decide) (s :: G).reverse 0
      (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
    obtain ⟨R,hr⟩ := odd13_small_head 7 (s :: G) (by decide) hA
    exact ⟨R,14+(norm 10 (s :: G).reverse 0).2,by omega,hr⟩
  · have hA : ∀ x ∈ m :: G, x≤18 := by
      intro x hx
      exact hQ x (List.mem_cons_of_mem _ hx)
    have hG : ∀ x ∈ G, x≤18 := by
      intro x hx
      exact hA x (List.mem_cons_of_mem _ hx)
    have he := norm_carry_le_one 10 (by decide) G.reverse 0
      (fun x hx => hG x (List.mem_reverse.mp hx)) (by decide)
    have he0 : (norm 10 (m :: G).reverse 0).2=0 := by
      rw [List.reverse_cons,norm_append]
      change (m+(norm 10 G.reverse 0).2)/10=0
      omega
    obtain ⟨R,hr⟩ := odd13_small_head 6 (m :: G) (by decide) hA
    exact ⟨R,12,Or.inl rfl,by simpa only [he0,Nat.add_zero] using hr⟩

private theorem next14_large_head (h : Nat) (A : List Nat)
    (hh0 : 10≤h) (hh1 : h≤18) (hA : ∀ x ∈ A, x≤18) :
    ∃ R, nextSeam 14 (h :: A)=(h-2) :: R := by
  let c := (norm 10 A 1).2
  have he := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hd : h/10=1 := by omega
  have hm0 : h%10=h-10 := by omega
  have hf := frames_checked ⟨14,by decide⟩
  have hl : lowInlet 14=0 := congrArg Frame.lowIn hf
  have hi : highInlet 14 0=0 := congrArg Frame.highIn hf
  have hm : seamMove 14=0 := congrArg Frame.move hf
  have hp : highLeft 14 1=[8] := congrArg Frame.highLeft1 hf
  have hlo : seamLow 14 (h :: A)=((h-10) :: (norm 10 A 1).1,c) := by
    simp only [seamLow,hl,norm,Nat.add_zero,hd,hm0,c]
  have hhi : (seamHigh 14 (h :: A)).2=1 := by
    simp only [seamHigh,hi,List.reverse_cons,norm_append,norm,Prod.snd]
    omega
  let R := List.zipWith (· + ·) ((norm 10 A 1).1 ++ lowHead 14 c)
    ((seamHigh 14 (h :: A)).1.reverse ++ highRight 14 c)
  have hw : middleWindow 14 (h :: A)=(h-2) :: R := by
    unfold middleWindow middleOut
    simp only [hlo,hhi,Prod.fst,Prod.snd,hp,List.cons_append,List.nil_append,
      List.zipWith_cons_cons]
    change (h-10+8) :: R=(h-2) :: R
    rw [show h-10+8=h-2 by omega]
  refine ⟨R.take A.length,?_⟩
  simp only [nextSeam,hm,hw,List.drop_zero,List.length_cons,List.take_succ_cons]

theorem leading12_phase15_prefix (Q : List Nat) (hQ : ∀ x ∈ Q, x≤18)
    (hshape : ∃ R h, (h=12 ∨ h=14 ∨ h=15) ∧ Q=h :: R) :
    ∃ R h, (h=10 ∨ h=12 ∨ h=13) ∧ nextSeam 14 Q=h :: R := by
  obtain ⟨A,h,hh,rfl⟩ := hshape
  have hA : ∀ x ∈ A, x≤18 := by
    intro x hx
    exact hQ x (List.mem_cons_of_mem _ hx)
  obtain ⟨R,hr⟩ := next14_large_head h A (by omega) (by omega) hA
  exact ⟨R,h-2,by omega,hr⟩

#print axioms leading12_phase13_prefix
#print axioms leading12_phase14_prefix
#print axioms leading12_phase15_prefix

end N76FlexibleCaps
