import P196.Boundaries.Seam76.Leading12Limit.LeadingTwelvePrefix

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

/-! These are fixed-frame prefix projections. As in LeadingTenTransport,
the unshown remainder is the actual zip window cropped to the source length;
no acceptance or free carry is introduced by that cropping. -/

private theorem next10_small_pair (h s : Nat) (A : List Nat)
    (hh0 : h≤8) (hs : s≤18) (hA : ∀ x ∈ A, x≤18) :
    let e := (norm 10 A.reverse 1).2
    ∃ R, nextSeam 10 (h :: s :: A)=
      (h+6) :: (s%10+h+(s+e)/10) :: R := by
  let e := (norm 10 A.reverse 1).2
  let d := (s+e)/10
  let c := (norm 10 A (s/10)).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 1
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hd : d≤1 := by dsimp [d]; omega
  have dh : h/10=0 := by omega
  have mh : h%10=h := by omega
  have dd : (h+d)/10=0 := by omega
  have dm : (h+d)%10=h+d := by omega
  have hf := frames_checked ⟨10,by decide⟩
  have hl : lowInlet 10=0 := congrArg Frame.lowIn hf
  have hi : highInlet 10 0=1 := congrArg Frame.highIn hf
  have hm : seamMove 10=0 := congrArg Frame.move hf
  have hp : highLeft 10 0=[6] := congrArg Frame.highLeft0 hf
  have hlo : seamLow 10 (h :: s :: A)=
      (h :: s%10 :: (norm 10 A (s/10)).1,c) := by
    simp [seamLow,hl,norm,dh,mh,c]
  have hhi : seamHigh 10 (h :: s :: A)=
      ((norm 10 A.reverse 1).1 ++ [(s+e)%10,h+d],0) := by
    simp only [seamHigh,hi,List.reverse_cons,List.append_assoc]
    rw [norm_append]
    change ((norm 10 A.reverse 1).1 ++ (norm 10 [s,h] e).1,(norm 10 [s,h] e).2)=_
    simp only [norm]
    change ((norm 10 A.reverse 1).1 ++ [(s+e)%10,(h+d)%10],(h+d)/10)=_
    rw [dd,dm]
  let R := List.zipWith (· + ·) ((norm 10 A (s/10)).1 ++ lowHead 10 c)
    ((s+e)%10 :: ((norm 10 A.reverse 1).1.reverse ++ highRight 10 c))
  have hw : middleWindow 10 (h :: s :: A)=(h+6) :: (s%10+h+d) :: R := by
    unfold middleWindow middleOut
    simp only [hlo,hhi,Prod.fst,Prod.snd,hp,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.cons_append,List.nil_append,List.zipWith_cons_cons]
    change (h+6) :: (s%10+(h+d)) :: R=(h+6) :: (s%10+h+d) :: R
    rw [Nat.add_assoc]
  refine ⟨R.take A.length,?_⟩
  change nextSeam 10 (h :: s :: A)=(h+6) :: (s%10+h+d) :: R.take A.length
  simp only [nextSeam,hm,hw,List.drop_zero,List.length_cons,List.take_succ_cons]

private theorem next10_positive9_zero (q : Nat) (F : List Nat)
    (hq : 1≤q) (hF : ∀ x ∈ F, x≤18)
    (he0 : (norm 10 (q :: F).reverse 1).2=0) :
    ∃ G m, 10≤m ∧ m≤18 ∧ nextSeam 10 (5 :: 9 :: q :: F)=11 :: 14 :: m :: G := by
  let e := (norm 10 F.reverse 1).2
  let c := (norm 10 F 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) F.reverse 1
    (fun x hx => hF x (List.mem_reverse.mp hx)) (by decide)
  have qd : (q+e)/10=0 := by
    simpa only [List.reverse_cons,norm_append,norm,Prod.snd] using he0
  have qm : (q+e)%10=q+e := by omega
  have qd0 : q/10=0 := by omega
  have qm0 : q%10=q := by omega
  have hf := frames_checked ⟨10,by decide⟩
  have hl : lowInlet 10=0 := congrArg Frame.lowIn hf
  have hi : highInlet 10 0=1 := congrArg Frame.highIn hf
  have hm : seamMove 10=0 := congrArg Frame.move hf
  have hp : highLeft 10 0=[6] := congrArg Frame.highLeft0 hf
  have hlo : seamLow 10 (5 :: 9 :: q :: F)=
      (5 :: 9 :: q :: (norm 10 F 0).1,c) := by
    simp [seamLow,hl,norm,qd0,qm0,c]
  have hhi : seamHigh 10 (5 :: 9 :: q :: F)=
      ((norm 10 F.reverse 1).1 ++ [q+e,9,5],0) := by
    simp only [seamHigh,hi,List.reverse_cons,List.append_assoc]
    rw [norm_append]
    change ((norm 10 F.reverse 1).1 ++ (norm 10 [q,9,5] e).1,
      (norm 10 [q,9,5] e).2)=_
    simp [norm,qd,qm]
  let R := List.zipWith (· + ·) ((norm 10 F 0).1 ++ lowHead 10 c)
    ((q+e) :: ((norm 10 F.reverse 1).1.reverse ++ highRight 10 c))
  have hw : middleWindow 10 (5 :: 9 :: q :: F)=11 :: 14 :: (q+9) :: R := by
    unfold middleWindow middleOut
    simp [hlo,hhi,hp,R,List.reverse_append]
  refine ⟨R.take F.length,q+9,by omega,by omega,?_⟩
  simp only [nextSeam,hm,hw,List.drop_zero,List.length_cons,List.take_succ_cons]

theorem leading12_phase11_prefix (Q : List Nat) (hQ : ∀ x ∈ Q, x≤18)
    (hshape : (∃ F r, r≤2 ∧ Q=6 :: r :: F) ∨
      (∃ F q, 1≤q ∧ Q=5 :: 9 :: q :: F)) :
    (∃ G s, 6≤s ∧ s≤8 ∧ nextSeam 10 Q=12 :: s :: G) ∨
    (∃ G, nextSeam 10 Q=11 :: 15 :: G) ∨
    (∃ G m, 10≤m ∧ m≤18 ∧ nextSeam 10 Q=11 :: 14 :: m :: G) := by
  rcases hshape with ⟨F,r,hr,rfl⟩ | ⟨F,q,hq,rfl⟩
  · have hF : ∀ x ∈ F, x≤18 := by
      intro x hx
      exact hQ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    have he := norm_carry_le_one 10 (by decide) F.reverse 1
      (fun x hx => hF x (List.mem_reverse.mp hx)) (by decide)
    obtain ⟨G,hg⟩ := next10_small_pair 6 r F (by decide) (by omega) hF
    have rd : (r+(norm 10 F.reverse 1).2)/10=0 := by omega
    have rm : r%10=r := by omega
    exact Or.inl ⟨G,r+6,by omega,by omega,by simpa only [rd,rm,Nat.add_zero] using hg⟩
  · have hF : ∀ x ∈ F, x≤18 := by
      intro x hx
      exact hQ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
    have hqF : ∀ x ∈ q :: F, x≤18 := by
      intro x hx
      exact hQ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    have he := norm_carry_le_one 10 (by decide) (q :: F).reverse 1
      (fun x hx => hqF x (List.mem_reverse.mp hx)) (by decide)
    have h01 : (norm 10 (q :: F).reverse 1).2=0 ∨
        (norm 10 (q :: F).reverse 1).2=1 := by omega
    rcases h01 with h0 | h1
    · exact Or.inr (Or.inr (next10_positive9_zero q F hq hF h0))
    · obtain ⟨G,hg⟩ := next10_small_pair 5 9 (q :: F) (by decide) (by decide) hqF
      exact Or.inr (Or.inl ⟨G,by simpa only [h1] using hg⟩)

private theorem odd_pair_formula (h s : Nat) (A : List Nat) :
    let e := (norm 10 A.reverse 0).2
    ∃ R, oddNineOut (h :: s :: A)=
      ((h+1)%10+(h+(s+e)/10)%10) ::
      ((s+(h+1)/10)%10+(s+e)%10) :: R := by
  refine ⟨List.zipWith (· + ·) (norm 10 A ((s+(h+1)/10)/10)).1
    (norm 10 A.reverse 0).1.reverse,?_⟩
  simp [oddNineOut,List.reverse_cons,List.append_assoc,norm_append,norm]

theorem leading12_phase12_prefix (Q : List Nat) (hQ : ∀ x ∈ Q, x≤18)
    (hshape : (∃ G s, 6≤s ∧ s≤8 ∧ Q=12 :: s :: G) ∨
      (∃ G, Q=11 :: 15 :: G) ∨
      (∃ G m, 10≤m ∧ m≤18 ∧ Q=11 :: 14 :: m :: G)) :
    (∃ G n, 13≤n ∧ n≤18 ∧ oddNineOut Q=5 :: n :: G) ∨
      (∃ G m, 10≤m ∧ m≤12 ∧ oddNineOut Q=4 :: m :: G) := by
  rcases hshape with ⟨G,s,hs0,hs1,rfl⟩ | ⟨G,rfl⟩ | ⟨G,m,hm0,hm1,rfl⟩
  · have hG : ∀ x ∈ G, x≤18 := by
      intro x hx
      exact hQ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    let e := (norm 10 G.reverse 0).2
    have he : e≤1 := norm_carry_le_one 10 (by decide) G.reverse 0
      (fun x hx => hG x (List.mem_reverse.mp hx)) (by decide)
    obtain ⟨R,hr⟩ := odd_pair_formula 12 s G
    have sd : (s+e)/10=0 := by omega
    have sm : (s+e)%10=s+e := by omega
    have sl : (s+1)%10=s+1 := by omega
    change oddNineOut (12 :: s :: G)=
      (3+(12+(s+e)/10)%10) :: ((s+1)%10+(s+e)%10) :: R at hr
    rw [sd,sm,sl] at hr
    exact Or.inl ⟨R,2*s+1+e,by omega,by omega,by simpa only [show s+1+(s+e)=2*s+1+e by omega] using hr⟩
  · have hG : ∀ x ∈ G, x≤18 := by
      intro x hx
      exact hQ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    let e := (norm 10 G.reverse 0).2
    have he : e≤1 := norm_carry_le_one 10 (by decide) G.reverse 0
      (fun x hx => hG x (List.mem_reverse.mp hx)) (by decide)
    obtain ⟨R,hr⟩ := odd_pair_formula 11 15 G
    have sd : (15+e)/10=1 := by omega
    have sm : (15+e)%10=5+e := by omega
    change oddNineOut (11 :: 15 :: G)=
      (2+(11+(15+e)/10)%10) :: (6+(15+e)%10) :: R at hr
    rw [sd,sm] at hr
    exact Or.inr ⟨R,11+e,by omega,by omega,by simpa only [show 6+(5+e)=11+e by omega] using hr⟩
  · have hG : ∀ x ∈ G, x≤18 := by
      intro x hx
      exact hQ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
    have he := norm_carry_le_one 10 (by decide) G.reverse 0
      (fun x hx => hG x (List.mem_reverse.mp hx)) (by decide)
    have he1 : (norm 10 (m :: G).reverse 0).2=1 := by
      rw [List.reverse_cons,norm_append]
      change (m+(norm 10 G.reverse 0).2)/10=1
      omega
    obtain ⟨R,hr⟩ := odd_pair_formula 11 14 (m :: G)
    rw [he1] at hr
    exact Or.inr ⟨R,10,by decide,by decide,by simpa only using hr⟩

#print axioms leading12_phase11_prefix
#print axioms leading12_phase12_prefix

end N76FlexibleCaps
