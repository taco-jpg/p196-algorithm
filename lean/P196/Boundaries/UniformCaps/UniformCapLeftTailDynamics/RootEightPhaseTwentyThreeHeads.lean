import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenHeads

/-! Shared phase21--29 head states. The phase21 head-seven premise is
essential: the complete phase22 image supplies the lower bound at23
before the accepted phase25/27/29 relation is pulled back through24.
Every carry below is the exit of the indicated actual word. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTwentyPrefix PhaseTwentyFourPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem reverse_digits_cons (a : Nat) (A : List Nat) (c : Nat) :
    (digits (a::A).reverse c).reverse=
      (a+exitCarry A.reverse c)%10::(digits A.reverse c).reverse := by
  simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]

/-- The complete image, including its terminal coefficient, bounds the
first unconsumed coefficient. A singleton source is handled separately. -/
theorem phase22_fifteen_image_head_lower
    (D Z : List Nat) (hD : bounded D) (hhead : D.headD 0=15)
    (hmap : phase22Prefix D=10::Z) : 5≤Z.headD 0 := by
  cases D with
  | nil =>
    change (0:Nat)=15 at hhead
    exact False.elim ((by decide : (0:Nat)≠15) hhead)
  | cons a R =>
    have ha : a=15 := by simpa only [List.headD_cons] using hhead
    subst a
    cases R with
    | nil =>
      have he := congrArg (fun L : List Nat => L.tail.headD 0) hmap
      change (11:Nat)=Z.headD 0 at he
      omega
    | cons r T =>
      have hR : bounded (r::T) := by
        intro x hx
        exact hD x (List.mem_cons_of_mem 15 hx)
      let q := exitCarry (r::T).reverse 1
      have hq : q≤1 := exit_bound (r::T).reverse 1 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
      have hm : (15+q)%10=5+q := by omega
      have hhi : (digits (15::r::T).reverse 1).reverse=
          (15+q)%10::(digits (r::T).reverse 1).reverse :=
        reverse_digits_cons 15 (r::T) 1
      have he := congrArg (fun L : List Nat => L.tail.headD 0) hmap
      have he' : (r+1)%10+(15+q)%10=Z.headD 0 := by
        simpa only [phase22Prefix,hhi,digits,List.cons_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
          Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using he
      rw [hm] at he'
      omega

private theorem phase21_seven_forces_phase23_lower
    (Q : Nat → List Nat) (W : List Nat)
    (h20 : PhaseTwentyTwentyThreeTrace Q W) (h21 : (Q 21).headD 0=7) :
    5≤(Q 23).headD 0 := by
  rcases h20 with ⟨_,_,_,_,h22,_,_,hD,hm22,_,hheads⟩
  have hc : exitCarry (Q 21).tail.reverse 1=1 := by
    rcases hheads with ⟨h3,_⟩|⟨_,h1⟩
    · exact False.elim ((by decide : (7:Nat)≠3) (h21.symm.trans h3))
    · exact h1
  have hdhead : (Q 22).headD 0=15 := by
    cases he : Q 21 with
    | nil =>
      have hz : (0:Nat)=7 := by simpa only [he,List.headD_nil] using h21
      exact False.elim ((by decide : (0:Nat)≠7) hz)
    | cons a T =>
      have ha : a=7 := by simpa only [he,List.headD_cons] using h21
      have ht : exitCarry T.reverse 1=1 := by
        simpa only [he,List.tail_cons] using hc
      rw [h22,he,aligned_cons]
      simp only [List.headD_cons,ha,ht,Nat.add_zero,
        Nat.reduceAdd,Nat.reduceMod]
  exact phase22_fifteen_image_head_lower (Q 22) (Q 23) hD hdhead hm22

abbrev PhaseTwentyThreeHeadState (p c b d a k z : Nat) : Prop :=
  (p,c,b,d,a,k,z)∈
    ([(6,0,5,1,1,0,10),(6,1,6,1,3,0,14),
      (7,0,7,1,5,1,10),(7,1,8,1,7,1,14)] :
      List (Nat × Nat × Nat × Nat × Nat × Nat × Nat))

private theorem phase24_head_state_scalar
    (p c u q b d a k z : Nat)
    (hp5 : 5≤p) (hc : c≤1) (hq : q≤1) (hu18 : u≤18)
    (hz : (p+c)/10=0)
    (hu : u=(p+1)%10+(p+c)%10)
    (he : b=u%10+1+(u+q)/10)
    (hs : PhaseTwentyFiveHeadState b d a k z) (hne : z≠9) :
    PhaseTwentyThreeHeadState p c b d a k z := by
  have hp9 : p≤9 := by omega
  have hb : b≤8 := by
    have ht := hs
    simp only [PhaseTwentyFiveHeadState,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at ht
    rcases ht with ⟨rfl,_,_,_,_⟩|⟨rfl,_,_,_,_⟩|⟨rfl,_,_,_,_⟩|
      ⟨rfl,_,_,_,_⟩|⟨rfl,_,_,_,_⟩|⟨rfl,_,_,_,_⟩ <;> omega
  have hp8 : p≤8 := by
    by_cases h9 : p=9
    · have hc0 : c=0 := by omega
      have hu9 : u=9 := by
        simpa only [h9,hc0,Nat.reduceAdd,Nat.reduceMod] using hu
      rw [hu9] at he
      omega
    · omega
  have hm0 : (p+1)%10=p+1 := Nat.mod_eq_of_lt (by omega)
  have hm1 : (p+c)%10=p+c := Nat.mod_eq_of_lt (by omega)
  have hulin : u=2*p+1+c := by
    rw [hm0,hm1] at hu
    omega
  have hu11 : 11≤u := by omega
  simp only [PhaseTwentyFiveHeadState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hs
  rcases hs with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact False.elim (hne rfl)
  · have hp : u=4 ∨ u=13 := phase30_digit_preimage u q 4 hu18 hq
      (by decide) (Or.inl (by omega))
    have hu13 : u=13 := by omega
    have hp6 : p=6 := by omega
    have hc0 : c=0 := by omega
    simp [PhaseTwentyThreeHeadState,hp6,hc0]
  · have hp : u=5 ∨ u=14 := phase30_digit_preimage u q 5 hu18 hq
      (by decide) (Or.inl (by omega))
    have hu14 : u=14 := by omega
    have hp6 : p=6 := by omega
    have hc1 : c=1 := by omega
    simp [PhaseTwentyThreeHeadState,hp6,hc1]
  · exact False.elim (hne rfl)
  · have hp : u=6 ∨ u=15 := phase30_digit_preimage u q 6 hu18 hq
      (by decide) (Or.inl (by omega))
    have hu15 : u=15 := by omega
    have hp7 : p=7 := by omega
    have hc0 : c=0 := by omega
    simp [PhaseTwentyThreeHeadState,hp7,hc0]
  · have hp : u=7 ∨ u=16 := phase30_digit_preimage u q 7 hu18 hq
      (by decide) (Or.inl (by omega))
    have hu16 : u=16 := by omega
    have hp7 : p=7 := by omega
    have hc1 : c=1 := by omega
    simp [PhaseTwentyThreeHeadState,hp7,hc1]

private theorem phase24_correlated_head_states
    (P D A : List Nat) (a k z : Nat)
    (hP : bounded P) (hD : bounded D) (hlo : 5≤P.headD 0)
    (hr : exitCarry P.reverse 1=0)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned P 1 1)
    (hmap : phase24Prefix D=A++[4]) (hAne : A≠[])
    (hs : PhaseTwentyFiveHeadState (A.headD 0)
      (exitCarry A.tail.reverse 0) a k z) (hne : z≠9) :
    PhaseTwentyThreeHeadState (P.headD 0) (exitCarry P.tail.reverse 1)
      (A.headD 0) (exitCarry A.tail.reverse 0) a k z := by
  cases P with
  | nil =>
    change 5≤(0:Nat) at hlo
    omega
  | cons p T =>
    change 5≤p at hlo
    have hT : bounded T := by
      intro x hx
      exact hP x (List.mem_cons_of_mem p hx)
    let c := exitCarry T.reverse 1
    have hc : c≤1 := exit_bound T.reverse 1 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    have hz : (p+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hr
    let u := (p+1)%10+(p+c)%10
    let R := N152CarrySeparation.NeutralRunInverse.aligned T ((p+1)/10) 1
    let q := exitCarry R.reverse 0
    have hDword : D=u::R := by simpa only [aligned_cons] using hDform
    have hu18 : u≤18 := hD u (by rw [hDword]; simp)
    have hR : bounded R := by
      intro x hx
      exact hD x (by rw [hDword]; exact List.mem_cons_of_mem u hx)
    have hq : q≤1 := exit_bound R.reverse 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
    have hDr : exitCarry (u::R).reverse 0=(u+q)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,q]
    cases A with
    | nil => exact False.elim (hAne rfl)
    | cons b S =>
      have hh := congrArg (fun L : List Nat => L.headD 0) hmap
      rw [hDword] at hh
      change u%10+(1+exitCarry (u::R).reverse 0)=b at hh
      rw [hDr] at hh
      have he : b=u%10+1+(u+q)/10 := by omega
      change PhaseTwentyFiveHeadState b (exitCarry S.reverse 0) a k z at hs
      exact phase24_head_state_scalar p c u q b (exitCarry S.reverse 0) a k z
        hlo hc hq hu18 hz rfl he hs hne

/-- The head-seven lower bound and the later head-nine exclusion are
joined on one Q. The original full-word trace premises remain explicit. -/
theorem phase21_twenty_nine_correlated_head_states
    (Q : Nat → List Nat) (W : List Nat)
    (h20 : PhaseTwentyTwentyThreeTrace Q W)
    (h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23))
    (h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27))
    (h21 : (Q 21).headD 0=7) (h29 : (Q 29).headD 0≠9) :
    PhaseTwentyThreeHeadState ((Q 23).headD 0)
      (exitCarry (Q 23).tail.reverse 1)
      ((Q 25).headD 0) (exitCarry (Q 25).tail.reverse 0)
      ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1)
      ((Q 29).headD 0) := by
  have hlo := phase21_seven_forces_phase23_lower Q W h20 h21
  have hs := phase25_twenty_nine_head_states Q h23 h27
  rcases h23 with ⟨hP,_,_,hrP,_,h24,hD,hm24,_,_,_,_,_,_,_,hAne,_⟩
  exact phase24_correlated_head_states (Q 23) (Q 24) (Q 25)
    ((Q 27).headD 0) (exitCarry (Q 27).tail.reverse 1) ((Q 29).headD 0)
    hP hD hlo hrP h24 hm24 hAne hs h29

#print axioms phase22_fifteen_image_head_lower
#print axioms phase21_twenty_nine_correlated_head_states
end UniformCapLeftTailDynamics
