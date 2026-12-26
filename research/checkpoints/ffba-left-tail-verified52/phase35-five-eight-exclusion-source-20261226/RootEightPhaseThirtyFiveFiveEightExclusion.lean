import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveCoupledTrace

/-! The same phase35 J and phase37 S obey both complete terminal maps.
The actual phase39 following outlet removes the J-head-eight case under s=5. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEightSixteenPrefix
open PhaseThirtyThreeTwelveSources PhaseThirtyThreeTwelveTerminalSources
open PhaseThirtyThreeTwelveFortyFiveHeads PhaseThirtyThreeTwelveCoupledTrace
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFiveFiveEightExclusion

private theorem reverse_zero_head (A : List Nat)
    (h : exitCarry A.reverse 1=0) : A.headD 0≤9 := by
  cases A with
  | nil => decide
  | cons a A =>
    have hd : (a+exitCarry A.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using h
    change a≤9
    omega

private theorem phase8_second_cell (a b : Nat) (A : List Nat) :
    (phase8Prefix (a::b::A) 8).tail.headD 0=
      (b+(a+1)/10)%10+(a+exitCarry (b::A).reverse 0)%10 := by
  have hh := ffba_twelve_nine_nine_reverse_digits_cons a (b::A) 0
  unfold phase8Prefix
  rw [hh]
  simp only [digits,List.cons_append,List.zipWith_cons_cons,
    List.tail_cons,List.headD_cons]

private theorem phase36_second_cell (a b : Nat) (A : List Nat) :
    (phase36AfterFourteen (a::b::A)).tail.headD 0=
      (b+(a+1)/10)%10+(a+exitCarry (b::A).reverse 0)%10 := by
  have hh := ffba_twelve_nine_nine_reverse_digits_cons a (b::A) 0
  unfold phase36AfterFourteen
  rw [hh]
  simp only [digits,List.cons_append,List.zipWith_cons_cons,
    List.tail_cons,List.headD_cons]

private theorem late_head_sum_scalar (a n r w : Nat)
    (hwlo : 6≤w) (hwhi : w≤7) (hn : n≤1) (hr : r≤1)
    (hsource : (a+n)/10=0) (hbounded : 2*a+n≤18)
    (hcell : (2*a+n+1)%10+(2*w+(2*a+n+r)/10)%10≤9) :
    a+w≤13 := by
  by_cases hsum : a+w≤13
  · exact hsum
  · have ha9 : a≤9 := by omega
    have ha7 : 7≤a := by omega
    have hm14 : 14≤2*a+n := by omega
    have hq : (2*a+n+r)/10=1 := by omega
    have hm : (2*a+n+1)%10=2*a+n-9 := by omega
    have hw : (2*w+1)%10=2*w-9 := by omega
    rw [hq,hm,hw] at hcell
    omega

/-- The actual aligned word and complete phase38 map, together with the
actual following outlet of L, bound the first cell of the same S. -/
theorem phase38_six_seven_suffix_bound
    (S R L : List Nat) (w : Nat)
    (hwlo : 6≤w) (hwhi : w≤7)
    (hS : bounded S) (hR : bounded R)
    (hSr : exitCarry S.reverse 0=0)
    (hRword : R=aligned (w::S) 0 0)
    (hLword : L=phase8Prefix R 8)
    (hLr : exitCarry L.tail.reverse 1=0) :
    S.headD 0+w≤13 := by
  cases S with
  | nil =>
    simp only [List.headD_nil,Nat.zero_add]
    omega
  | cons a A =>
    have hA : bounded A := by
      intro x hx
      exact hS x (List.mem_cons_of_mem a hx)
    let n := exitCarry A.reverse 0
    have hn : n≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have hsource : (a+n)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,n] using hSr
    have ha10 : a<10 := by omega
    have han10 : a+n<10 := by omega
    have ham : a%10=a := Nat.mod_eq_of_lt ha10
    have hanm : (a+n)%10=a+n := Nat.mod_eq_of_lt han10
    have had : a/10=0 := Nat.div_eq_of_lt ha10
    let I := aligned A 0 0
    have hlin : a+(a+n)=2*a+n := by omega
    have hG : aligned (a::A) 0 0=(2*a+n)::I := by
      have hg := aligned_cons a A 0 0
      change aligned (a::A) 0 0=
        (a%10+(a+n)%10)::aligned A (a/10) 0 at hg
      simpa only [ham,hanm,had,hlin,I] using hg
    have hwm : w%10=w := Nat.mod_eq_of_lt (by omega)
    have hwd : w/10=0 := Nat.div_eq_of_lt (by omega)
    have hRfirst : aligned (w::a::A) 0 0=(2*w)::aligned (a::A) 0 0 := by
      simpa only [hSr,Nat.add_zero,hwm,hwd,Nat.two_mul]
        using aligned_cons w (a::A) 0 0
    have hRfull : R=(2*w)::(2*a+n)::I :=
      hRword.trans (hRfirst.trans (congrArg (List.cons (2*w)) hG))
    have hm : 2*a+n≤18 := by
      apply hR
      rw [hRfull]
      exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    have hI : bounded I := by
      intro x hx
      apply hR x
      rw [hRfull]
      exact List.mem_cons_of_mem (2*w) (List.mem_cons_of_mem (2*a+n) hx)
    let r := exitCarry I.reverse 0
    have hr : r≤1 := exit_bound I.reverse 0 (by decide)
      (fun x hx => hI x (List.mem_reverse.mp hx))
    have hGr : exitCarry ((2*a+n)::I).reverse 0=(2*a+n+r)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,r]
    have hlow : (2*w+1)/10=1 := by omega
    have hLhead : L.tail.headD 0=
        (2*a+n+1)%10+(2*w+(2*a+n+r)/10)%10 := by
      rw [hLword,hRfull,phase8_second_cell,hlow,hGr]
    have hcell : (2*a+n+1)%10+(2*w+(2*a+n+r)/10)%10≤9 := by
      rw [← hLhead]
      exact reverse_zero_head L.tail hLr
    have hp := late_head_sum_scalar a n r w hwlo hwhi hn hr hsource hm hcell
    simpa only [List.headD_cons] using hp

/-- The complete phase36 terminal4 equation retains the low inlet1 after
peeling the first aligned cell. Even an empty S cannot realize J.head=8. -/
theorem phase36_five_eight_incompatible
    (J S R L : List Nat) (w : Nat)
    (hJ : bounded J) (hM : bounded (aligned (5::J) 0 1))
    (hS : bounded S) (hR : bounded R)
    (hwlo : 6≤w) (hwhi : w≤7)
    (hmap : phase36AfterFourteen (aligned (5::J) 0 1)=(w::S)++[4])
    (hSr : exitCarry S.reverse 0=0)
    (hRword : R=aligned (w::S) 0 0)
    (hLword : L=phase8Prefix R 8)
    (hLr : exitCarry L.tail.reverse 1=0) :
    J.headD 0≠8 := by
  intro h8
  cases J with
  | nil =>
    have hbad : (0:Nat)=8 := by simpa only [List.headD_nil] using h8
    omega
  | cons a A =>
    have ha : a=8 := by simpa only [List.headD_cons] using h8
    subst a
    have hA : bounded A := by
      intro x hx
      exact hJ x (List.mem_cons_of_mem 8 hx)
    let f := exitCarry A.reverse 1
    have hf : f≤1 := exit_bound A.reverse 1 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
    have h8d : (8+f)/10=0 := Nat.div_eq_of_lt (by omega)
    have h8m : (8+f)%10=8+f := Nat.mod_eq_of_lt (by omega)
    have hJr : exitCarry (8::A).reverse 1=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,f] using h8d
    let I := aligned A 0 1
    have hlin : 8+(8+f)=16+f := by omega
    have hG : aligned (8::A) 0 1=(16+f)::I := by
      have hg := aligned_cons 8 A 0 1
      change aligned (8::A) 0 1=(8+(8+f)%10)::aligned A 0 1 at hg
      simpa only [h8m,hlin,I] using hg
    have hMword : aligned (5::8::A) 0 1=10::(16+f)::I := by
      simpa only [hJr,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,hG] using aligned_cons 5 (8::A) 0 1
    have hI : bounded I := by
      intro x hx
      apply hM x
      rw [hMword]
      exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem (16+f) hx)
    have hi : exitCarry I.reverse 0≤1 := exit_bound I.reverse 0 (by decide)
      (fun x hx => hI x (List.mem_reverse.mp hx))
    have hGr : exitCarry ((16+f)::I).reverse 0=1 := by
      have hq : (16+f+exitCarry I.reverse 0)/10=1 := by omega
      simpa only [List.reverse_cons,exit_append,exitCarry] using hq
    have hmod : (16+f+1)%10=7+f := by omega
    have hsecond : (phase36AfterFourteen (10::(16+f)::I)).tail.headD 0=8+f := by
      rw [phase36_second_cell,hGr]
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      rw [hmod]
      omega
    have hs : (S++[4]).headD 0=8+f := by
      have hh := congrArg (fun X : List Nat => X.tail.headD 0) hmap
      rw [hMword,hsecond] at hh
      simpa only [List.cons_append,List.tail_cons] using hh.symm
    have hbound := phase38_six_seven_suffix_bound S R L w
      hwlo hwhi hS hR hSr hRword hLword hLr
    cases S with
    | nil =>
      have hbad : (4:Nat)=8+f := by
        simpa only [List.nil_append,List.headD_cons] using hs
      omega
    | cons s S =>
      have hshead : s=8+f := by
        simpa only [List.cons_append,List.headD_cons] using hs
      have hsum : s+w≤13 := by simpa only [List.headD_cons] using hbound
      omega

private theorem five_head_upper (w e : Nat) (he : e≤1)
    (hw : w=10+e-4) : w≤7 := by omega

/-- All eleven accepted coupled predicates remain present. The added
implication refers to the literal third cell of the original Q35 word. -/
theorem returning_phase35_five_third_not_eight
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧
      ((Q 35).tail.headD 0=5 → (Q 35).tail.tail.headD 0≠8) := by
  have hkeep := returning_phase33_head12_complete_coupling Q h
  refine ⟨hkeep,?_⟩
  intro hfive
  have hcopy := hkeep
  obtain ⟨h12,h3138,h3740,h40,h4145,h4650,h46inner,hpre,
    hterminal,hlate,hcoupling⟩ := hcopy
  obtain ⟨T,h33,hT,hTr,hTf,hterms⟩ := hterminal
  obtain ⟨b,K,u,L0,s,J,V,hTb,hK,hKne,hL0word,hL0,h34,h35,hJ,hJne,
    hsourceRows,hKf,hJf,h36,h37,hV,hVne,hVtailne,hVhead,hVlo,hVhi,
    hVr,hVnine,hcut34,hcut36,_⟩ := hterms
  have hs5 : s=5 := by
    simpa only [h35,List.tail_cons,List.headD_cons] using hfive
  subst s
  have hVsplit : ∃ w S, V=w::S := by
    cases V with
    | nil => exact False.elim (hVne rfl)
    | cons w S => exact ⟨w,S,rfl⟩
  obtain ⟨w,S,hVword⟩ := hVsplit
  have hwlo : 6≤w := by
    simpa only [hVword,List.headD_cons] using hVlo
  have he : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hw : w=10+exitCarry J.reverse 1-4 := by
    simpa only [hVword,List.headD_cons,Nat.reduceMul] using hVhead
  have hwhi : w≤7 := five_head_upper w (exitCarry J.reverse 1) he hw
  have hS : bounded S := by
    intro x hx
    apply hV x
    rw [hVword]
    exact List.mem_cons_of_mem w hx
  obtain ⟨hSrQ,hrowsLate,h43,h43r,h44,h44r,h43word,h44word,
    hk,hqd,hf,hqy⟩ := hlate
  have hSr : exitCarry S.reverse 0=0 := by
    simpa only [h37,hVword,List.tail_cons] using hSrQ
  have h39zero : exitCarry (Q 39).tail.reverse 1=0 := by
    rw [hfive] at hk
    simpa only [Nat.reduceSub] using hk
  obtain ⟨V0,R,P,h37old,hV0,hV0ne,hV0f,hV0r,hRword,hR,h38,
    hPword,hP,h39,_⟩ := h3740
  have hsame : V0=V := (List.cons.inj (h37old.symm.trans h37)).2
  subst V0
  have hRactual : R=aligned (w::S) 0 0 := by
    simpa only [hVword] using hRword
  have hPr : exitCarry P.tail.reverse 1=0 := by
    simpa only [h39] using h39zero
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hQ36,_,_,_,_,_,_,_⟩ := h3138
  have hsemod : (5+exitCarry J.reverse 1)%10=5+exitCarry J.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have hsum : 5+(5+exitCarry J.reverse 1)=10+exitCarry J.reverse 1 := by omega
  have hMword : aligned (5::J) 0 1=
      (10+exitCarry J.reverse 1)::aligned J 0 1 := by
    simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,hsemod,hsum]
      using aligned_cons 5 J 0 1
  have hUtop : Q 36=14::aligned (5::J) 0 1 := by
    rw [hMword]
    simpa only [Nat.reduceMul] using h36
  have hM : bounded (aligned (5::J) 0 1) := by
    intro x hx
    apply hQ36 x
    rw [hUtop]
    exact List.mem_cons_of_mem 14 hx
  have hmap : phase36AfterFourteen (aligned (5::J) 0 1)=(w::S)++[4] := by
    simpa only [hVword] using hcut36
  have hnew := phase36_five_eight_incompatible J S R P w hJ hM hS hR
    hwlo hwhi hmap hSr hRactual hPword hPr
  simpa only [h35,List.tail_cons] using hnew

#print axioms phase38_six_seven_suffix_bound
#print axioms phase36_five_eight_incompatible
#print axioms returning_phase35_five_third_not_eight
end PhaseThirtyFiveFiveEightExclusion
end UniformCapLeftTailDynamics
