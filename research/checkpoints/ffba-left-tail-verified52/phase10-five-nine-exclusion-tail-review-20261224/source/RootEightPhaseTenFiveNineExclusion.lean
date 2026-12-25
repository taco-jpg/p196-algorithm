import P196.UniformCapLeftTailDynamics.RootEightPhaseTenSixFourteenPredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecondPhysical

/-! Exclude the phase10 [5,9] predecessor of the actual phase13 [6,14]
branch. The full shifted terminal words and the same phase15 B are kept. -/
namespace UniformCapLeftTailDynamics.PhaseTenFiveNineExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix PhaseFourteenPrefix
open PhaseTenSixFourteen PhaseFourteenHeadTwelveSecond PhaseFifteenTwelveOneSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem high_two (r a : Nat) (B : List Nat) (k : Nat) :
    (digits (r::a::B).reverse k).reverse=
      (r+exitCarry (a::B).reverse k)%10::
      (a+exitCarry B.reverse k)%10::(digits B.reverse k).reverse := by
  simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]

private theorem third10 (r a b : Nat) (B : List Nat) (z : Nat) :
    (phase10Prefix (r::a::b::B) z).tail.tail.headD 0=
      (b+(a+r/10)/10)%10+
        (a+exitCarry (b::B).reverse ((z+1)/10))%10 := by
  have hh := high_two r a (b::B) ((z+1)/10)
  simp only [phase10Prefix,hh,digits,List.cons_append,
    List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero]

private theorem third12 (r a b : Nat) (B : List Nat) :
    (phase12Prefix (r::a::b::B)).tail.tail.headD 0=
      (b+(a+r/10)/10)%10+(a+exitCarry (b::B).reverse 0)%10 := by
  have hh := high_two r a (b::B) 0
  simp only [phase12Prefix,hh,digits,List.cons_append,
    List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero]

private theorem third14 (r a b : Nat) (B : List Nat) :
    (phase14Prefix (r::a::b::B)).tail.tail.headD 0=
      (b+(a+r/10)/10)%10+(a+exitCarry (b::B).reverse 0)%10 := by
  have hh := high_two r a (b::B) 0
  simp only [phase14Prefix,hh,digits,List.cons_append,
    List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero]

theorem phase10_five_nine_tail_head
    (A T : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hAr : exitCarry A.reverse ((z+1)/10)=0)
    (hword : phase10Prefix (5::9::A) z=11::14::T)
    (hTr : exitCarry T.reverse 1=0) :
    T.headD 0=9 := by
  have hbound : T.headD 0≤9 := by
    cases T with
    | nil => simp
    | cons t D =>
      have he := hTr
      simp only [List.reverse_cons,exit_append,exitCarry] at he
      change t≤9
      omega
  cases A with
  | nil =>
    rcases hz with rfl|rfl
    · have he := congrArg (fun L : List Nat => L.tail.tail.headD 0) hword
      have hh : T.headD 0=14 := by
        simpa [phase10Prefix,digits,exitCarry] using he.symm
      omega
    · simp [exitCarry] at hAr
  | cons b B =>
    have he := congrArg (fun L : List Nat => L.tail.tail.headD 0) hword
    have hh : T.headD 0=b%10+9 := by
      simpa only [third10,hAr,List.tail_cons,List.headD_cons,
        Nat.reduceDiv,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using he.symm
    omega

private theorem phase12_eleven_fourteen_third_nine
    (T : List Nat) (hhead : T.headD 0=9)
    (hTr : exitCarry T.reverse 1=0)
    (hUr : exitCarry (aligned T 1 1).reverse 0=1) :
    (phase12Prefix (aligned (11::14::T) 1 1)).tail.tail.headD 0=9 := by
  cases T with
  | nil => simp at hhead
  | cons t D =>
    have ht : t=9 := by simpa only [List.headD_cons] using hhead
    subst t
    have hd0 : exitCarry D.reverse 1=0 := by
      have he := hTr
      simp only [List.reverse_cons,exit_append,exitCarry] at he
      omega
    let J := aligned D 1 1
    have h14 : exitCarry (14::9::D).reverse 1=1 := by
      calc
        exitCarry (14::9::D).reverse 1=
            (14+exitCarry (9::D).reverse 1)/10 := by
          simp only [List.reverse_cons,exit_append,exitCarry]
        _=1 := by rw [hTr]
    have hTword : aligned (9::D) 1 1=9::J := by
      simp only [aligned_cons,hd0,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J]
    have hUword : aligned (11::14::9::D) 1 1=4::9::9::J := by
      simp only [aligned_cons,h14,hTr,hd0,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J]
    have hJr : exitCarry (9::J).reverse 0=1 := by
      simpa only [hTword] using hUr
    rw [hUword,third12]
    simp only [hJr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase14_six_fourteen_nine_second_lower
    (X U B : List Nat) (hXhead : X.headD 0=9)
    (hXr : exitCarry X.reverse 0=0)
    (hU : bounded U) (hUform : U=aligned (6::14::X) 0 0)
    (hBtail : B.tail≠[])
    (hmap : phase14Prefix U=(11::B)++[16]) :
    17≤B.tail.headD 0 := by
  cases X with
  | nil => simp at hXhead
  | cons x D =>
    have hx : x=9 := by simpa only [List.headD_cons] using hXhead
    subst x
    have hd0 : exitCarry D.reverse 0=0 := by
      have he := hXr
      simp only [List.reverse_cons,exit_append,exitCarry] at he
      omega
    let J := aligned D 1 0
    have h14 : exitCarry (14::9::D).reverse 0=1 := by
      calc
        exitCarry (14::9::D).reverse 0=
            (14+exitCarry (9::D).reverse 0)/10 := by
          simp only [List.reverse_cons,exit_append,exitCarry]
        _=1 := by rw [hXr]
    have hword : U=13::8::9::J := by
      simpa only [aligned_cons,h14,hXr,hd0,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv,Nat.add_zero,J] using hUform
    have htail : bounded (9::J) := by
      intro y hy
      exact hU y (by rw [hword]; exact List.mem_cons_of_mem 13
        (List.mem_cons_of_mem 8 hy))
    let e := exitCarry (9::J).reverse 0
    have he : e≤1 := exit_bound (9::J).reverse 0 (by decide)
      (fun y hy => htail y (List.mem_reverse.mp hy))
    have hright : ((11::B)++[16]).tail.tail.headD 0=B.tail.headD 0 := by
      cases B with
      | nil => simp at hBtail
      | cons b C =>
        cases C with
        | nil => simp at hBtail
        | cons c E => rfl
    have hm : (8+e)%10=8+e := Nat.mod_eq_of_lt (by omega)
    have hthird := congrArg (fun L : List Nat => L.tail.tail.headD 0) hmap
    dsimp only at hthird
    rw [hword,third14,hright] at hthird
    have hc : 9+(8+e)%10=B.tail.headD 0 := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,e] using hthird
    rw [hm] at hc
    omega

private theorem word_six_fourteen (V : List Nat)
    (hh : V.headD 0=6) (hs : V.tail.headD 0=14) :
    V=6::14::V.tail.tail := by
  cases V with
  | nil => simp at hh
  | cons v C =>
    cases C with
    | nil => simp at hs
    | cons w D =>
      have hv : v=6 := by simpa only [List.headD_cons] using hh
      have hw : w=14 := by simpa only [List.tail_cons,List.headD_cons] using hs
      simp only [hv,hw,List.tail_cons]

private theorem source_second_upper (x c r e g a : Nat)
    (h : TwelveOneSourceSecondState x c r e g a) : x≤15 := by
  simp only [TwelveOneSourceSecondState,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with ⟨hx,_,_,_,_,_⟩|⟨hx,_,_,_,_,_⟩|⟨hx,_,_,_,_,_⟩|
    ⟨hx,_,_,_,_,_⟩|⟨hx,_,_,_,_,_⟩|⟨hx,_,_,_,_,_⟩|
    ⟨hx,_,_,_,_,_⟩ <;> omega

theorem returning_phase10_five_nine_six_fourteen_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (A : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=(5::9::A)++[z,14])
    (hhead13 : (Q 13).headD 0=6)
    (hsecond13 : (Q 13).tail.headD 0=14) :
    False := by
  obtain ⟨T,A0,_,_,hword,h11,h12,hTr,hUr,hcases⟩ :=
    returning_phase10_six_fourteen_earlier_heads
      Q h (5::9::A) z hz hrow10 hhead13 hsecond13
  have hAr : exitCarry A.reverse ((z+1)/10)=0 := by
    rcases hcases with ⟨heq,hc⟩|heq|heq
    · have hAA : A=A0 := (List.cons.inj ((List.cons.inj heq).2)).2
      simpa only [hAA] using hc
    · simp at heq
    · simp at heq
  have hT9 : T.headD 0=9 :=
    phase10_five_nine_tail_head A T z hz hAr hword hTr
  let P := aligned (11::14::T) 1 1
  let V := phase12Prefix P
  have hrow12 : Q 12=P++[2] := h12
  obtain ⟨_,hrow13,_,_,_,hrow14⟩ :=
    returning_phase12_two_fourteen_prefix Q h P hrow12
  have hVthird : V.tail.tail.headD 0=9 :=
    phase12_eleven_fourteen_third_nine T hT9 hTr hUr
  have hVhead : V.headD 0=6 := by simpa only [hrow13] using hhead13
  have hVsecond : V.tail.headD 0=14 := by simpa only [hrow13] using hsecond13
  obtain ⟨B,htrace,_,hpaired,hearly,_,_,_,_,hsecond⟩ :=
    returning_phase12_two_twelve_one_second_states Q h P hrow12
  have hB12 : B.headD 0=12 := by
    rcases hearly with ⟨_,hs⟩|⟨hb,_⟩
    · rcases hs with ⟨hv,_⟩|⟨hv,_⟩|⟨_,hv2⟩ <;> omega
    · exact hb
  have hBtrace := hsecond hB12
  have hupper : B.tail.headD 0≤15 :=
    source_second_upper _ _ _ _ _ _ hBtrace.2.2.2.1
  have hphysical : PhaseFifteenHeadTwelveSecond Q V := by
    rcases hpaired with ⟨hb10,_⟩|⟨_,hp⟩
    · omega
    · exact hp
  have hXr : exitCarry V.tail.tail.reverse 0=0 := by
    have hs := hphysical.2
    rcases hs with ⟨hv,_,_,_,_,_⟩|⟨hv,_,_,_,_,_⟩|
      ⟨_,_,hc,_,_,_⟩|⟨_,hv2,_,_,_,_⟩
    · omega
    · omega
    · exact hc
    · omega
  have hVword := word_six_fourteen V hVhead hVsecond
  have hUform : Q 14=aligned (6::14::V.tail.tail) 0 0 := by
    change Q 14=aligned V 0 0 at hrow14
    exact hrow14.trans (congrArg (fun W : List Nat => aligned W 0 0) hVword)
  have ht := htrace
  rcases ht with ⟨hends,h16,_,_,_⟩
  rcases hends with ⟨_,_,_,hmap14,_,_⟩
  rcases h16 with ⟨_,_,hrow15,_,_,_,_,_,_⟩
  have hmap : phase14Prefix (Q 14)=(11::B)++[16] := by
    simpa only [hrow14,hrow15] using hmap14
  have hactual14 := h 14 (by decide)
  change Accept (leftFrame (tableFrame 14) 0 8 16)
    (Q 14++[8,8]) (Q 15++[16,16]) at hactual14
  have hU : bounded (Q 14) := by
    intro y hy
    exact hactual14.1 y (List.mem_append_left _ hy)
  have hlower := phase14_six_fourteen_nine_second_lower
    V.tail.tail (Q 14) B hVthird hXr hU hUform hBtrace.1 hmap
  omega

/-- Two remaining earlier prefixes, with the same phase11/12 rows and
tail guards returned by the original predecessor theorem. -/
theorem returning_phase10_six_fourteen_two_predecessors
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (hhead13 : (Q 13).headD 0=6)
    (hsecond13 : (Q 13).tail.headD 0=14) :
    ∃ T A : List Nat, bounded T ∧ bounded A ∧
      phase10Prefix R z=11::14::T ∧
      Q 11=(11::14::T)++[10] ∧
      Q 12=aligned (11::14::T) 1 1++[2] ∧
      exitCarry T.reverse 1=0 ∧
      exitCarry (aligned T 1 1).reverse 0=1 ∧
      (R=5::18::A ∨ R=14::18::A) := by
  obtain ⟨T,A,hT,hA,hword,h11,h12,hTr,hUr,hcases⟩ :=
    returning_phase10_six_fourteen_earlier_heads Q h R z hz hrow10 hhead13 hsecond13
  refine ⟨T,A,hT,hA,hword,h11,h12,hTr,hUr,?_⟩
  rcases hcases with ⟨hR,_⟩|hR|hR
  · have hbad : Q 10=(5::9::A)++[z,14] := by simpa only [hR] using hrow10
    exact False.elim (returning_phase10_five_nine_six_fourteen_rejected
      Q h A z hz hbad hhead13 hsecond13)
  · exact Or.inl hR
  · exact Or.inr hR

#print axioms phase10_five_nine_tail_head
#print axioms phase14_six_fourteen_nine_second_lower
#print axioms returning_phase10_five_nine_six_fourteen_rejected
#print axioms returning_phase10_six_fourteen_two_predecessors
end UniformCapLeftTailDynamics.PhaseTenFiveNineExclusion
