import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveEarlierHighSecond
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeSecondNineLowSources

/-! The actual phase33 second9 fixes the same phase32 input10/inlet1
on both phase31 head4 and head8 branches. All complete words remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveSources PhaseThirtyThreeTwelvePreimage
open PhaseThirtyThreeTwelveEarlierSources PhaseThirtyThreeTwelveEarlierLowSecond
open PhaseThirtyThreeTwelveEarlierHighSecond PhaseThirtyThreeSecondNineLowSources
open PhaseThirtyThreeTwelveCoupledTrace PhaseThirtyThreeTwelveFortyFiveHeads
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThreeSecondNineSources

private theorem second9_rows_ten
    (L S M K : List Nat) (s u x w q : Nat)
    (hs : s≤1) (hL : bounded L) (hS : bounded S)
    (hM : bounded M) (hK : bounded K) (hKne : K≠[])
    (hu : u=4+4*s ∨ u=13+4*s)
    (hmap30 : phase30AfterSecond L u=x::S)
    (hMword : M=N152CarrySeparation.NeutralRunInverse.aligned S s 0)
    (hmap32 : phase32AfterSecond M w q=K++[16])
    (hrows : PreimageRows s x (exitCarry S.reverse 0) w q 9)
    (hKr : exitCarry K.reverse 1=1) :
    x=5+10*s ∧ exitCarry S.reverse 0=0 ∧ w=10 ∧ q=1 := by
  have hscases : s=0 ∨ s=1 := by omega
  rcases hscases with hs0|hs1
  · subst s
    have hu0 : u=4 ∨ u=13 := by
      simpa only [Nat.mul_zero,Nat.add_zero] using hu
    have hfour := phase30_four_thirteen_twelve_rows
      L S u x w q 9 hL hS hu0 hmap30 hrows
    rcases hfour with ⟨hx,hd,hw,hq,_⟩|⟨_,_,_,_,hb⟩|⟨_,_,_,_,hb⟩
    · exact ⟨hx,hd,hw,hq⟩
    · omega
    · omega
  · subst s
    have hu1 : u=8 ∨ u=17 := by
      simpa only [Nat.mul_one,Nat.reduceAdd] using hu
    simp only [PreimageRows,Nat.mul_one,Nat.reduceAdd] at hrows
    rcases hrows with
      ⟨hx,hd,hw,hq,_⟩|⟨_,_,_,_,hb⟩|⟨_,_,_,_,hb⟩|
      ⟨hx,hd,hw,hq,_⟩|⟨_,_,_,_,hb⟩|⟨_,_,_,_,hb⟩
    · exact False.elim (phase30_eight_seventeen_ten_phase32_impossible
        L S M K u hL hS hM hK hu1
        (by simpa only [hx] using hmap30) hd hMword
        (by simpa only [hw,hq] using hmap32) hKne hKr)
    · omega
    · omega
    · exact ⟨hx,hd,hw,hq⟩
    · omega
    · omega

abbrev SecondNineJoinedWords (Q : Nat → List Nat) (s : Nat) : Prop :=
  ∃ v Y u L K x S M,
    Q 29=10::v::Y ∧ bounded Y ∧
    Q 30=0::u::L ∧ bounded L ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned Y 0 1 ∧
    Q 31=(4+4*s)::x::S ∧ EarlierRows s v (exitCarry Y.reverse 1) u ∧
    L.length=Y.length ∧ phase30AfterSecond L u=x::S ∧
    Q 33=12::9::K ∧ bounded K ∧ K≠[] ∧ exitCarry K.reverse 1=1 ∧
    bounded S ∧ S≠[] ∧ x/10=s ∧
    M=N152CarrySeparation.NeutralRunInverse.aligned S s 0 ∧
    bounded M ∧ M≠[] ∧ Q 32=(8+9*s)::10::M ∧ exitCarry S s=0 ∧
    x=5+10*s ∧ exitCarry S.reverse 0=0 ∧
    exitCarry (10::M).reverse 0=1 ∧ (10+s)/10=1 ∧
    phase32AfterSecond M 10 1=K++[16] ∧
    S.length=K.length ∧ M.length=K.length

abbrev SecondNineCompleteTrace (Q : Nat → List Nat) : Prop :=
  PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
    PhaseThirtyOneThirtyEightTrace Q ∧ Phase33TwelvePreimageTrace Q ∧
    ∃ s, s≤1 ∧ (Q 31).headD 0=4+4*s ∧
      exitCarry (Q 31).tail.reverse 0=s ∧
      EarlierWords (Q 29) (Q 30) (Q 31) s ∧
      Head12CompleteTrace Q ∧ SecondNineJoinedWords Q s

private theorem same_second9_join
    (Q : Nat → List Nat) (s : Nat) (hs : s≤1)
    (h9 : (Q 33).tail.headD 0=9)
    (hpre : Phase33TwelvePreimageTrace Q)
    (hwords : EarlierWords (Q 29) (Q 30) (Q 31) s) :
    SecondNineJoinedWords Q s := by
  obtain ⟨v,Y,u,L,h29,hY,h30,hL,hLword,h31,hearlier,hlen⟩ := hwords
  obtain ⟨T,h33,hT,hTr,hTf,hfull,b,K,hTb,hK,hKne,
    a,c,R,hQ31,hc,hac,hTail⟩ := hpre
  have h33b : Q 33=12::b::K := by simpa only [hTb] using h33
  have hb9 : b=9 := by
    simpa only [h33b,List.tail_cons,List.headD_cons] using h9
  subst b
  have hKr : exitCarry K.reverse 1=1 := by
    obtain ⟨b0,K0,u0,L0,s0,J0,V0,hT0,_,_,_,_,_,_,_,_,hrows0,_⟩ := hfull
    have hh : b0::K0=9::K := hT0.symm.trans hTb
    have hb0 : b0=9 := (List.cons.inj hh).1
    have hK0 : K0=K := (List.cons.inj hh).2
    rw [hb0,hK0] at hrows0
    rcases hrows0 with ⟨_,hr,_,_,_⟩|⟨hb,_,_,_,_⟩|⟨hb,_,_,_,_⟩
    · exact hr
    · omega
    · omega
  have ha : a=4+4*s := by
    have hh := congrArg (fun X : List Nat => X.headD 0)
      (hQ31.symm.trans h31)
    simpa only [List.headD_cons] using hh
  have hcs : c=s := by
    rcases hac with ⟨ha4,hc0⟩|⟨ha8,hc1⟩ <;> omega
  clear hc
  subst c
  obtain ⟨x,S,w,M,hR,hS,hSne,hxdiv,hMword,hM,hMne,h32,hSf,
    hrows,hwdiv,hmap32,hlenS,hlenM⟩ := hTail
  have hRmap : R=phase30AfterSecond L u :=
    (List.cons.inj (hQ31.symm.trans h31)).2
  have hmap30 : phase30AfterSecond L u=x::S := hRmap.symm.trans hR
  have hu : u=4+4*s ∨ u=13+4*s := by
    rcases hearlier with ⟨_,_,hu⟩|⟨_,_,hu⟩
    · exact Or.inl hu
    · exact Or.inr hu
  have hnew := second9_rows_ten L S M K s u x w
    (exitCarry (w::M).reverse 0) hs hL hS hM hK hKne hu
    hmap30 hMword hmap32 hrows hKr
  have hw10 : w=10 := hnew.2.2.1
  have hq1 : exitCarry (w::M).reverse 0=1 := hnew.2.2.2
  have hmap32one : phase32AfterSecond M w 1=K++[16] := by
    rw [hq1] at hmap32
    exact hmap32
  have hmap32ten : phase32AfterSecond M 10 1=K++[16] := by
    simpa only [hw10] using hmap32one
  have hqten : exitCarry (10::M).reverse 0=1 := by
    simpa only [hw10] using hq1
  have hwdivten : (10+s)/10=1 := by
    rw [hq1,hw10] at hwdiv
    exact hwdiv
  have hQ31new : Q 31=(4+4*s)::x::S := by
    simpa only [ha,hR] using hQ31
  have hQ32new : Q 32=(8+9*s)::10::M := by
    simpa only [hw10] using h32
  exact ⟨v,Y,u,L,K,x,S,M,h29,hY,h30,hL,hLword,hQ31new,
    hearlier,hlen,hmap30,h33b,hK,hKne,hKr,hS,hSne,hxdiv,hMword,hM,hMne,
    hQ32new,hSf,hnew.1,hnew.2.1,hqten,hwdivten,hmap32ten,hlenS,hlenM⟩

/-- The full earlier producer and complete head12 trace remain. Both
actual phase31 heads share phase32 input10/inlet1 on the same M and K. -/
theorem returning_phase12_two_second9_joined_words
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) : SecondNineCompleteTrace Q := by
  have hcomplete := returning_phase33_head12_complete_coupling Q h
  obtain ⟨h27,h31,hpre,s,hs,hhead,hr,hwords⟩ :=
    returning_phase12_two_head12_earlier_sources Q h P hrow12 hcomplete.1
  exact ⟨h27,h31,hpre,s,hs,hhead,hr,hwords,hcomplete,
    same_second9_join Q s hs h9 hpre hwords⟩

/-- No phase31-head hypothesis is used. The shared phase32 input10
equation and the actual source/late predicates select the same first late
row, retaining the whole unified earlier trace. -/
theorem returning_phase12_two_second9_consequences
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9) :
    SecondNineCompleteTrace Q ∧ SecondNineLowConsequences Q := by
  have hwhole := returning_phase12_two_second9_joined_words Q h P hrow12 h9
  have hkeep := hwhole
  obtain ⟨h27,h31,hpre,s,hs,hhead,hr,hwords,hcomplete,hjoined⟩ := hwhole
  obtain ⟨v,Y,u,L,K,x,S,M,h29,hY,h30,hL,hLword,h31joined,hearlier,hlen,
    hmap30,h33joined,hK,hKne,hKr,hS,hSne,hxdiv,hMword,hM,hMne,h32,hSf,
    hx,hSr,hMr,hwdiv,hmap32,hlenS,hlenM⟩ := hjoined
  obtain ⟨T,h33,_,_,_,hterms,_⟩ := hpre
  obtain ⟨b',K',u',L',s',J,V,hTb,hK',hKne',hLword',hL',h34,h35,
    hJ,hJne,hrows,hKf,hJf,h36,h37,hV,hVne,hVtailne,hVhead,hVlo,
    hVhi,hVr,hVnine,hcut34,hcut36,hJK,hVJ⟩ := hterms
  have hsame : b'::K'=9::K := by
    have hh := List.cons.inj (h33.symm.trans h33joined)
    simpa only [hTb] using hh.2
  have hbeq : b'=9 := (List.cons.inj hsame).1
  have hKeq : K'=K := (List.cons.inj hsame).2
  subst b'
  subst K'
  have hsource : u'=0 ∧ s'=5 := by
    rcases hrows with ⟨_,_,hu,hs,_⟩|⟨hb,_,_,_,_⟩|⟨hb,_,_,_,_⟩
    · exact ⟨hu,hs⟩
    · exact False.elim ((by decide : (9:Nat)≠10) hb)
    · exact False.elim ((by decide : (9:Nat)≠14) hb)
  have hL34 : L'=N152CarrySeparation.NeutralRunInverse.aligned K 1 1 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hLword'
  have hmap34 : phase34AfterFive (0::L')=(5::J)++[10] := by
    simpa only [hsource.1,hsource.2] using hcut34
  have hjlow := phase32_ten_source_head_bound M K L' J
    hM hMne hK hKne hL' hKr hL34 hmap32 hmap34
  have he0 : exitCarry J.reverse 1=0 := by
    cases J with
    | nil => exact False.elim (hJne rfl)
    | cons j A =>
      have hj : j≤2 := by simpa only [List.headD_cons] using hjlow
      have hA : bounded A := by
        intro z hz
        exact hJ z (List.mem_cons_of_mem j hz)
      have hq : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
        (fun z hz => hA z (List.mem_reverse.mp hz))
      simp only [List.reverse_cons,exit_append,exitCarry]
      exact Nat.div_eq_of_lt (Nat.lt_of_le_of_lt
        (Nat.add_le_add hj hq) (by decide : (2:Nat)+1<10))
  have hv6 : V.headD 0=6 := by
    simpa only [hsource.2,he0,Nat.reduceMul,Nat.add_zero,Nat.reduceSub] using hVhead
  have hw6 : (Q 37).tail.headD 0=6 := by
    simpa only [h37,List.tail_cons] using hv6
  obtain ⟨_,_,_,_,_,_,_,_,_,hlate,_⟩ := hcomplete
  obtain ⟨_,hlaterows,_⟩ := hlate
  have hlateheads : (Q 39).headD 0=11 ∧ (Q 40).headD 0=2 ∧
      (Q 41).headD 0=10 ∧ (Q 42).headD 0=1 := by
    rcases hlaterows with
      ⟨hw,ha,_,hd,_,hx,_,hy,_⟩|⟨hw,ha,_,hd,_,hx,_,hy,_⟩|
      ⟨hw,ha,_,hd,_,hx,_,hy,_⟩|⟨hw,ha,_,hd,_,hx,_,hy,_⟩
    · exact ⟨ha,hd,hx,hy⟩
    · exact False.elim ((by decide : (6:Nat)≠7) (hw6.symm.trans hw))
    · exact False.elim ((by decide : (6:Nat)≠8) (hw6.symm.trans hw))
    · exact False.elim ((by decide : (6:Nat)≠9) (hw6.symm.trans hw))
  refine ⟨hkeep,?_,?_,hw6,hlateheads⟩
  · simpa only [h35,List.tail_cons] using hjlow
  · simpa only [h35,List.tail_cons] using he0

#print axioms returning_phase12_two_second9_joined_words
#print axioms returning_phase12_two_second9_consequences
end PhaseThirtyThreeSecondNineSources
end UniformCapLeftTailDynamics
