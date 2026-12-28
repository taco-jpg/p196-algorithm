import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenEighteenSmallOneSources

/-! Following coefficients for the same actual second-one branch.
All source words, reflected inlets and the complete phase18 terminal4
equation are retained. This is a necessary restriction, not an exclusion. -/
namespace UniformCapLeftTailDynamics.PhaseFourteenEighteenSmallOneFollowing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseFourteenEighteenSmallOneSources
open PhaseEighteenTwentyTwoLowFollowing PhaseEighteenTwentyTwoLowZeroExclusion
open PhaseTwentyTwoTwentyFourLowSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase18ElevenTail (H : List Nat) : List Nat :=
  List.zipWith (·+·) (digits H 1++[2+exitCarry H 1])
    ((1+exitCarry H.reverse 0)::(digits H.reverse 0).reverse)

abbrev OneFollowingHeads (p b s j a h z n : Nat) : Prop :=
  (p=2 ∧ b=1 ∧ s=5 ∧ j=9 ∧ a=1 ∧ h=9 ∧ n=1+z) ∨
  (p=3 ∧ b=0 ∧ s=6 ∧ j=10 ∧ h=a ∧ n=2+a) ∨
  (p=3 ∧ b=1 ∧ s=7 ∧ j=11 ∧ h=2+a ∧ n=4+a) ∨
  (p=4 ∧ b=0 ∧ s=8 ∧ j=12 ∧ h=4+a ∧ n=6+a) ∨
  (p=7 ∧ b=0 ∧ s=14 ∧ j=9 ∧ a=1 ∧ h=9 ∧ n=1+z) ∨
  (p=7 ∧ b=1 ∧ s=15 ∧ j=10 ∧ h=a ∧ n=2+a) ∨
  (p=8 ∧ b=0 ∧ s=16 ∧ j=11 ∧ h=2+a ∧ n=4+a) ∨
  (p=8 ∧ b=1 ∧ s=17 ∧ j=12 ∧ h=4+a ∧ n=6+a) ∨
  (p=9 ∧ b=0 ∧ s=18 ∧ j=13 ∧ h=6+a ∧ n=8+a)

private theorem following_scalar (p b q s j a h z n : Nat)
    (hp : p≤18) (hb : b≤1) (hq : q≤1)
    (ha : a≤1) (hz : z≤1)
    (hzero : (p+b)/10=0)
    (hs : s=p%10+(p+b)%10)
    (hj : j=(s+1)%10+(3+(s+q)/10))
    (hcarry : (j+a)/10=1)
    (hh : h=j%10+(j+a)%10)
    (hn : n=(h+1)%10+(1+(h+z)/10)) :
    OneFollowingHeads p b s j a h z n ∧
      (p=2 ∨ p=3 ∨ p=4 ∨ p=7 ∨ p=8 ∨ p=9) ∧
      9≤j ∧ j≤13 ∧ 1≤n ∧ n≤9 := by
  have hp9 : p≤9 := by omega
  have hps : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨
      p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by omega
  have hbs : b=0 ∨ b=1 := by omega
  have hqs : q=0 ∨ q=1 := by omega
  have has : a=0 ∨ a=1 := by omega
  have hzs : z=0 ∨ z=1 := by omega
  subst s
  subst j
  subst h
  subst n
  rcases hps with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hbs with rfl|rfl <;> rcases hqs with rfl|rfl <;>
    rcases has with rfl|rfl <;> rcases hzs with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at
    hzero hcarry ⊢
  all_goals first | decide | omega

/-- Both residual inlets and the final pad2 are literal. -/
theorem phase18_eleven_complete_factor (H : List Nat) (hH : bounded H) :
    phase18NineTail (11::H)=1::phase18ElevenTail H := by
  have he : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  have hm : (11+exitCarry H.reverse 0)%10=1+exitCarry H.reverse 0 := by
    omega
  simp only [phase18NineTail,phase18ElevenTail,low22_reverse_digits_cons,
    hm,digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

abbrev OneFollowingWords (P S J H N : List Nat) : Prop :=
  ∃ (R T W U : List Nat) (p s j h n : Nat),
    P=p::R ∧ S=s::N152CarrySeparation.NeutralRunInverse.aligned R 0 1 ∧
    J=j::T ∧ H=h::W ∧ N=n::U ∧
    bounded R ∧ bounded T ∧ bounded W ∧ bounded U ∧
    W=N152CarrySeparation.NeutralRunInverse.aligned T (j/10) 1 ∧
    exitCarry R.reverse 1≤1 ∧ exitCarry T.reverse 1≤1 ∧
    exitCarry W.reverse 0≤1 ∧
    OneFollowingHeads p (exitCarry R.reverse 1) s j
      (exitCarry T.reverse 1) h (exitCarry W.reverse 0) n

/-- The possible empty P, J and N boundaries are discharged from their
actual port or complete word equation before any head is extracted. -/
theorem small_one_following_words
    (P S J H N : List Nat)
    (hP : bounded P) (hS : bounded S) (hJ : bounded J)
    (hH : bounded H) (hN : bounded N)
    (hPr : exitCarry P.reverse 1=0)
    (hJr : exitCarry J.reverse 1=1)
    (hSform : S=N152CarrySeparation.NeutralRunInverse.aligned P 0 1)
    (hJmap : J=phase16ThirteenTail S)
    (hHform : H=N152CarrySeparation.NeutralRunInverse.aligned J 0 1)
    (hcut : phase18ElevenTail H=N++[4]) :
    OneFollowingWords P S J H N ∧
      (P.headD 0=2 ∨ P.headD 0=3 ∨ P.headD 0=4 ∨
       P.headD 0=7 ∨ P.headD 0=8 ∨ P.headD 0=9) ∧
      9≤J.headD 0 ∧ J.headD 0≤13 ∧ 1≤N.headD 0 ∧ N.headD 0≤9 := by
  cases P with
  | nil =>
    change (1:Nat)=0 at hPr
    exact False.elim ((by decide : (1:Nat)≠0) hPr)
  | cons p R =>
    have hp : p≤18 := hP p List.mem_cons_self
    have hR : bounded R := fun x hx => hP x (List.mem_cons_of_mem p hx)
    have hb : exitCarry R.reverse 1≤1 :=
      exit_bound R.reverse 1 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
    have hzero : (p+exitCarry R.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hPr
    have hp10 : p<10 := by omega
    have hpd : p/10=0 := Nat.div_eq_of_lt hp10
    let s := p%10+(p+exitCarry R.reverse 1)%10
    let K := N152CarrySeparation.NeutralRunInverse.aligned R 0 1
    have hSword : S=s::K := by
      simpa only [aligned_cons,Nat.add_zero,hpd,s,K] using hSform
    have hK : bounded K := by
      intro x hx
      apply hS x
      rw [hSword]
      exact List.mem_cons_of_mem s hx
    have hq : exitCarry K.reverse 1≤1 :=
      exit_bound K.reverse 1 (by decide)
        (fun x hx => hK x (List.mem_reverse.mp hx))
    cases J with
    | nil =>
      have hl := congrArg List.length hJmap
      simp only [hSword,phase16ThirteenTail,List.length_zipWith,
        List.length_append,List.length_cons,List.length_nil,
        List.length_reverse,digits_length,Nat.min_self] at hl
      omega
    | cons j T =>
      have hT : bounded T := fun x hx => hJ x (List.mem_cons_of_mem j hx)
      have ha : exitCarry T.reverse 1≤1 :=
        exit_bound T.reverse 1 (by decide)
          (fun x hx => hT x (List.mem_reverse.mp hx))
      have hcarry : (j+exitCarry T.reverse 1)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hJr
      have hjhead := congrArg (fun A : List Nat => A.headD 0) hJmap
      have hj : j=(s+1)%10+(3+(s+exitCarry K.reverse 1)/10) := by
        simpa only [hSword,phase16ThirteenTail,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
          exit_append,exitCarry] using hjhead
      let h0 := j%10+(j+exitCarry T.reverse 1)%10
      let W := N152CarrySeparation.NeutralRunInverse.aligned T (j/10) 1
      have hHword : H=h0::W := by
        simpa only [aligned_cons,Nat.add_zero,h0,W] using hHform
      have hW : bounded W := by
        intro x hx
        apply hH x
        rw [hHword]
        exact List.mem_cons_of_mem h0 hx
      have hz : exitCarry W.reverse 0≤1 :=
        exit_bound W.reverse 0 (by decide)
          (fun x hx => hW x (List.mem_reverse.mp hx))
      cases N with
      | nil =>
        have hl := congrArg List.length hcut
        simp only [hHword,phase18ElevenTail,List.length_zipWith,
          List.length_append,List.length_cons,List.length_nil,
          List.length_reverse,digits_length,Nat.min_self] at hl
        omega
      | cons n U =>
        have hU : bounded U := fun x hx => hN x (List.mem_cons_of_mem n hx)
        have hh := congrArg (fun A : List Nat => A.headD 0) hcut
        have hn : n=(h0+1)%10+(1+(h0+exitCarry W.reverse 0)/10) := by
          simpa only [hHword,phase18ElevenTail,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
            exit_append,exitCarry] using hh.symm
        obtain ⟨hrows,hpRows,hjlo,hjhi,hnlo,hnhi⟩ :=
          following_scalar p (exitCarry R.reverse 1) (exitCarry K.reverse 1)
            s j (exitCarry T.reverse 1) h0 (exitCarry W.reverse 0) n
            hp hb hq ha hz hzero rfl hj hcarry rfl hn
        exact ⟨⟨R,T,W,U,p,s,j,h0,n,rfl,hSword,rfl,hHword,rfl,
          hR,hT,hW,hU,rfl,hb,ha,hz,hrows⟩,
          hpRows,hjlo,hjhi,hnlo,hnhi⟩

abbrev PhaseEighteenTwentyTwoLowOneFollowingTrace
    (Q : Nat → List Nat) (Z : List Nat) : Prop :=
  PhaseEighteenTwentyTwoLowOneTrace Q Z ∧
    ∃ (P J H N : List Nat),
      Q 15=11::10::6::P ∧ Q 17=4::5::J ∧
      Q 18=9::11::H ∧ Q 19=13::1::N ∧
      H=N152CarrySeparation.NeutralRunInverse.aligned J 0 1 ∧
      J=phase16ThirteenTail (N152CarrySeparation.NeutralRunInverse.aligned P 0 1) ∧
      phase18ElevenTail H=N++[4] ∧
      OneFollowingWords P (N152CarrySeparation.NeutralRunInverse.aligned P 0 1) J H N ∧
      ((Q 15).tail.tail.tail.headD 0=2 ∨
       (Q 15).tail.tail.tail.headD 0=3 ∨
       (Q 15).tail.tail.tail.headD 0=4 ∨
       (Q 15).tail.tail.tail.headD 0=7 ∨
       (Q 15).tail.tail.tail.headD 0=8 ∨
       (Q 15).tail.tail.tail.headD 0=9) ∧
      9≤(Q 17).tail.tail.headD 0 ∧ (Q 17).tail.tail.headD 0≤13 ∧
      1≤(Q 19).tail.tail.headD 0 ∧ (Q 19).tail.tail.headD 0≤9

/-- Retain the whole preceding trace and its same-Q physical origins. -/
theorem phase18_phase22_actual_low_one_following
    (Q : Nat → List Nat) (Z : List Nat)
    (hTrace : PhaseEighteenTwentyTwoLowOneTrace Q Z)
    (hOne : (Q 19).tail.headD 0=1) :
    PhaseEighteenTwentyTwoLowOneFollowingTrace Q Z := by
  have hKeep := hTrace
  have hSources := hTrace.1.1.2
  obtain ⟨B,hjoined,hTen,P,J,hBword,hP,hPr,h15,h16,h17,hJ,hJr,h18,hJmap⟩ :=
    hTrace.2
  obtain ⟨_,_,_,_,_,hD,_⟩ := hjoined.1.2.1
  change bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) at hD
  let S := N152CarrySeparation.NeutralRunInverse.aligned P 0 1
  let H := N152CarrySeparation.NeutralRunInverse.aligned J 0 1
  have hDword : N152CarrySeparation.NeutralRunInverse.aligned B 1 1=
      1::13::S := by
    simp only [hBword,aligned_cons,List.reverse_cons,exit_append,exitCarry,
      hPr,S,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
  have hS : bounded S := by
    intro x hx
    apply hD x
    rw [hDword]
    exact List.mem_cons_of_mem 1 (List.mem_cons_of_mem 13 hx)
  obtain ⟨V,N,K,Y,L,a,w,s,v,hUword,hAword,hWword,hBwordLater,hDwordLater,
    hV,hN,hK,hY,hL,hVne,hVr,hAr,hBr,hKword,hLword,hCalign,hTalign,
    h18cut,h20cut,h22cut,hc,hk,hh,hd,ha,hw,hs,hv,hzero,hwform,hsform,
    hcarry,hvform,hpform,hstate⟩ := hSources
  have ha1 : a=1 := by
    simpa only [hAword,List.tail_cons,List.headD_cons] using hOne
  subst a
  have hVword : V=11::H :=
    (List.cons.inj (hUword.symm.trans h18)).2
  have hH : bounded H := by
    intro x hx
    apply hV x
    rw [hVword]
    exact List.mem_cons_of_mem 11 hx
  have hcut : phase18ElevenTail H=N++[4] := by
    have ht := congrArg List.tail h18cut
    simpa only [hVword,phase18_eleven_complete_factor H hH,
      List.cons_append,List.tail_cons] using ht
  obtain ⟨hWords,hpRows,hjlo,hjhi,hnlo,hnhi⟩ :=
    small_one_following_words P S J H N hP hS hJ hH hN
      hPr hJr rfl hJmap rfl hcut
  refine ⟨hKeep,P,J,H,N,h15,h17,h18,hAword,rfl,hJmap,hcut,hWords,?_,
    ?_,?_,?_,?_⟩
  · simpa only [h15,List.tail_cons,List.headD_cons] using hpRows
  · simpa only [h17,List.tail_cons,List.headD_cons] using hjlo
  · simpa only [h17,List.tail_cons,List.headD_cons] using hjhi
  · simpa only [hAword,List.tail_cons,List.headD_cons] using hnlo
  · simpa only [hAword,List.tail_cons,List.headD_cons] using hnhi

#print axioms phase18_eleven_complete_factor
#print axioms small_one_following_words
#print axioms phase18_phase22_actual_low_one_following

end UniformCapLeftTailDynamics.PhaseFourteenEighteenSmallOneFollowing
