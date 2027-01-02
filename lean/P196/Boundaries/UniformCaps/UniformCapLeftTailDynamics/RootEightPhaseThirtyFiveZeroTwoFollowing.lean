import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyNineSecondSources

/-! The actual J0 and J2 arms share the complete phase36/38 words.
The carries after J.head and after Q37's third cell are kept distinct. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEightSixteenPrefix PhaseThirtyEightFortyPrefix
open PhaseThirtyThreeTwelveSources PhaseThirtyThreeTwelvePreimage
open PhaseThirtyThreeTwelveCoupledTrace PhaseFortyThreeSixSources
open PhaseThirtyNineSecondSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFiveZeroTwoFollowing

abbrev ZeroTwoFollowingRows (j c m d n p : Nat) : Prop :=
  (j=0 ∧ c=0 ∧ m=1 ∧ d=0 ∧ n=2 ∧ p=5) ∨
  (j=0 ∧ c=0 ∧ m=1 ∧ d=1 ∧ n=3 ∧ p=6) ∨
  (j=2 ∧ c=0 ∧ m=5 ∧ d=1 ∧ n=11 ∧ p=5) ∨
  (j=2 ∧ c=1 ∧ m=6 ∧ d=0 ∧ n=12 ∧ p=6)

private theorem zero_two_scalar_rows
    (j c m d n e p : Nat)
    (hj : j=0 ∨ j=2) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (hm : m=2*j+c+1) (hn : n=2*m+d)
    (hp : p=(n+1)%10+2+(n+e)/10)
    (hallowed : p=0 ∨ p=1 ∨ p=2 ∨ p=5 ∨ p=6) :
    ZeroTwoFollowingRows j c m d n p := by
  have hcc : c=0 ∨ c=1 := by omega
  have hdc : d=0 ∨ d=1 := by omega
  have hec : e=0 ∨ e=1 := by omega
  rcases hj with rfl|rfl <;>
    rcases hcc with rfl|rfl <;>
    rcases hdc with rfl|rfl <;>
    rcases hec with rfl|rfl <;>
    subst m <;> subst n <;> subst p <;>
    simp_all [ZeroTwoFollowingRows,Nat.reduceAdd,Nat.reduceMul,
      Nat.reduceDiv,Nat.reduceMod]
  all_goals
    first
    | decide
    | omega

private theorem rows_ports (j c m d n p : Nat)
    (hrows : ZeroTwoFollowingRows j c m d n p) :
    (p=5 ∨ p=6) ∧ (j=0 → c=0) ∧
      (j=2 → (c=0 ∧ d=1) ∨ (c=1 ∧ d=0)) := by
  rcases hrows with
    ⟨hj,hc,_,_,_,hp⟩|⟨hj,hc,_,_,_,hp⟩|
    ⟨hj,hc,_,hd,_,hp⟩|⟨hj,hc,_,hd,_,hp⟩
  · refine ⟨Or.inl hp,fun _ => hc,?_⟩
    intro hj2
    exact False.elim ((by decide : (0:Nat)≠2) (hj.symm.trans hj2))
  · refine ⟨Or.inr hp,fun _ => hc,?_⟩
    intro hj2
    exact False.elim ((by decide : (0:Nat)≠2) (hj.symm.trans hj2))
  · refine ⟨Or.inl hp,?_,fun _ => Or.inl ⟨hc,hd⟩⟩
    intro hj0
    exact False.elim ((by decide : (2:Nat)≠0) (hj.symm.trans hj0))
  · refine ⟨Or.inr hp,?_,fun _ => Or.inr ⟨hc,hd⟩⟩
    intro hj0
    exact False.elim ((by decide : (2:Nat)≠0) (hj.symm.trans hj0))

private theorem small_head_reverse_one_zero
    (J : List Nat) (hJ : bounded J) (hJne : J≠[]) (hj : J.headD 0≤2) :
    exitCarry J.reverse 1=0 := by
  cases J with
  | nil => exact False.elim (hJne rfl)
  | cons j A =>
    have hA : bounded A := by
      intro a ha
      exact hJ a (List.mem_cons_of_mem j ha)
    have hc : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hj2 : j≤2 := hj
    have hsum : j+exitCarry A.reverse 1<10 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add hj2 hc) (by decide : 2+1<10)
    rw [List.reverse_cons,exit_append]
    change (j+exitCarry A.reverse 1)/10=0
    exact Nat.div_eq_of_lt hsum

private theorem phase36_second_cell (a b : Nat) (A : List Nat) :
    (phase36AfterFourteen (a::b::A)).tail.headD 0=
      (b+(a+1)/10)%10+(a+exitCarry (b::A).reverse 0)%10 := by
  have hh := ffba_twelve_nine_nine_reverse_digits_cons a (b::A) 0
  unfold phase36AfterFourteen
  rw [hh]
  simp only [digits,List.cons_append,List.zipWith_cons_cons,
    List.tail_cons,List.headD_cons]

private theorem phase38_second_cell (a b : Nat) (A : List Nat) :
    (phase8Prefix (a::b::A) 8).tail.headD 0=
      (b+(a+1)/10)%10+(a+exitCarry (b::A).reverse 0)%10 := by
  have hh := ffba_twelve_nine_nine_reverse_digits_cons a (b::A) 0
  unfold phase8Prefix
  rw [hh]
  simp only [digits,List.cons_append,List.zipWith_cons_cons,
    List.tail_cons,List.headD_cons]

private theorem twelve_mod_small (q : Nat) (hq : q≤1) :
    (12+q)%10=2+q := by
  have hc : q=0 ∨ q=1 := by omega
  rcases hc with rfl|rfl <;> rfl

/-- Both full maps use the same J,V,R,Z. The suffixes A,T,N may be empty. -/
theorem phase36_phase38_zero_two_rows
    (J V R Z : List Nat)
    (hJ : bounded J) (hJne : J≠[])
    (hM : bounded (N152CarrySeparation.NeutralRunInverse.aligned (5::J) 0 1))
    (hV : bounded V) (hVtailne : V.tail≠[]) (hR : bounded R)
    (hJ02 : J.headD 0=0 ∨ J.headD 0=2)
    (hJr : exitCarry J.reverse 1=0) (hV6 : V.headD 0=6)
    (hmap36 : phase36AfterFourteen
      (N152CarrySeparation.NeutralRunInverse.aligned (5::J) 0 1)=V++[4])
    (hRword : R=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hmap38 : phase8Prefix R 8=Z)
    (hallowed : Z.tail.headD 0=0 ∨ Z.tail.headD 0=1 ∨
      Z.tail.headD 0=2 ∨ Z.tail.headD 0=5 ∨ Z.tail.headD 0=6) :
    ∃ j A m T n N,
      J=j::A ∧ bounded A ∧
      V=6::m::T ∧ bounded T ∧
      R=12::n::N ∧ bounded N ∧
      N=N152CarrySeparation.NeutralRunInverse.aligned T 0 0 ∧
      exitCarry V.tail.reverse 0=0 ∧
      ZeroTwoFollowingRows j (exitCarry A.reverse 1) m
        (exitCarry T.reverse 0) n (Z.tail.headD 0) := by
  cases J with
  | nil => exact False.elim (hJne rfl)
  | cons j A =>
    have hj02 : j=0 ∨ j=2 := hJ02
    have hj2 : j≤2 := by
      rcases hj02 with h0|h2
      · simpa only [h0] using (by decide : (0:Nat)≤2)
      · simpa only [h2] using (by decide : (2:Nat)≤2)
    have hA : bounded A := by
      intro a ha
      exact hJ a (List.mem_cons_of_mem j ha)
    let c := exitCarry A.reverse 1
    have hc : c≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hjlt : j<10 := Nat.lt_of_le_of_lt hj2 (by decide : 2<10)
    have hjclt : j+c<10 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add hj2 hc) (by decide : 2+1<10)
    have hjm : j%10=j := Nat.mod_eq_of_lt hjlt
    have hjd : j/10=0 := Nat.div_eq_of_lt hjlt
    have hjcm : (j+c)%10=j+c := Nat.mod_eq_of_lt hjclt
    let e := 2*j+c
    let B := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
    have hJal : N152CarrySeparation.NeutralRunInverse.aligned (j::A) 0 1=e::B := by
      have hh := aligned_cons j A 0 1
      change N152CarrySeparation.NeutralRunInverse.aligned (j::A) 0 1=
        (j%10+(j+c)%10)::
          N152CarrySeparation.NeutralRunInverse.aligned A (j/10) 1 at hh
      rw [hjm,hjcm,hjd] at hh
      simpa only [e,B,Nat.two_mul,Nat.add_assoc] using hh
    have hMword :
        N152CarrySeparation.NeutralRunInverse.aligned (5::j::A) 0 1=10::e::B := by
      simpa only [Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,hJr,
        Nat.reduceAdd,hJal] using aligned_cons 5 (j::A) 0 1
    have hB : bounded B := by
      intro a ha
      apply hM a
      rw [hMword]
      exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem e ha)
    have he5 : e≤5 := by
      change 2*j+c≤5
      exact (Nat.add_le_add (Nat.mul_le_mul_left 2 hj2) hc)
    let r := exitCarry B.reverse 0
    have hr : r≤1 := exit_bound B.reverse 0 (by decide)
      (fun a ha => hB a (List.mem_reverse.mp ha))
    have herlt : e+r<10 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add he5 hr) (by decide : 5+1<10)
    have her : exitCarry (e::B).reverse 0=0 := by
      rw [List.reverse_cons,exit_append]
      change (e+r)/10=0
      exact Nat.div_eq_of_lt herlt
    have he1lt : e+1<10 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right he5 1) (by decide : 5+1<10)
    have he1m : (e+1)%10=e+1 := Nat.mod_eq_of_lt he1lt
    cases V with
    | nil =>
      have hz : (0:Nat)=6 := hV6
      exact False.elim ((by decide : (0:Nat)≠6) hz)
    | cons v U =>
      have hv6 : v=6 := hV6
      subst v
      cases U with
      | nil => exact False.elim (hVtailne rfl)
      | cons m T =>
        have hT : bounded T := by
          intro a ha
          exact hV a (List.mem_cons_of_mem 6 (List.mem_cons_of_mem m ha))
        have hm : m=e+1 := by
          have hh := congrArg (fun X : List Nat => X.tail.headD 0) hmap36
          rw [hMword] at hh
          simp only [phase36_second_cell,List.cons_append,List.tail_cons,
            List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,her,he1m,
            Nat.reduceMod,Nat.add_zero] at hh
          exact hh.symm
        have hm6 : m≤6 := by
          rw [hm]
          exact Nat.add_le_add_right he5 1
        let d := exitCarry T.reverse 0
        have hd : d≤1 := exit_bound T.reverse 0 (by decide)
          (fun a ha => hT a (List.mem_reverse.mp ha))
        have hmdlt : m+d<10 :=
          Nat.lt_of_le_of_lt (Nat.add_le_add hm6 hd) (by decide : 6+1<10)
        have hmt : m<10 := Nat.lt_of_le_of_lt hm6 (by decide : 6<10)
        have hmr : exitCarry (m::T).reverse 0=0 := by
          rw [List.reverse_cons,exit_append]
          change (m+d)/10=0
          exact Nat.div_eq_of_lt hmdlt
        let n := 2*m+d
        let N := N152CarrySeparation.NeutralRunInverse.aligned T 0 0
        have hTailAl :
            N152CarrySeparation.NeutralRunInverse.aligned (m::T) 0 0=n::N := by
          have hh := aligned_cons m T 0 0
          change N152CarrySeparation.NeutralRunInverse.aligned (m::T) 0 0=
            (m%10+(m+d)%10)::
              N152CarrySeparation.NeutralRunInverse.aligned T (m/10) 0 at hh
          rw [Nat.mod_eq_of_lt hmt,Nat.mod_eq_of_lt hmdlt,
            Nat.div_eq_of_lt hmt] at hh
          simpa only [n,N,Nat.two_mul,Nat.add_assoc] using hh
        have hRshape : R=12::n::N := by
          have hh := hRword.trans (aligned_cons 6 (m::T) 0 0)
          simpa only [Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,hmr,
            Nat.reduceAdd,hTailAl] using hh
        have hN : bounded N := by
          intro a ha
          apply hR a
          rw [hRshape]
          exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem n ha)
        have hnN : bounded (n::N) := by
          intro a ha
          apply hR a
          rw [hRshape]
          exact List.mem_cons_of_mem 12 ha
        let q := exitCarry N.reverse 0
        have hq : q≤1 := exit_bound N.reverse 0 (by decide)
          (fun a ha => hN a (List.mem_reverse.mp ha))
        have hnr : exitCarry (n::N).reverse 0=(n+q)/10 := by
          simp only [List.reverse_cons,exit_append,exitCarry,q]
        have hnq : (n+q)/10≤1 := by
          have hh := exit_bound (n::N).reverse 0 (by decide)
            (fun a ha => hnN a (List.mem_reverse.mp ha))
          rw [hnr] at hh
          exact hh
        have hp : Z.tail.headD 0=(n+1)%10+2+(n+q)/10 := by
          have hh := congrArg (fun X : List Nat => X.tail.headD 0) hmap38
          rw [hRshape] at hh
          simp only [phase38_second_cell,Nat.reduceAdd,Nat.reduceDiv,hnr] at hh
          rw [twelve_mod_small ((n+q)/10) hnq] at hh
          simpa only [Nat.add_assoc] using hh.symm
        have hrows := zero_two_scalar_rows j c m d n q (Z.tail.headD 0)
          hj02 hc hd hq hm rfl hp hallowed
        exact ⟨j,A,m,T,n,N,rfl,hA,rfl,hT,hRshape,hN,rfl,hmr,hrows⟩

abbrev ZeroTwoFollowingTrace (Q : Nat → List Nat) : Prop :=
  ∃ J V R j A m T n N,
    Q 35=7::5::J ∧ bounded J ∧ J≠[] ∧
    J=j::A ∧ bounded A ∧ (j=0 ∨ j=2) ∧
    exitCarry J 0=1 ∧ exitCarry J.reverse 1=0 ∧
    Q 36=14::N152CarrySeparation.NeutralRunInverse.aligned (5::J) 0 1 ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned (5::J) 0 1) ∧
    phase36AfterFourteen
      (N152CarrySeparation.NeutralRunInverse.aligned (5::J) 0 1)=V++[4] ∧
    Q 37=8::V ∧ bounded V ∧ V=6::m::T ∧ bounded T ∧ V.tail≠[] ∧
    exitCarry V 0=0 ∧ exitCarry V.reverse 0=0 ∧
    exitCarry V.tail.reverse 0=0 ∧
    R=N152CarrySeparation.NeutralRunInverse.aligned V 0 0 ∧
    bounded R ∧ R=12::n::N ∧ bounded N ∧
    N=N152CarrySeparation.NeutralRunInverse.aligned T 0 0 ∧
    Q 38=R++[8] ∧ phase8Prefix (Q 38) 8=Q 39++[16] ∧
    phase8Prefix R 8=Q 39 ∧
    ZeroTwoFollowingRows j (exitCarry A.reverse 1) m
      (exitCarry T.reverse 0) n ((Q 39).tail.headD 0)

/-- The original head12 trace and actual phase43 source remain. The new
carry is after Q37's third cell, not after its entire (m::T) suffix. -/
theorem returning_phase35_five_zero_two_following_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hfive : (Q 35).tail.headD 0=5)
    (hzeroTwo : (Q 35).tail.tail.headD 0=0 ∨
      (Q 35).tail.tail.headD 0=2) :
    Head12CompleteTrace Q ∧ FortyThreeSixSourceTrace Q ∧
      ZeroTwoFollowingTrace Q ∧
      ((Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6) ∧
      ((Q 35).tail.tail.headD 0=0 →
        exitCarry (Q 35).tail.tail.tail.reverse 1=0) ∧
      ((Q 35).tail.tail.headD 0=2 →
        (exitCarry (Q 35).tail.tail.tail.reverse 1=0 ∧
          exitCarry (Q 37).tail.tail.tail.reverse 0=1) ∨
        (exitCarry (Q 35).tail.tail.tail.reverse 1=1 ∧
          exitCarry (Q 37).tail.tail.tail.reverse 0=0)) := by
  have hkeep := returning_phase33_head12_complete_coupling Q h
  have hpre : Phase33TwelvePreimageTrace Q := hkeep.2.2.2.2.2.2.2.1
  obtain ⟨T33,h33,hT33,hTr33,hTf33,hsource,hpreRest⟩ := hpre
  obtain ⟨b,K,u,L,s,J,V,hTb,hK,hKne,hLword,hL,h34,h35,hJ,hJne,
    hsourceRows,hKf,hJf,h36,h37,hV,hVne,hVtailne,hVhead,hVlo,hVhi,
    hVr,hVnine,hcut34,hcut36,hJK,hVJ⟩ := hsource
  have hs5 : s=5 := by
    simpa only [h35,List.tail_cons,List.headD_cons] using hfive
  subst s
  have hJ02 : J.headD 0=0 ∨ J.headD 0=2 := by
    simpa only [h35,List.tail_cons] using hzeroTwo
  have hj2 : J.headD 0≤2 := by
    rcases hJ02 with h0|h2
    · simpa only [h0] using (by decide : (0:Nat)≤2)
    · simpa only [h2] using (by decide : (2:Nat)≤2)
  have hJr := small_head_reverse_one_zero J hJ hJne hj2
  have hv6 : V.headD 0=6 := by
    simpa only [hJr,Nat.reduceMul,Nat.add_zero,Nat.reduceSub] using hVhead
  have hsix : (Q 37).tail.headD 0=6 := by
    simpa only [h37,List.tail_cons] using hv6
  have h39all := returning_phase37_six_phase39_second_sources Q h hsix
  have hAllowed := h39all.2.2.1
  have h31 := hkeep.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hb36,_⟩ := h31
  have hMhead :
      N152CarrySeparation.NeutralRunInverse.aligned (5::J) 0 1=
        10::N152CarrySeparation.NeutralRunInverse.aligned J 0 1 := by
    simpa only [Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,hJr,Nat.reduceAdd]
      using aligned_cons 5 J 0 1
  have h36ten : Q 36=14::10::N152CarrySeparation.NeutralRunInverse.aligned J 0 1 := by
    simpa only [hJr,Nat.reduceMul,Nat.add_zero] using h36
  have hQ36 : Q 36=14::N152CarrySeparation.NeutralRunInverse.aligned (5::J) 0 1 :=
    h36ten.trans (congrArg (List.cons 14) hMhead.symm)
  have hM : bounded (N152CarrySeparation.NeutralRunInverse.aligned (5::J) 0 1) := by
    intro a ha
    apply hb36 a
    rw [hQ36]
    exact List.mem_cons_of_mem 14 ha
  have h3740 := hkeep.2.2.1
  obtain ⟨T37,R,Z,h37other,hT37,hT37ne,hVf,hVrev,hRword,hR,h38,
    hZword,hZ,h39,hZf,hZr,h40,hrest⟩ := h3740
  have hsame : T37=V := (List.cons.inj (h37other.symm.trans h37)).2
  subst T37
  have hmap38 : phase8Prefix R 8=Q 39 := hZword.symm.trans h39.symm
  have hmap38full : phase8Prefix (Q 38) 8=Q 39++[16] :=
    (congrArg (fun X : List Nat => phase8Prefix X 8) h38).trans
      ((phase38_terminal_eight_factor R hR).trans
        (congrArg (fun X : List Nat => X++[16]) hmap38))
  obtain ⟨j,A,m,T,n,N,hJword,hA,hVword,hT,hRshape,hN,hNword,hVtailr,hrows⟩ :=
    phase36_phase38_zero_two_rows J V R (Q 39) hJ hJne hM hV hVtailne hR
      hJ02 hJr hv6 hcut36 hRword hmap38 hAllowed
  have hj02 : j=0 ∨ j=2 := by
    simpa only [hJword,List.headD_cons] using hJ02
  have hjoined : ZeroTwoFollowingTrace Q :=
    ⟨J,V,R,j,A,m,T,n,N,h35,hJ,hJne,hJword,hA,hj02,hJf,hJr,hQ36,hM,
      hcut36,h37,hV,hVword,hT,hVtailne,hVf,hVrev,hVtailr,hRword,hR,
      hRshape,hN,hNword,h38,hmap38full,hmap38,hrows⟩
  have hports := rows_ports j (exitCarry A.reverse 1) m
    (exitCarry T.reverse 0) n ((Q 39).tail.headD 0) hrows
  have hjhead : (Q 35).tail.tail.headD 0=j := by
    simp only [h35,hJword,List.tail_cons,List.headD_cons]
  have hcword :
      exitCarry (Q 35).tail.tail.tail.reverse 1=exitCarry A.reverse 1 := by
    simp only [h35,hJword,List.tail_cons]
  have hdword :
      exitCarry (Q 37).tail.tail.tail.reverse 0=exitCarry T.reverse 0 := by
    simp only [h37,hVword,List.tail_cons]
  refine ⟨hkeep,h39all.2.1,hjoined,hports.1,?_,?_⟩
  · simpa only [hjhead,hcword] using hports.2.1
  · simpa only [hjhead,hcword,hdword] using hports.2.2

#print axioms phase36_phase38_zero_two_rows
#print axioms returning_phase35_five_zero_two_following_rows
end PhaseThirtyFiveZeroTwoFollowing
end UniformCapLeftTailDynamics
