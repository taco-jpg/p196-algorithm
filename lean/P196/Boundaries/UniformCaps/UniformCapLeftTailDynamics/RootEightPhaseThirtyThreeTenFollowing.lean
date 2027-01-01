import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTenSources

/-! Actual phase37 reverse-zero excludes the phase35 second9 alternatives.
The full terminal4 equation and same physical suffixes are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEighteenPrefix PhaseThirtyThreeTenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyThreeTenFollowing

theorem phase36_two_nine_reverse_one_impossible
    (W U A : List Nat) (hU : bounded U)
    (hg : exitCarry W.reverse 1=1)
    (hUword : U=N152CarrySeparation.NeutralRunInverse.aligned (2::9::W) 0 1)
    (hmap : phase18Prefix U=A++[4])
    (hAr : exitCarry A.tail.reverse 0=0) : False := by
  let K := N152CarrySeparation.NeutralRunInverse.aligned W 0 1
  have ht : exitCarry (9::W).reverse 1=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hg,Nat.reduceAdd,Nat.reduceDiv]
  have hUf : U=5::9::K := by
    rw [hUword,aligned_cons,aligned_cons]
    simp only [ht,hg,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,K]
  have hK : bounded K := by
    intro x hx
    apply hU x
    rw [hUf]
    exact List.mem_cons_of_mem 5 (List.mem_cons_of_mem 9 hx)
  let q := exitCarry K.reverse 0
  have hq : q≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  let r := (9+q)/10
  have hr : r≤1 := by dsimp only [r]; omega
  have htail : exitCarry (9::K).reverse 0=r := by
    simp only [List.reverse_cons,exit_append,exitCarry,q,r]
  have hwhole : exitCarry (5::9::K).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (5+exitCarry (9::K).reverse 0)/10=0
    rw [htail]
    exact Nat.div_eq_of_lt (by omega)
  have hlo : digits (5::9::K) 0=5::9::digits K 0 := by rfl
  have helo : exitCarry (5::9::K) 0=exitCarry K 0 := by rfl
  have hhi : (digits (5::9::K).reverse 0).reverse=
      (5+r)::((9+q)%10)::(digits K.reverse 0).reverse := by
    have h5 := ffba_twelve_nine_nine_reverse_digits_cons 5 (9::K) 0
    have h9 := ffba_twelve_nine_nine_reverse_digits_cons 9 K 0
    rw [h9,htail] at h5
    have hm : (5+r)%10=5+r := Nat.mod_eq_of_lt (by omega)
    rw [hm] at h5
    simpa only [q] using h5
  let R := List.zipWith (·+·) (digits K 0++[2+exitCarry K 0])
    (((9+q)%10)::(digits K.reverse 0).reverse)
  have hf : phase18Prefix (5::9::K)=8::(14+r)::R := by
    simp only [phase18Prefix,hlo,helo,hhi,hwhole,Nat.reduceAdd,
      Nat.add_zero,List.cons_append,List.zipWith_cons_cons,R]
    congr 2
    omega
  have hcut : 8::(14+r)::R=A++[4] := by
    rw [hUf] at hmap
    exact hf.symm.trans hmap
  have hlen := congrArg (fun X : List Nat => X.length) hcut
  have hRlen : R.length=K.length+1 := by simp [R,digits_length]
  cases A with
  | nil =>
    simp only [List.length_cons,List.length_nil,List.length_append] at hlen
    omega
  | cons a A1 =>
    cases A1 with
    | nil =>
      simp only [List.length_cons,List.length_nil,List.length_append] at hlen
      omega
    | cons d Z =>
      have heq : 8=a ∧ 14+r=d ∧ R=Z++[4] := by
        simpa only [List.cons_append,List.cons.injEq] using hcut
      have hout : (d+exitCarry Z.reverse 0)/10=0 := by
        simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hAr
      omega

abbrev TenFollowingTrace (Q : Nat → List Nat) : Prop :=
  ∃ b S L W,
    Q 33=10::b::S ∧ bounded S ∧ S≠[] ∧ (b=4 ∨ b=9) ∧
    exitCarry S.reverse 1=0 ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned S ((b+1)/10) 1 ∧
    bounded L ∧ Q 34=0::9::L ∧ exitCarry L.reverse 1=1 ∧
    Q 35=2::10::W ∧ bounded W ∧ W≠[] ∧
    phase34AfterSecond L 9=W++[10] ∧ W.length=S.length ∧
    Q 36=5::(exitCarry W.reverse 1)::
      N152CarrySeparation.NeutralRunInverse.aligned W 1 1 ∧
    exitCarry W.reverse 1≤1

theorem phase31_trace_phase33_ten_following
    (Q : Nat → List Nat) (htrace : PhaseThirtyOneThirtyEightTrace Q)
    (h10 : (Q 33).headD 0=10) : TenFollowingTrace Q := by
  obtain ⟨T,h33,hT,hTr,hsuffix⟩ := phase31_trace_phase33_ten_sources Q htrace h10
  obtain ⟨b,S,u,L,v,W,hTform,hS,hSne,hLdef,hL,hD,hE,hW,hWne,
    hcut,hlen,hsource,houtputs⟩ := hsuffix
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hrow36,_,_,h36,hm36,
    _,_,_,_,_,hr37⟩ := htrace
  have hv10 : v=10 := by
    rcases houtputs with ⟨_,_,hv9,hg⟩|⟨_,_,hv⟩|⟨_,hv9,hg⟩
    · exact False.elim (phase36_two_nine_reverse_one_impossible W (Q 36) (Q 37)
        h36 hg (by simpa only [hE,hv9] using hrow36) hm36 hr37)
    · exact hv
    · exact False.elim (phase36_two_nine_reverse_one_impossible W (Q 36) (Q 37)
        h36 hg (by simpa only [hE,hv9] using hrow36) hm36 hr37)
  have hretained : u=9 ∧ exitCarry L.reverse 1=1 := by
    rcases houtputs with ⟨hu,hq,hv,_⟩|⟨hu,hq,_⟩|⟨_,hv,_⟩
    · omega
    · exact ⟨hu,hq⟩
    · omega
  have hsource' : (b=4 ∨ b=9) ∧ exitCarry S.reverse 1=0 := by
    rcases hsource with ⟨hb,hc,_⟩|⟨_,_,hu⟩|⟨hb,hc,_⟩
    · exact ⟨Or.inl hb,hc⟩
    · omega
    · exact ⟨Or.inr hb,hc⟩
  have hg : exitCarry W.reverse 1≤1 := exit_bound W.reverse 1 (by decide)
    (fun x hx => hW x (List.mem_reverse.mp hx))
  have h10tail : exitCarry (10::W).reverse 1=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    omega
  have h36word : Q 36=5::(exitCarry W.reverse 1)::
      N152CarrySeparation.NeutralRunInverse.aligned W 1 1 := by
    rw [hrow36,hE,hv10,aligned_cons,aligned_cons]
    have hm : (10+exitCarry W.reverse 1)%10=exitCarry W.reverse 1 := by omega
    simp only [h10tail,hm,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add]
  refine ⟨b,S,L,W,?_,hS,hSne,hsource'.1,hsource'.2,hLdef,hL,?_,
    hretained.2,?_,hW,hWne,?_,hlen,h36word,hg⟩
  · simpa only [hTform] using h33
  · simpa only [hretained.1] using hD
  · simpa only [hv10] using hE
  · simpa only [hretained.1] using hcut

theorem returning_phase33_ten_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h10 : (Q 33).headD 0=10) :
    PhaseThirtyOneThirtyEightTrace Q ∧ TenFollowingTrace Q := by
  have htrace := returning_phase31_thirty_eight_trace Q h
  exact ⟨htrace,phase31_trace_phase33_ten_following Q htrace h10⟩

#print axioms phase36_two_nine_reverse_one_impossible
#print axioms phase31_trace_phase33_ten_following
#print axioms returning_phase33_ten_following
end PhaseThirtyThreeTenFollowing
end UniformCapLeftTailDynamics
