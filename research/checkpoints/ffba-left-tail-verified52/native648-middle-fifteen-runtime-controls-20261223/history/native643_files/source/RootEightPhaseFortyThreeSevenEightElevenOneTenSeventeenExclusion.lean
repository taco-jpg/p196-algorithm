import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenSeventeen

/-! The actual phase44 predecessor and later ten trace constrain the SAME
phase49 suffix. Source-only pending native verification. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenEightElevenOneTen
open PhaseFortyThreeSevenEightElevenOneTenPreimages
open PhaseFortyThreeSevenEightElevenOneTenSeventeen
namespace PhaseFortyThreeSevenEightElevenOneTenSeventeenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem small_quotient_zero (a r : Nat) (ha : a≤7) (hr : r≤1) :
    (a+r)/10=0 := by omega

private theorem six_lower_scalar (a l k r v : Nat) (hk : 6≤k)
    (h : (a+l)%10+(k+r)=v) : 6≤v := by omega

private theorem seven_mod (r : Nat) (hr : r≤1) : (7+r)%10=7+r := by omega
private theorem sixteen_mod (r : Nat) (hr : r≤1) : (16+r)%10=6+r := by omega

private theorem large_zero_alignment_scalar
    (e r c t : Nat) (he : 6≤e) (hr : r≤1) (ht : t≤1)
    (hEq : (e+r)/10=0) (hC : c=(e+1)%10+(e+r)%10)
    (hCq : (c+t)/10=0) : e=9 ∧ c=9 := by omega

private theorem nine_one_port (r : Nat) (hr : r≤1)
    (h : (9+r)/10=1) : r=1 := by omega

private theorem one_plus_small (r s : Nat) (hr : r≤1)
    (h : 1+r=s) : s≤2 := by omega

private theorem aligned_small_scalar (s r : Nat) (hs : s≤2) (hr : r≤1) :
    (s+1)%10+(s+r)%10≤6 := by omega

private theorem mod_one_small_scalar (d c : Nat) (hd : d≤6)
    (h : d%10+1=c) : c≤7 := by omega

/-- An empty word retains its inlet, so nonemptiness is explicit. -/
theorem small_head_reverse_exit_zero
    (A : List Nat) (i : Nat) (hi : i≤1) (hA : bounded A)
    (hAne : A≠[]) (hHead : A.headD 0≤7) : exitCarry A.reverse i=0 := by
  cases A with
  | nil => exact False.elim (hAne rfl)
  | cons a T =>
    have hT : bounded T := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    have hr : exitCarry T.reverse i≤1 := exit_bound T.reverse i hi
      (fun x hx => hT x (List.mem_reverse.mp hx))
    have ha : a≤7 := by simpa only [List.headD_cons] using hHead
    simpa only [List.reverse_cons,exit_append,exitCarry] using
      small_quotient_zero a (exitCarry T.reverse i) ha hr

/-- The singleton source gives following output15. Other sources retain
the true forward digit and the actual reverse carry. -/
theorem phase44_following_head_lower
    (B E : List Nat) (hB : bounded B) (hBne : B≠[]) (hEne : E≠[])
    (hHeads : B.headD 0=7 ∨ B.headD 0=16)
    (hcut : tenSeventeenPhase44Tail B=(14::E)++[16]) : 6≤E.headD 0 := by
  obtain ⟨b,T,hBword⟩ := List.exists_cons_of_ne_nil hBne
  obtain ⟨e,U,hEword⟩ := List.exists_cons_of_ne_nil hEne
  have hT : bounded T := by
    intro x hx
    apply hB x
    rw [hBword]
    exact List.mem_cons_of_mem b hx
  have hr : exitCarry T.reverse 0≤1 := exit_bound T.reverse 0 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hb : b=7 ∨ b=16 := by simpa only [hBword,List.headD_cons] using hHeads
  have hmap : tenSeventeenPhase44Tail (b::T)=(14::e::U)++[16] := by
    simpa only [hBword,hEword] using hcut
  have hh := congrArg (fun X : List Nat => X.tail.headD 0) hmap
  rcases hb with hb7 | hb16
  · subst b
    have hm := seven_mod (exitCarry T.reverse 0) hr
    unfold tenSeventeenPhase44Tail at hh
    rw [ffba_seven_six_zero_reverse_digits_cons 7 T 0,hm] at hh
    cases T with
    | nil =>
      have he : (15:Nat)=e := by
        simpa only [digits,exitCarry,List.reverse_nil,List.cons_append,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod] using hh
      simpa only [hEword,List.headD_cons,←he] using (by decide : (6:Nat)≤15)
    | cons a V =>
      have he : a%10+(7+exitCarry (a::V).reverse 0)=e := by
        simpa only [digits,List.cons_append,List.zipWith_cons_cons,
          List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,Nat.add_zero] using hh
      have hle := six_lower_scalar a 0 7 (exitCarry (a::V).reverse 0) e
        (by decide) he
      simpa only [hEword,List.headD_cons] using hle
  · subst b
    have hm := sixteen_mod (exitCarry T.reverse 0) hr
    unfold tenSeventeenPhase44Tail at hh
    rw [ffba_seven_six_zero_reverse_digits_cons 16 T 0,hm] at hh
    cases T with
    | nil =>
      have he : (15:Nat)=e := by
        simpa only [digits,exitCarry,List.reverse_nil,List.cons_append,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod] using hh
      simpa only [hEword,List.headD_cons,←he] using (by decide : (6:Nat)≤15)
    | cons a V =>
      have he : (a+1)%10+(6+exitCarry (a::V).reverse 0)=e := by
        simpa only [digits,List.cons_append,List.zipWith_cons_cons,
          List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod] using hh
      have hle := six_lower_scalar a 1 6 (exitCarry (a::V).reverse 0) e
        (by decide) he
      simpa only [hEword,List.headD_cons] using hle

/-- Both reflected exits are0 for the actual low1/high1 alignment. -/
theorem large_zero_alignment_heads
    (E C : List Nat) (hE : bounded E) (hC : bounded C)
    (hEne : E≠[]) (hCne : C≠[]) (hLower : 6≤E.headD 0)
    (hEr : exitCarry E.reverse 1=0) (hCr : exitCarry C.reverse 1=0)
    (hword : C=aligned E 1 1) : E.headD 0=9 ∧ C.headD 0=9 := by
  obtain ⟨e,U,hEword⟩ := List.exists_cons_of_ne_nil hEne
  obtain ⟨c,T,hCword⟩ := List.exists_cons_of_ne_nil hCne
  have hU : bounded U := by
    intro x hx
    apply hE x
    rw [hEword]
    exact List.mem_cons_of_mem e hx
  have hT : bounded T := by
    intro x hx
    apply hC x
    rw [hCword]
    exact List.mem_cons_of_mem c hx
  have hr : exitCarry U.reverse 1≤1 := exit_bound U.reverse 1 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  have ht : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have he : 6≤e := by simpa only [hEword,List.headD_cons] using hLower
  have hEq : (e+exitCarry U.reverse 1)/10=0 := by
    simpa only [hEword,List.reverse_cons,exit_append,exitCarry] using hEr
  have hCq : (c+exitCarry T.reverse 1)/10=0 := by
    simpa only [hCword,List.reverse_cons,exit_append,exitCarry] using hCr
  have hc : c=(e+1)%10+(e+exitCarry U.reverse 1)%10 := by
    simpa only [hCword,hEword,aligned_cons,List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hword
  have hRows := large_zero_alignment_scalar e (exitCarry U.reverse 1) c
    (exitCarry T.reverse 1) he hr ht hEq hc hCq
  simpa only [hEword,hCword,List.headD_cons] using hRows

/-- The complete residual and low0/high1 alignment force the SAME
phase49 following head to be1 or2. -/
theorem nine_boundary_small_following
    (C J F S : List Nat) (hJ : bounded J) (hF : bounded F)
    (hCne : C≠[]) (hJne : J≠[]) (hFne : F≠[]) (hSne : S≠[])
    (hC9 : C.headD 0=9) (hJr : exitCarry J.reverse 1=1)
    (hJword : J=List.zipWith (·+·) (digits C 1++[4+exitCarry C 1])
      (9::(digits C.reverse 1).reverse))
    (hFword : F=aligned J 0 1)
    (hcut : tenSeventeenPhase48Tail F=S++[4]) : S.headD 0≤2 := by
  obtain ⟨c,V,hCword⟩ := List.exists_cons_of_ne_nil hCne
  have hc9 : c=9 := by simpa only [hCword,List.headD_cons] using hC9
  have hJ9 : J.headD 0=9 := by
    simpa only [hCword,hc9,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.reduceAdd,Nat.reduceMod] using
        congrArg (fun X : List Nat => X.headD 0) hJword
  obtain ⟨j,T,hJcons⟩ := List.exists_cons_of_ne_nil hJne
  have hj9 : j=9 := by simpa only [hJcons,List.headD_cons] using hJ9
  have hT : bounded T := by
    intro x hx
    apply hJ x
    rw [hJcons]
    exact List.mem_cons_of_mem j hx
  have ht : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hquot : (9+exitCarry T.reverse 1)/10=1 := by
    simpa only [hJcons,hj9,List.reverse_cons,exit_append,exitCarry] using hJr
  have hTr : exitCarry T.reverse 1=1 := nine_one_port _ ht hquot
  have hF9 : F.headD 0=9 := by
    simpa only [hJcons,hj9,aligned_cons,hTr,List.headD_cons,
      Nat.reduceAdd,Nat.reduceMod] using congrArg (fun X : List Nat => X.headD 0) hFword
  obtain ⟨f,U,hFcons⟩ := List.exists_cons_of_ne_nil hFne
  obtain ⟨s,W,hScons⟩ := List.exists_cons_of_ne_nil hSne
  have hf9 : f=9 := by simpa only [hFcons,List.headD_cons] using hF9
  have hfr : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hs : 1+exitCarry F.reverse 0=s := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hcut
    simp only [tenSeventeenPhase48Tail,hFcons,hf9,hScons,digits,
      List.cons_append,List.zipWith_cons_cons,List.headD_cons,
      Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at hh
    simpa only [hFcons,hf9] using hh
  have hsmall := one_plus_small (exitCarry F.reverse 0) s hfr hs
  simpa only [hScons,List.headD_cons] using hsmall

/-- The SAME ten-trace words give c0/b1/q1, yet C.head is at most7. -/
theorem ten_trace_fifth_not_small
    (Q : Nat → List Nat) (hTen : ElevenOneTenTrace Q) :
    ¬((Q 49).tail.tail.tail.tail.headD 0≤2) := by
  intro hsmall
  obtain ⟨c,b,a,q,g,v,S,D,C,F,H,h49,h50,h51,h52,h53,hDword,hFword,
    hS,hD,hC,hF,hH,hSne,hDne,hCne,hFne,hHne,hcdef,hqdef,
    hSf,hCf,hHf,hRows,hDlen,hClen,hFlen,hHlen,h50cut,h50full,h52cut,h52full⟩ := hTen
  have hSsmall : S.headD 0≤2 := by simpa only [h49,List.tail_cons] using hsmall
  have hSr : exitCarry S.reverse 0=0 := small_head_reverse_exit_zero S 0
    (by decide) hS hSne (Nat.le_trans hSsmall (by decide : (2:Nat)≤7))
  have hc0 : c=0 := hcdef.trans hSr
  have hSelected : b=1 ∧ q=1 := by
    rcases hRows with h0 | h1 | h2
    · exact ⟨h0.2.1,h0.2.2.2.1⟩
    · exact False.elim ((by decide : (0:Nat)≠1) (hc0.symm.trans h1.1))
    · exact False.elim ((by decide : (0:Nat)≠1) (hc0.symm.trans h2.1))
  obtain ⟨s,U,hScons⟩ := List.exists_cons_of_ne_nil hSne
  have hs : s≤2 := by simpa only [hScons,List.headD_cons] using hSsmall
  have hU : bounded U := by
    intro x hx
    apply hS x
    rw [hScons]
    exact List.mem_cons_of_mem s hx
  have hu : exitCarry U.reverse 0≤1 := exit_bound U.reverse 0 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  have hDhead : D.headD 0=(s+1)%10+(s+exitCarry U.reverse 0)%10 := by
    simpa only [hScons,aligned_cons,List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hDword
  have hDsmall : D.headD 0≤6 := by
    rw [hDhead]
    exact aligned_small_scalar s (exitCarry U.reverse 0) hs hu
  have hDr : exitCarry D.reverse 0=0 := small_head_reverse_exit_zero D 0
    (by decide) hD hDne (Nat.le_trans hDsmall (by decide : (6:Nat)≤7))
  obtain ⟨d,V,hDcons⟩ := List.exists_cons_of_ne_nil hDne
  obtain ⟨z,T,hCcons⟩ := List.exists_cons_of_ne_nil hCne
  have hd : d≤6 := by simpa only [hDcons,List.headD_cons] using hDsmall
  have hz : d%10+1=z := by
    have hh := congrArg (fun X : List Nat => X.headD 0) h50full
    unfold tenPhase50Tail at hh
    rw [hSelected.1,hDr] at hh
    simpa only [hDcons,hCcons,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.add_zero] using hh
  have hCsmall : C.headD 0≤7 := by
    simpa only [hCcons,List.headD_cons] using mod_one_small_scalar d z hd hz
  have hCr : exitCarry C.reverse 1=0 := small_head_reverse_exit_zero C 1
    (by decide) hC hCne hCsmall
  have hq0 : q=0 := hqdef.trans hCr
  exact (by decide : (0:Nat)≠1) (hq0.symm.trans hSelected.2)

/-- Identify both actual suffixes through their literal Q45 and Q49 words. -/
theorem ten_seventeen_joined_impossible
    (Q : Nat → List Nat) (h : TenSeventeenJoinedTrace Q) : False := by
  have hPre : ElevenOneTenPhase46JoinedTrace Q := h.1
  have hForward : TenSeventeenForwardTrace Q := h.2.2.1
  have hPred : TenSeventeenPredecessorTrace Q := h.2.2.2
  obtain ⟨E,C,J,F,S,h45,h46,h47,h48,h49,hE,hC,hJ,hF,hS,
    hEne,hCne,hJne,hFne,hSne,hCword,hFword,hEf,hEr,hCr,hJf,hJr,hSf,
    hJword,hPhase48,hForwardRest⟩ := hForward
  obtain ⟨L,M,B,Ep,h43p,h44p,h45p,hL,hM,hB,hEp,hLne,hMne,hBne,hEpne,
    hLf,hLr,hLset,hMword,hMshape,hMr,hMap,hCut,hRows⟩ := hPred
  have hEpEq : Ep=E :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj
      (List.cons.inj (h45p.symm.trans h45)).2).2).2).2).2
  have hCutE : tenSeventeenPhase44Tail B=(14::E)++[16] := by
    simpa only [hEpEq] using hCut
  have hHeads : B.headD 0=7 ∨ B.headD 0=16 :=
    hRows.elim (fun hh => Or.inl hh.1) (fun hh => Or.inr hh.1)
  have hLower := phase44_following_head_lower B E hB hBne hEne hHeads hCutE
  have hNine := large_zero_alignment_heads E C hE hC hEne hCne hLower hEr hCr hCword
  have hSmall := nine_boundary_small_following C J F S hJ hF hCne hJne hFne hSne
    hNine.2 hJr hJword hFword hPhase48
  apply ten_trace_fifth_not_small Q hPre.1.2.2
  simpa only [h49,List.tail_cons] using hSmall

theorem returning_phase43_seven_eight_eleven_one_ten_fourth_ne_seventeen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) (h8 : (Q 49).tail.headD 0=8)
    (h11 : (Q 49).tail.tail.headD 0=11)
    (hc1 : exitCarry (Q 49).tail.tail.tail.reverse 0=1)
    (ht10 : (Q 49).tail.tail.tail.headD 0=10) :
    (Q 45).tail.tail.tail.headD 0≠17 := by
  intro h17
  exact ten_seventeen_joined_impossible Q
    ((returning_phase43_seven_eight_eleven_one_ten_seventeen_sources Q h hsix hp hk7 h8).2
      h11 hc1 ht10 h17)

theorem returning_phase12_two_second9_seven_eight_eleven_one_ten_fourth_ne_seventeen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) (h8 : (Q 49).tail.headD 0=8)
    (h11 : (Q 49).tail.tail.headD 0=11)
    (hc1 : exitCarry (Q 49).tail.tail.tail.reverse 0=1)
    (ht10 : (Q 49).tail.tail.tail.headD 0=10) :
    (Q 45).tail.tail.tail.headD 0≠17 := by
  intro h17
  exact ten_seventeen_joined_impossible Q
    ((returning_phase12_two_second9_seven_eight_eleven_one_ten_seventeen_sources
      Q h P hrow12 h9 hk7 h8).2 h11 hc1 ht10 h17)

end PhaseFortyThreeSevenEightElevenOneTenSeventeenExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeenExclusion.small_head_reverse_exit_zero
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeenExclusion.phase44_following_head_lower
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeenExclusion.large_zero_alignment_heads
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeenExclusion.nine_boundary_small_following
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeenExclusion.ten_trace_fifth_not_small
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeenExclusion.ten_seventeen_joined_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeenExclusion.returning_phase43_seven_eight_eleven_one_ten_fourth_ne_seventeen
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneTenSeventeenExclusion.returning_phase12_two_second9_seven_eight_eleven_one_ten_fourth_ne_seventeen
