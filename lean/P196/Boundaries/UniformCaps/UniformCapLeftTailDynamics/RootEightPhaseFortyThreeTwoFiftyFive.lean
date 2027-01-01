import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoTrailingSources

/-! The actual uniform phase54/55 maps retain their complete terminal4/8
boundaries and extend the SAME K2 suffix beyond phase53. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseThirtyThreeTwelveCoupledTrace PhaseFiftyHeadExclusion
open PhaseFiftyOneFiftyThreeComplete PhaseFortyThreeTwoSameJ
open PhaseFortyThreeTwoTrailingSources PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoFiftyFive

def phase54Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
    ((8+exitCarry D.reverse 0)::(digits D.reverse 0).reverse)

def phase54HeadResidual (A : List Nat) (a : Nat) : List Nat :=
  List.zipWith (·+·) (digits A 1++[2+exitCarry A 1])
    (((a+exitCarry A.reverse 0)%10)::(digits A.reverse 0).reverse)

/-- The phase54 high pad retains the actual reverse-zero outlet.
The whole terminal4 survives cancellation of the two uniform collar cells. -/
theorem phase54_two_complete (D Z : List Nat)
    (h : Accept (leftFrame (tableFrame 54) 0 2 4)
      (D++[2,2]) (Z++[4,4])) :
    phase54Prefix D=Z++[4] := by
  have hD : bounded D := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry D 1≤1 := exit_bound D 1 (by decide) hD
  have hr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hfq : (2+exitCarry D 1)/10=0 := by omega
  have hfm : (2+exitCarry D 1)%10=2+exitCarry D 1 := by omega
  have hlo : digits (D++[2,2]) 1=digits D 1++[2+exitCarry D 1,2] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (D++[2,2]).reverse 0).reverse=
      (digits D.reverse 0).reverse++[2,2] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (D++[2,2]).reverse 0=exitCarry D.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hl : (tableFrame 54).lowIn=1 := rfl
  have hH0 : (tableFrame 54).highLeft0=[8] := rfl
  have hH1 : (tableFrame 54).highLeft1=[9] := rfl
  have hR : (tableFrame 54).highRight0=[] := rfl
  have hTL : (tableFrame 54).targetLeft=[] := rfl
  have hTR : (tableFrame 54).targetRight.length=1 := rfl
  have hpad :
      (if exitCarry (D++[2,2]).reverse 0=0 then
        (tableFrame 54).highLeft0 else (tableFrame 54).highLeft1)=
      [8+exitCarry D.reverse 0] := by
    rw [hex]
    by_cases hz : exitCarry D.reverse 0=0
    · simp [hz,hH0]
    · have he : exitCarry D.reverse 0=1 := by omega
      simp [he,hH1]
  have hwnd : window (D++[2,2]) 1 0 [2]
      [8+exitCarry D.reverse 0] []=Z++[4,4,4] := by
    simpa only [frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,hpad,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits D 1++[2+exitCarry D 1]).length=
      ((8+exitCarry D.reverse 0)::(digits D.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [2,2]) (l₂' := [2,2]) hlen
  have hraw : window (D++[2,2]) 1 0 [2]
      [8+exitCarry D.reverse 0] []=phase54Prefix D++[4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [phase54Prefix,List.append_assoc,List.cons_append,
      List.nil_append,List.append_nil,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : phase54Prefix D++[4,4]=(Z++[4])++[4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  exact List.append_cancel_right he

/-- The full uniform4/8 boundary fixes forward inlet1 outlet0.
The original phase55 prefix guard fixes the actual reverse-zero outlet1. -/
theorem phase55_four_complete (A Z : List Nat)
    (h : Accept (leftFrame (tableFrame 55) 0 4 8)
      (A++[4,4]) (Z++[8,8])) :
    exitCarry A 1=0 ∧ exitCarry A.reverse 0=1 ∧
      Z=N152CarrySeparation.NeutralRunInverse.aligned A 1 0 := by
  have hA : bounded A := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hf : exitCarry A 1≤1 := exit_bound A 1 (by decide) hA
  have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hfq : (4+exitCarry A 1)/10=0 := by omega
  have hfm : (4+exitCarry A 1)%10=4+exitCarry A 1 := by omega
  have hlo : digits (A++[4,4]) 1=digits A 1++[4+exitCarry A 1,4] := by
    simp [digits_append,digits,hfq,hfm]
  have hhi : (digits (A++[4,4]).reverse 0).reverse=
      (digits A.reverse 0).reverse++[4,4] := by
    simp [List.reverse_append,digits]
  have hex : exitCarry (A++[4,4]).reverse 0=exitCarry A.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  have hp0 : (tableFrame 55).prefix0=false := rfl
  have hp1 : (tableFrame 55).prefix1=true := rfl
  have hg : (if exitCarry A.reverse 0=0 then false else true)=true := by
    simpa only [leftFrame,hp0,hp1,hex] using h.2.1
  have hAr : exitCarry A.reverse 0=1 := by
    by_cases hz : exitCarry A.reverse 0=0
    · simp [hz] at hg
    · omega
  have hl : (tableFrame 55).lowIn=1 := rfl
  have hH0 : (tableFrame 55).highLeft0=[] := rfl
  have hH1 : (tableFrame 55).highLeft1=[] := rfl
  have hR : (tableFrame 55).highRight0.length=1 := rfl
  have hTL : (tableFrame 55).targetLeft=[] := rfl
  have hTR : (tableFrame 55).targetRight.length=1 := rfl
  have hwnd : window (A++[4,4]) 1 0 [4] [] [4]=Z++[8,8,8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,
      List.nil_append,List.append_nil,List.append_assoc,List.cons_append] using h.2.2.1
  have hlen : (digits A 1).length=(digits A.reverse 0).reverse.length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [4+exitCarry A 1,4,4]) (l₂' := [4,4,4]) hlen
  have hsum : 4+exitCarry A 1+4=8+exitCarry A 1 := by omega
  have hraw : window (A++[4,4]) 1 0 [4] [] [4]=
      N152CarrySeparation.NeutralRunInverse.aligned A 1 0++
        [8+exitCarry A 1,8,8] := by
    unfold window
    rw [hlo,hhi]
    simpa only [N152CarrySeparation.NeutralRunInverse.aligned,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil,
      List.zipWith_cons_cons,List.zipWith_nil_left,hsum,Nat.reduceAdd] using hj
  have he :
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 0++
        [8+exitCarry A 1])++[8,8]=(Z++[8])++[8,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hwnd
  have hh := List.append_cancel_right he
  have hAf : exitCarry A 1=0 := by
    have hlast := congrArg (fun X : List Nat => X.getLastD 0) hh
    simp only [List.getLastD_concat] at hlast
    omega
  have hw : N152CarrySeparation.NeutralRunInverse.aligned A 1 0++[8]=
      Z++[8] := by
    simpa only [hAf,Nat.add_zero] using hh
  exact ⟨hAf,hAr,(List.append_cancel_right hw).symm⟩

/-- The phase53 terminal1/2 is checked before cancellation.
The complete phase54 terminal4 forces it to2, including empty V. -/
theorem phase54_small_terminal
    (V Z : List Nat) (b : Nat) (hV : bounded V) (hb : b=1 ∨ b=2)
    (hmap : phase54Prefix (V++[b])=Z++[4]) :
    b=2 ∧ phase54Prefix V=Z ∧ exitCarry (V++[b]) 1=0 := by
  have hf : exitCarry V 1≤1 := exit_bound V 1 (by decide) hV
  have hbhi : b≤2 := by rcases hb with h|h <;> omega
  have hbq : b/10=0 := by omega
  have hbm : b%10=b := by omega
  have hfq : (b+exitCarry V 1)/10=0 := by omega
  have hfm : (b+exitCarry V 1)%10=b+exitCarry V 1 := by omega
  have hlo : digits (V++[b]) 1=digits V 1++[b+exitCarry V 1] := by
    simp [digits_append,digits,hfm]
  have hhi : (digits (V++[b]).reverse 0).reverse=
      (digits V.reverse 0).reverse++[b] := by
    simp [List.reverse_append,digits,hbq,hbm]
  have hrev : exitCarry (V++[b]).reverse 0=exitCarry V.reverse 0 := by
    simp [List.reverse_append,exitCarry,hbq]
  have hforward : exitCarry (V++[b]) 1=0 := by
    simpa only [exit_append,exitCarry] using hfq
  have hlen : (digits V 1++[b+exitCarry V 1]).length=
      ((8+exitCarry V.reverse 0)::(digits V.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a d : Nat => a+d)
    (l₁' := [2]) (l₂' := [b]) hlen
  have hfactor : phase54Prefix (V++[b])=
      List.zipWith (·+·) (digits V 1++[b+exitCarry V 1])
        ((8+exitCarry V.reverse 0)::(digits V.reverse 0).reverse)++[2+b] := by
    unfold phase54Prefix
    rw [hlo,hhi,hrev,hforward]
    simpa only [List.append_assoc,List.cons_append,List.nil_append,
      List.append_nil,List.zipWith_cons_cons,List.zipWith_nil_left,Nat.add_zero] using hj
  have hb2 : b=2 := by
    have hh := congrArg (fun X : List Nat => X.getLastD 0)
      (hfactor.symm.trans hmap)
    simp only [List.getLastD_concat] at hh
    omega
  have hword : phase54Prefix V++[4]=Z++[4] := by
    simpa only [hb2,phase54Prefix,Nat.reduceAdd] using hfactor.symm.trans hmap
  exact ⟨hb2,List.append_cancel_right hword,hforward⟩

abbrev ActualFiftyFourFiftyFiveEdges (Q : Nat → List Nat) : Prop :=
  Accept (leftFrame (tableFrame 54) 0 2 4)
    (Q 54++[2,2]) (Q 55++[4,4]) ∧
  Accept (leftFrame (tableFrame 55) 0 4 8)
    (Q 55++[4,4]) (Q 56++[8,8])

abbrev FiftyFourFiftyFiveTrace (Q : Nat → List Nat) : Prop :=
  ActualFiftyFourFiftyFiveEdges Q ∧
  bounded (Q 54) ∧ bounded (Q 55) ∧ bounded (Q 56) ∧
  phase54Prefix (Q 54)=Q 55++[4] ∧
  exitCarry (Q 54) 1=0 ∧ exitCarry (Q 55) 1=0 ∧
  exitCarry (Q 55).reverse 0=1 ∧
  Q 56=N152CarrySeparation.NeutralRunInverse.aligned (Q 55) 1 0 ∧
  ∃ T V : List Nat, Q 53=9::T ∧ bounded T ∧ T≠[] ∧
    exitCarry T.reverse 1=0 ∧ exitCarry T 0=1 ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned T 0 1 ∧
    bounded V ∧ V≠[] ∧ V.length=T.length ∧
    Q 54=V++[2] ∧ phase54Prefix V=Q 55

/-- All phase51--53 predicates are retained. The actual phase54 terminal4
resolves the variable terminal without any chosen carry or width premise. -/
theorem returning_phase54_fiftyfive_complete
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧
      FiftyOneFiftyThreeTrace Q ∧ FiftyFourFiftyFiveTrace Q := by
  have hprior := returning_phase51_fiftythree_complete Q h
  have hkeep := hprior
  obtain ⟨hHead,hFifty,hUniform⟩ := hprior
  have hUniformKeep := hUniform
  obtain ⟨hEdges,h51,h52,h53,h51f,h51r,h52word,h52map,h53map,h53r,
    h51rows,T,h53word,hT,hTne,hTr,h54word⟩ := hUniform
  have he54 := h 54 (by decide)
  change Accept (leftFrame (tableFrame 54) 0 2 4)
    (Q 54++[2,2]) (Q 55++[4,4]) at he54
  have he55 := h 55 (by decide)
  change Accept (leftFrame (tableFrame 55) 0 4 8)
    (Q 55++[4,4]) (Q 56++[8,8]) at he55
  have he56 := h 56 (by decide)
  change Accept (leftFrame (tableFrame 56) 0 8 16)
    (Q 56++[8,8]) (Q 57++[16,16]) at he56
  have h54 : bounded (Q 54) := by
    intro x hx
    exact he54.1 x (List.mem_append_left _ hx)
  have h55 : bounded (Q 55) := by
    intro x hx
    exact he55.1 x (List.mem_append_left _ hx)
  have h56 : bounded (Q 56) := by
    intro x hx
    exact he56.1 x (List.mem_append_left _ hx)
  have hmap54 := phase54_two_complete (Q 54) (Q 55) he54
  have hmap55 := phase55_four_complete (Q 55) (Q 56) he55
  let V := N152CarrySeparation.NeutralRunInverse.aligned T 0 1
  let b := 1+exitCarry T 0
  have hV : bounded V := by
    intro x hx
    apply h54 x
    rw [h54word]
    exact List.mem_append_left _ hx
  have hTfbound : exitCarry T 0≤1 := exit_bound T 0 (by decide) hT
  have hb : b=1 ∨ b=2 := by
    dsimp only [b]
    omega
  have hterminal : phase54Prefix (V++[b])=Q 55++[4] := by
    simpa only [h54word,V,b] using hmap54
  have hcollapse := phase54_small_terminal V (Q 55) b hV hb hterminal
  have hTf : exitCarry T 0=1 := by
    have hh : 1+exitCarry T 0=2 := hcollapse.1
    omega
  have hVlen : V.length=T.length := by
    simp [V,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hVne : V≠[] := by
    intro hn
    have hz : T.length=0 := hVlen.symm.trans (by simp only [hn,List.length_nil])
    exact hTne (List.length_eq_zero_iff.mp hz)
  have h54fixed : Q 54=V++[2] := by
    simpa only [V,hTf,Nat.reduceAdd] using h54word
  have h54f : exitCarry (Q 54) 1=0 := by
    simpa only [h54word,V,b] using hcollapse.2.2
  exact ⟨hHead,hFifty,hUniformKeep,
    ⟨he54,he55⟩,h54,h55,h56,hmap54,h54f,hmap55.1,hmap55.2.1,hmap55.2.2,
    T,V,h53word,hT,hTne,hTr,hTf,rfl,hV,hVne,hVlen,h54fixed,hcollapse.2.1⟩

private theorem phase54_high_head_factor
    (a : Nat) (A : List Nat) (ha : 14≤a) (ha' : a≤17) (hA : bounded A) :
    phase54Prefix (a::A)=a::phase54HeadResidual A a := by
  have hr : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hdiv : (a+exitCarry A.reverse 0)/10=1 := by omega
  have hlow : (a+1)/10=1 := by omega
  have hsum : (a+1)%10+(8+1)=a := by omega
  have hrev : exitCarry (a::A).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (a+exitCarry A.reverse 0)/10=1
    exact hdiv
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons a A 0
  unfold phase54Prefix phase54HeadResidual
  rw [hrev,hhi]
  simp only [digits,exitCarry,hlow,List.cons_append,
    List.zipWith_cons_cons,hsum]

/-- Every bit is the exit of the named actual suffix.  The phase54
residual still ends in4, and both K2 words through phase56 are complete. -/
abbrev TwoFiftyFiveWords (Q : Nat → List Nat) : Prop :=
  ∃ (p : Nat) (S V A B : List Nat),
    Q 53=9::(7+p)::S ∧
    p=exitCarry (Q 51).tail.tail.reverse 1 ∧ p≤1 ∧
    bounded S ∧ S≠[] ∧ exitCarry S 0=1 ∧ exitCarry S.reverse 1≤1 ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned S 0 1 ∧
    bounded V ∧ V≠[] ∧ V.length=S.length ∧
    A=V++[2] ∧ bounded A ∧ A≠[] ∧ A.length=S.length+1 ∧
    Q 54=(14+2*p+exitCarry S.reverse 1)::A ∧
    Q 55=(14+2*p+exitCarry S.reverse 1)::B ∧
    bounded B ∧ B≠[] ∧ B.length=A.length ∧
    exitCarry A 1=0 ∧ exitCarry B 1=0 ∧ exitCarry B.reverse 0≤1 ∧
    phase54HeadResidual A (14+2*p+exitCarry S.reverse 1)=B++[4] ∧
    Q 56=(9+4*p+2*exitCarry S.reverse 1+exitCarry B.reverse 0)::
      N152CarrySeparation.NeutralRunInverse.aligned B 1 0

/-- The SAME phase53 suffix fixes phase54/55 heads and the phase56
head/carry expression. No converse realizability of the bit choices is asserted. -/
theorem two_same_j_fiftyfive_sources
    (Q : Nat → List Nat) (hwords : TwoSameJWords Q)
    (hlate : FiftyFourFiftyFiveTrace Q) :
    TwoSameJWords Q ∧ TwoFiftyFiveWords Q := by
  have hkeep := hwords
  obtain ⟨p,R,X,J,Y,S,h49,h50,h51,h52,h53,
    hR,hRne,hX,hXne,hJ,hJne,hY,hYne,hS,hSne,
    hRf,hRr,hJf,hpdef,hp,hSr,hXword,hYword,
    hXlen,hJlen,hYlen,hSlen,hmap50,hdeep50,hmap52,hdeep52,
    hrows50,hrows52⟩ := hwords
  obtain ⟨hEdges,h54,h55,h56,hmap54,h54f,h55f,h55r,h56word,
    T,U,h53T,hT,hTne,hTr,hTf,hUword,hU,hUne,hUlen,h54U,hUmap⟩ := hlate
  have hTmatch : T=(7+p)::S := (List.cons.inj (h53T.symm.trans h53)).2
  have hplow : (7+p)/10=0 := by omega
  have hpmod : (7+p)%10=7+p := by omega
  have hs : exitCarry S.reverse 1≤1 := exit_bound S.reverse 1 (by decide)
    (fun x hx => hS x (List.mem_reverse.mp hx))
  have hhighmod : (7+p+exitCarry S.reverse 1)%10=7+p+exitCarry S.reverse 1 := by
    omega
  have hSf : exitCarry S 0=1 := by
    have hh := hTf
    rw [hTmatch] at hh
    simpa only [exitCarry,Nat.add_zero,hplow] using hh
  let V := N152CarrySeparation.NeutralRunInverse.aligned S 0 1
  let A := V++[2]
  let a := 14+2*p+exitCarry S.reverse 1
  have ha : 14≤a := by dsimp only [a]; omega
  have ha' : a≤17 := by dsimp only [a]; omega
  have hcell : (7+p)+(7+p+exitCarry S.reverse 1)=a := by
    dsimp only [a]
    omega
  have hUshape : U=a::V := by
    have hh : U=N152CarrySeparation.NeutralRunInverse.aligned ((7+p)::S) 0 1 := by
      simpa only [hTmatch] using hUword
    have hcons := hh.trans (aligned_cons (7+p) S 0 1)
    simpa only [V,Nat.add_zero,hpmod,hhighmod,hplow,hcell] using hcons
  have h54shape : Q 54=a::A := by
    simpa only [hUshape,A,List.cons_append] using h54U
  have hA : bounded A := by
    intro x hx
    apply h54 x
    rw [h54shape]
    exact List.mem_cons_of_mem a hx
  have hV : bounded V := by
    intro x hx
    exact hA x (List.mem_append_left [2] hx)
  have hVlen : V.length=S.length := by
    simp [V,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
  have hVne : V≠[] := by
    intro hn
    exact hSne (List.length_eq_zero_iff.mp
      (hVlen.symm.trans (by simp only [hn,List.length_nil])))
  have hAlen : A.length=S.length+1 := by
    simp only [A,List.length_append,List.length_cons,List.length_nil,hVlen]
  have hAne : A≠[] := by
    intro hn
    have hz : A.length=0 := by simp only [hn,List.length_nil]
    omega
  have hfactor := phase54_high_head_factor a A ha ha' hA
  have hmap : (a::phase54HeadResidual A a)=Q 55++[4] := by
    have hh : phase54Prefix (a::A)=Q 55++[4] := by
      simpa only [h54shape] using hmap54
    exact hfactor.symm.trans hh
  obtain ⟨B,h55shape⟩ : ∃ B : List Nat,Q 55=a::B := by
    cases hcase : Q 55 with
    | nil =>
      have hh := congrArg (fun Z : List Nat => Z.headD 0) hmap
      have hbad : a=4 := by
        simpa only [hcase,List.nil_append,List.headD_cons] using hh
      exact False.elim (by omega)
    | cons b B =>
      have hh := congrArg (fun Z : List Nat => Z.headD 0) hmap
      have hab : a=b := by
        simpa only [hcase,List.cons_append,List.headD_cons] using hh
      exact ⟨B,by simpa only [hab]⟩
  have hB : bounded B := by
    intro x hx
    apply h55 x
    rw [h55shape]
    exact List.mem_cons_of_mem a hx
  have hresidual : phase54HeadResidual A a=B++[4] := by
    have hh : a::phase54HeadResidual A a=a::(B++[4]) := by
      simpa only [h55shape,List.cons_append] using hmap
    exact (List.cons.inj hh).2
  have hABlen : A.length=B.length := by
    have hh : A.length+1=B.length+1 := by
      simpa [phase54HeadResidual,digits_length] using congrArg List.length hresidual
    exact Nat.add_right_cancel hh
  have hBne : B≠[] := by
    intro hn
    exact hAne (List.length_eq_zero_iff.mp
      (hABlen.trans (by simp only [hn,List.length_nil])))
  have hlow : (a+1)/10=1 := by omega
  have hAf : exitCarry A 1=0 := by
    simpa only [h54shape,exitCarry,hlow] using h54f
  have hBf : exitCarry B 1=0 := by
    simpa only [h55shape,exitCarry,hlow] using h55f
  have ht : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hnext :
      (a+1)%10+(a+exitCarry B.reverse 0)%10=
        9+4*p+2*exitCarry S.reverse 1+exitCarry B.reverse 0 := by
    dsimp only [a]
    omega
  have h56shape :
      Q 56=(9+4*p+2*exitCarry S.reverse 1+exitCarry B.reverse 0)::
        N152CarrySeparation.NeutralRunInverse.aligned B 1 0 := by
    have hh : Q 56=N152CarrySeparation.NeutralRunInverse.aligned (a::B) 1 0 := by
      simpa only [h55shape] using h56word
    have hcons := hh.trans (aligned_cons a B 1 0)
    simpa only [hlow,hnext] using hcons
  have hpactual : p=exitCarry (Q 51).tail.tail.reverse 1 := by
    simpa only [h51,List.tail_cons] using hpdef
  refine ⟨hkeep,p,S,V,A,B,h53,hpactual,hp,hS,hSne,hSf,hs,rfl,
    hV,hVne,hVlen,rfl,hA,hAne,hAlen,?_,?_,hB,hBne,hABlen.symm,hAf,hBf,
    ht,?_,h56shape⟩
  · simpa only [a] using h54shape
  · simpa only [a] using h55shape
  · simpa only [a] using hresidual

/-- Extend the entire SAME-J and both original trailing predicates.
The new phase54/55 trace uses the original Q at every edge. -/
theorem returning_phase43_two_fiftyfive
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ TwoFiftyFiveWords Q := by
  have hprior := returning_phase43_two_trailing_sources Q h hsix hp hk2
  have hfull := returning_phase54_fiftyfive_complete Q h
  have hnew := two_same_j_fiftyfive_sources Q hprior.1.2 hfull.2.2.2
  exact ⟨hprior.1,hprior.2,hfull.2.2.2,hnew.2⟩

/-- The original terminal2/second9 continuation is retained literally
before the full K2 phase53--56 word and actual-carry consequences. -/
theorem returning_phase12_two_second9_two_fiftyfive
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk2 : (Q 43).tail.headD 0=2) :
    SecondNineContinuationTrace Q ∧ TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ TwoFiftyFiveWords Q := by
  have hprior := returning_phase12_two_second9_two_trailing_sources Q h P hrow12 h9 hk2
  have hfull := returning_phase54_fiftyfive_complete Q h
  have hnew := two_same_j_fiftyfive_sources Q hprior.2.1.2 hfull.2.2.2
  exact ⟨hprior.1,hprior.2.1,hprior.2.2,hfull.2.2.2,hnew.2⟩

#print axioms phase54_two_complete
#print axioms phase55_four_complete
#print axioms phase54_small_terminal
#print axioms returning_phase54_fiftyfive_complete
#print axioms two_same_j_fiftyfive_sources
#print axioms returning_phase43_two_fiftyfive
#print axioms returning_phase12_two_second9_two_fiftyfive
end PhaseFortyThreeTwoFiftyFive
end UniformCapLeftTailDynamics
