import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenTenKFifteenSources

/-! Necessary terminal prefixes on the actual K15 phase40/42 words.
The complete inherited producer and both terminal borders are retained.
No finite-width restriction or independent replacement suffix is used. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourEight
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources
open PhaseFortyThreeSevenEightSixteenTenKFifteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightSixteenTenKFifteenTerminalSources

macro "ffba_kfifteen_terminal_aligned_zero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourThree
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourThree.aligned_one_zero_source))

def twoPadRemainder (I : List Nat) (i p : Nat) : List Nat :=
  List.zipWith (·+·) (digits I i++[2+exitCarry I i])
    (p::(digits I.reverse 0).reverse)

private theorem four_eight_seven_cell (z u e : Nat)
    (hz4 : 4≤z) (hz5 : z≤5) (hu : u≤1) (he : e≤1)
    (hhead : (z%10+(z+u)%10+1)%10+6+
      (z%10+(z+u)%10+e)/10=7) :
    z=4 ∧ u=1 ∧ e=1 := by
  have hzmod : z%10=z := Nat.mod_eq_of_lt (by omega)
  have hzumod : (z+u)%10=z+u := Nat.mod_eq_of_lt (by omega)
  rw [hzmod,hzumod] at hhead
  omega

private theorem four_eight_nine_factor (I : List Nat)
    (hIr : exitCarry I.reverse 0=1) :
    phase42FourEightRemainder (9::I)=7::twoPadRemainder I 1 0 := by
  simp only [phase42FourEightRemainder,twoPadRemainder,digits,exitCarry,
    List.reverse_cons,digits_append,exit_append,List.reverse_append,
    List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,
    List.zipWith_cons_cons,hIr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero,Nat.zero_add]

private theorem eight_seven_zero_factor (I : List Nat) (hI : bounded I) :
    phase42EightTenRemainder (0::I) 7=
      7::twoPadRemainder I 0 (exitCarry I.reverse 0) := by
  have he : exitCarry I.reverse 0≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have hediv : exitCarry I.reverse 0/10=0 := by omega
  have hemod : exitCarry I.reverse 0%10=exitCarry I.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  simp only [phase42EightTenRemainder,twoPadRemainder,digits,exitCarry,
    List.reverse_cons,digits_append,exit_append,List.reverse_append,
    List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,
    List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero,Nat.zero_add,hediv,hemod]

private theorem two_ne_append_four (S : List Nat) : [2]≠S++[4] := by
  intro h
  have hs0 : S.length=0 := by
    have hl := congrArg List.length h
    simp only [List.length_cons,List.length_nil,List.length_append] at hl
    omega
  have hs : S=[] := List.length_eq_zero.mp hs0
  have hh : (2:Nat)=4 := by
    simpa only [hs,List.nil_append,List.headD_cons] using
      congrArg (fun A : List Nat => A.headD 0) h
  exact (by decide : (2:Nat)≠4) hh

/-- The complete FourEight cut fixes the same Z tail and its reflected port.
The residual still ends at the original terminal4. -/
theorem phase42_four_eight_seven_prefix
    (Z H S : List Nat) (hZ : bounded Z) (hH : bounded H)
    (hZlower : 4≤Z.headD 0) (hZupper : Z.headD 0≤5)
    (hHword : H=aligned Z 0 1)
    (hcut : phase42FourEightRemainder H=(7::S)++[4]) :
    ∃ T I, Z=4::T ∧ H=9::I ∧ bounded T ∧ bounded I ∧ T≠[] ∧
      exitCarry T.reverse 1=1 ∧ I=aligned T 0 1 ∧
      exitCarry I.reverse 0=1 ∧ twoPadRemainder I 1 0=S++[4] := by
  have hZne : Z≠[] := by
    intro hn
    have hh : 4≤(0:Nat) := by simpa only [hn,List.headD_nil] using hZlower
    omega
  obtain ⟨z,T,hZshape⟩ := List.exists_cons_of_ne_nil hZne
  have hz4 : 4≤z := by simpa only [hZshape,List.headD_cons] using hZlower
  have hz5 : z≤5 := by simpa only [hZshape,List.headD_cons] using hZupper
  have hT : bounded T := fun x hx =>
    hZ x (by rw [hZshape]; exact List.mem_cons_of_mem z hx)
  have hu : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hz0 : z/10=0 := by omega
  let m := z%10+(z+exitCarry T.reverse 1)%10
  let I := aligned T 0 1
  have hHshape : H=m::I := by
    simpa only [hZshape,aligned_cons,Nat.add_zero,hz0,m,I] using hHword
  have hI : bounded I := fun x hx =>
    hH x (by rw [hHshape]; exact List.mem_cons_of_mem m hx)
  have he : exitCarry I.reverse 0≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have hhead : (m+1)%10+6+(m+exitCarry I.reverse 0)/10=7 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hcut
    simpa only [hHshape,phase42FourEightRemainder,digits,
      List.cons_append,List.zipWith_cons_cons,List.headD_cons,
      List.reverse_cons,exit_append,exitCarry,Nat.add_assoc] using hh
  have hselected := four_eight_seven_cell z (exitCarry T.reverse 1)
    (exitCarry I.reverse 0) hz4 hz5 hu he hhead
  have hm9 : m=9 := by
    simp only [m,hselected.1,hselected.2.1,Nat.reduceAdd,Nat.reduceMod]
  have hZfull : Z=4::T := by simpa only [hselected.1] using hZshape
  have hHfull : H=9::I := by simpa only [hm9] using hHshape
  have hTne : T≠[] := by
    intro hn
    have hInil : I=[] := by
      simp only [I,hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left]
    have hh : (0:Nat)=1 := by
      simpa only [hInil,List.reverse_nil,exitCarry] using hselected.2.2
    exact (by decide : (0:Nat)≠1) hh
  have hres : twoPadRemainder I 1 0=S++[4] := by
    have hh := congrArg (fun A : List Nat => A.tail)
      ((four_eight_nine_factor I hselected.2.2).symm.trans
        (by simpa only [hHfull] using hcut))
    simpa only [List.cons_append,List.tail_cons] using hh
  exact ⟨T,I,hZfull,hHfull,hT,hI,hTne,hselected.2.1,rfl,
    hselected.2.2,hres⟩

/-- For the already selected m7 arm, the same terminal4 rules out the
empty T border after the actual source9. No source-width premise is added. -/
theorem phase42_eight_seven_prefix
    (Z H S : List Nat) (hZ : bounded Z) (hH : bounded H)
    (hHword : H=aligned Z 1 1)
    (hcut : phase42EightTenRemainder H 7=(7::S)++[4]) :
    ∃ T I, Z=9::T ∧ H=0::I ∧ bounded T ∧ bounded I ∧ T≠[] ∧
      exitCarry T.reverse 1=1 ∧ I=aligned T 1 1 ∧
      twoPadRemainder I 0 (exitCarry I.reverse 0)=S++[4] := by
  have hZne : Z≠[] := by
    intro hn
    have hHnil : H=[] := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hHword
    have hh : (9:Nat)=7 := by
      simpa only [hHnil,phase42EightTenRemainder,digits,exitCarry,
        List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
        List.headD_cons,List.cons_append,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using congrArg (fun A : List Nat => A.headD 0) hcut
    exact (by decide : (9:Nat)≠7) hh
  obtain ⟨z,T,hZshape⟩ := List.exists_cons_of_ne_nil hZne
  have hz : z≤18 := hZ z (by rw [hZshape]; exact List.mem_cons_self)
  have hT : bounded T := fun x hx =>
    hZ x (by rw [hZshape]; exact List.mem_cons_of_mem z hx)
  have hu : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  let m := (z+1)%10+(z+exitCarry T.reverse 1)%10
  let I := aligned T ((z+1)/10) 1
  have hHshape : H=m::I := by
    simpa only [hZshape,aligned_cons,m,I] using hHword
  have hI : bounded I := fun x hx =>
    hH x (by rw [hHshape]; exact List.mem_cons_of_mem m hx)
  have he : exitCarry I.reverse 0≤1 := exit_bound I.reverse 0 (by decide)
    (fun x hx => hI x (List.mem_reverse.mp hx))
  have hHr : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hpad : (7+exitCarry H.reverse 0)%10=7+exitCarry H.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hhead0 : m%10+7+exitCarry H.reverse 0=7 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hcut
    simp only [phase42EightTenRemainder,hpad] at hh
    simpa only [hHshape,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,
      Nat.add_assoc] using hh
  have hhead : m%10+7+(m+exitCarry I.reverse 0)/10=7 := by
    simpa only [hHshape,List.reverse_cons,exit_append,exitCarry] using hhead0
  have hm0 : m=0 := by omega
  have hselected := ffba_kfifteen_terminal_aligned_zero z
    (exitCarry T.reverse 1) hz hu hm0
  have hZfull : Z=9::T := by simpa only [hselected.1] using hZshape
  have hHfull : H=0::I := by simpa only [hm0] using hHshape
  have hIword : I=aligned T 1 1 := by
    simp only [I,hselected.1,Nat.reduceAdd,Nat.reduceDiv]
  have hres : twoPadRemainder I 0 (exitCarry I.reverse 0)=S++[4] := by
    have hh := congrArg (fun A : List Nat => A.tail)
      ((eight_seven_zero_factor I hI).symm.trans
        (by simpa only [hHfull] using hcut))
    simpa only [List.cons_append,List.tail_cons] using hh
  have hTne : T≠[] := by
    intro hn
    have hInil : I=[] := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hIword
    have hbad : [2]=S++[4] := by
      simpa only [hInil,twoPadRemainder,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd] using hres
    exact two_ne_append_four S hbad
  exact ⟨T,I,hZfull,hHfull,hT,hI,hTne,hselected.2,hIword,hres⟩

/-- This is the phase40 residual on the very same T selected above. -/
theorem phase40_four_eight_four_prefix
    (F T : List Nat) (hF : bounded F)
    (hcut : phase40FourRemainder F 1 (4+exitCarry F.reverse 1)=
      (4::T)++[10]) :
    ∃ J, F=9::J ∧ bounded J ∧ exitCarry J.reverse 1=0 ∧
      phase40FourRemainder J 1 9=T++[10] := by
  have hFne : F≠[] := by
    intro hn
    have hh : (10:Nat)=4 := by
      simpa only [hn,phase40FourRemainder,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.headD_cons,List.cons_append,
        Nat.reduceAdd] using congrArg (fun A : List Nat => A.headD 0) hcut
    exact (by decide : (10:Nat)≠4) hh
  obtain ⟨f,J,hFshape⟩ := List.exists_cons_of_ne_nil hFne
  have hf : f≤18 := hF f (by rw [hFshape]; exact List.mem_cons_self)
  have hJ : bounded J := fun x hx =>
    hF x (by rw [hFshape]; exact List.mem_cons_of_mem f hx)
  have he : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hhead : (f+1)%10+4+(f+exitCarry J.reverse 1)/10=4 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hcut
    simpa only [hFshape,phase40FourRemainder,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry,Nat.add_assoc] using hh
  have hf9 : f=9 := by omega
  have he0 : exitCarry J.reverse 1=0 := by omega
  have hFfull : F=9::J := by simpa only [hf9] using hFshape
  have hres : phase40FourRemainder J 1 9=T++[10] := by
    have hh := congrArg (fun A : List Nat => A.tail) hcut
    simpa only [hFfull,phase40_four_remainder_cons,List.cons_append,
      List.tail_cons,List.reverse_cons,exit_append,exitCarry,he0,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hh
  exact ⟨J,hFfull,hJ,he0,hres⟩

def FourEightSevenSourceTrace (P D X N R38 R : List Nat) : Prop :=
  ∃ (d : Nat) (U J T I S : List Nat),
    R=7::S ∧ D=d::14::9::J ∧ X=4::8::4::T ∧ N=12::8::16::9::I ∧
    bounded U ∧ bounded J ∧ bounded T ∧ bounded I ∧ U≠[] ∧ T≠[] ∧
    exitCarry U.reverse 1=1 ∧ exitCarry J.reverse 1=0 ∧
    exitCarry T.reverse 1=1 ∧ exitCarry I.reverse 0=1 ∧
    I=aligned T 0 1 ∧
    ((d=3 ∧ P=11::6::U ∧ 9::J=aligned U 0 1) ∨
     (d=12 ∧ P=15::16::U ∧ 9::J=aligned U 1 1)) ∧
    phase40FourRemainder J 1 9=T++[10] ∧
    twoPadRemainder I 1 0=S++[4] ∧
    PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::P

/-- The old complete phase38/40/42 producer is the first conjunct.
All new source cells and both terminal cuts use its literal witnesses. -/
theorem four_eight_seven_complete_sources
    (P D X N R38 R : List Nat)
    (hKeep : FourEightSourceTrace P D X N R38 R) (hR7 : R.headD 0=7) :
    FourEightSourceTrace P D X N R38 R ∧
      FourEightSevenSourceTrace P D X N R38 R := by
  refine ⟨hKeep,?_⟩
  obtain ⟨d,U,F,Z,H,hDword,hXword,hNword,hU,hF,hZ,hH,hUne,hFne,hZne,
    hUr,hZr,hHword,hZlower,hZupper,hRows,h40,h42,h38⟩ := hKeep
  have hRne : R≠[] := by
    intro hn
    have hh : (0:Nat)=7 := by simpa only [hn,List.headD_nil] using hR7
    exact (by decide : (0:Nat)≠7) hh
  obtain ⟨r,S,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hr7 : r=7 := by simpa only [hRshape,List.headD_cons] using hR7
  have hRfull : R=7::S := by simpa only [hr7] using hRshape
  obtain ⟨T,I,hZfull,hHfull,hT,hI,hTne,hTr,hIword,hIr,h42res⟩ :=
    phase42_four_eight_seven_prefix Z H S hZ hH hZlower hZupper hHword
      (by simpa only [hRfull] using h42)
  obtain ⟨J,hFfull,hJ,hJr,h40res⟩ :=
    phase40_four_eight_four_prefix F T hF
      (by simpa only [hZfull] using h40)
  have hNewRows :
      (d=3 ∧ P=11::6::U ∧ 9::J=aligned U 0 1) ∨
      (d=12 ∧ P=15::16::U ∧ 9::J=aligned U 1 1) := by
    simpa only [hFfull] using hRows
  refine ⟨d,U,J,T,I,S,hRfull,?_,?_,?_,hU,hJ,hT,hI,hUne,hTne,
    hUr,hJr,hTr,hIr,hIword,hNewRows,h40res,h42res,h38⟩
  · simpa only [hFfull] using hDword
  · simpa only [hZfull] using hXword
  · simpa only [hHfull] using hNword

#print axioms phase42_four_eight_seven_prefix
#print axioms phase42_eight_seven_prefix
#print axioms phase40_four_eight_four_prefix
#print axioms four_eight_seven_complete_sources

end PhaseFortyThreeSevenEightSixteenTenKFifteenTerminalSources
end UniformCapLeftTailDynamics
