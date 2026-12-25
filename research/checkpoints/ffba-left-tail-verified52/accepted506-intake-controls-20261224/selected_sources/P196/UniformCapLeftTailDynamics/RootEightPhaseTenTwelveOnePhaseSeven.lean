import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenTwelveOneEdges
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenEightComplete

/-! The original B12 trace acquires its complete same-word phase7
predecessor. Both the phase8 neutral9 wrap and every terminal are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseEightSixteenPrefix PhaseTenNineElevenSource PhaseNineTwoCellSource
open PhaseSevenTwelveOneSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseSevenTwelveOneSource

private theorem aligned_terminal_length
    (D A : List Nat) (z l : Nat)
    (hK : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D l 1) :
    2≤D.length := by
  have he : A.length+2=D.length := by
    simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits_length] using
      congrArg List.length hK
  omega

private theorem residual_tail_nonempty
    (F E D : List Nat) (l k x : Nat)
    (hD : 2≤D.length)
    (hE : E=N152CarrySeparation.NeutralRunInverse.aligned F l 0++[8])
    (hmap : phase8Residual E k x=D++[16]) : F≠[] := by
  intro hnil
  have hE8 : E=[8] := by
    simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,digits,
      List.reverse_nil,List.zipWith_nil_left,List.nil_append] using hE
  have hlen := congrArg List.length hmap
  rw [hE8] at hlen
  simp only [phase8Residual,digits,exitCarry,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,List.cons_append,
    List.zipWith_cons_cons,List.zipWith_nil_left,List.length_cons,
    List.length_nil,List.length_append,Nat.zero_add] at hlen
  omega

end PhaseSevenTwelveOneSource

/-- Every witness is tied to the original Q,R,z,V,B.
The same final F is nonempty because the phase9 image retains A++[z,14]. -/
theorem returning_phase10_twelve_one_phase7_source
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B) :
    PhaseTenTwelveOneTwoFourTrace Q V B ∧
      bounded (Q 8) ∧ bounded (Q 9) ∧
      phase8Prefix (Q 8) 8=Q 9++[16] ∧
      Q 10=N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1 ∧
      exitCarry (Q 9) 1=1 ∧ exitCarry (Q 9).reverse 1=1 ∧
      ∃ r s A T D, bounded A ∧ A≠[] ∧ R=r::s::A ∧
        bounded T ∧ T≠[] ∧ exitCarry T 1=1 ∧
        exitCarry T.reverse 1=1 ∧ T=residualImage A s z ∧
        Q 11=(9::11::T)++[10] ∧
        Q 12=(0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2] ∧
        HeadTwoFourThirdState ((Q 13).tail.tail.headD 0)
          (exitCarry (Q 13).tail.tail.tail.reverse 0)
          ((Q 14).tail.tail.headD 0)
          (exitCarry (Q 14).tail.tail.reverse 0) (B.tail.headD 0) ∧
        bounded D ∧ D≠[] ∧ D=(Q 9).tail.tail ∧
        PhaseNineThreeSourceFronts (Q 9) (A++[z,14]) D r s ∧
        ∃ p b a x E k U u v F l,
          Q 9=p::b::D ∧ bounded E ∧ E≠[] ∧ Q 8=a::x::E ∧
          k=(x+(a+1)/10)/10 ∧
          PhaseEightTwelveOneFront p b a x k (exitCarry (x::E).reverse 0) ∧
          phase8Residual E k x=D++[16] ∧
          (x=9 → exitCarry E.reverse 0=1) ∧
          bounded U ∧ U≠[] ∧ Q 7=8::U ∧
          exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
          Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
          exitCarry (Q 8) 1=0 ∧
          bounded F ∧ F≠[] ∧ U=u::v::F ∧ l=(v+1)/10 ∧
          FirstAlignedCell a u (exitCarry (v::F).reverse 0) ∧
          SecondAlignedCell x (exitCarry (v::F).reverse 0) v
            (exitCarry F.reverse 0) l ∧
          exitCarry F l=0 ∧
          E=N152CarrySeparation.NeutralRunInverse.aligned F l 0++[8] := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
      hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9⟩ :=
    returning_phase10_twelve_one_phase9_source Q h R z hz hrow10 V B htrace
  have hword : ∃ p b, ((p=11 ∧ b=3) ∨ (p=11 ∧ b=8) ∨ (p=15 ∧ b=13)) ∧
      Q 9=p::b::D := by
    rcases hfront9 with hc|hc|hc
    · exact ⟨11,3,Or.inl ⟨rfl,rfl⟩,hc.2.2.1⟩
    · exact ⟨11,8,Or.inr (Or.inl ⟨rfl,rfl⟩),hc.2.2.1⟩
    · exact ⟨15,13,Or.inr (Or.inr ⟨rfl,rfl⟩),hc.2.2.1⟩
  obtain ⟨p,b,hpb,h9word⟩ := hword
  have hmap8' : phase8Prefix (Q 8) 8=(p::b::D)++[16] := by
    simpa only [h9word] using hmap8
  obtain ⟨a,x,E,k,hE,hEne,h8word,hk,hfront8,hfull,hneutral⟩ :=
    phase8_three_fronts_complete_source (Q 8) D p b h8 hDne hpb hmap8'

  have ha : a=3 ∨ a=12 ∨ a=7 ∨ a=16 := by
    rcases hfront8 with hc|hc|hc
    · rcases hc.2.2 with hh|hh|hh
      · exact Or.inl hh.1
      · exact Or.inr (Or.inl hh.1)
      · exact Or.inr (Or.inl hh.1)
    · rcases hc.2.2.1 with hh|hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
    · rcases hc.2.2.1 with hh|hh
      · exact Or.inr (Or.inr (Or.inl hh))
      · exact Or.inr (Or.inr (Or.inr hh))
  have hx : x=0 ∨ x=9 ∨ x=5 ∨ x=14 ∨ x=6 ∨ x=15 := by
    rcases hfront8 with hc|hc|hc
    · rcases hc.2.2 with hh|hh|hh
      · exact Or.inl hh.2.1
      · exact Or.inl hh.2.1
      · exact Or.inr (Or.inl hh.2.1)
    · rcases hc.2.2.2 with hh|hh
      · exact Or.inr (Or.inr (Or.inl hh.1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hh.1)))
    · rcases hc.2.2.2 with hh|hh
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh.1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hh.1))))
  obtain ⟨U,h7word,hU,hUne,hUr,hUf,h8fromU,h8f⟩ :=
    returning_phase7_eight_complete_cut Q h
  have himage :
      N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8]=a::x::E :=
    h8fromU.symm.trans h8word
  obtain ⟨u,v,F,l,hF,hUword,hl,hfirst,hsecond,hFf,hEfull⟩ :=
    aligned_phase7_two_fronts U E a x hU hUr hUf hEne ha hx himage
  have hDtwo : 2≤D.length := by
    rcases hfront9 with hc|hc|hc
    · exact PhaseSevenTwelveOneSource.aligned_terminal_length D A z 0 hc.2.2.2.2.2
    · exact PhaseSevenTwelveOneSource.aligned_terminal_length D A z 0 hc.2.2.2.2.2
    · exact PhaseSevenTwelveOneSource.aligned_terminal_length D A z 1 hc.2.2.2.2.2
  have hFne : F≠[] :=
    PhaseSevenTwelveOneSource.residual_tail_nonempty F E D l k x hDtwo hEfull hfull
  refine ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,?_⟩
  exact ⟨p,b,a,x,E,k,U,u,v,F,l,
    h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull⟩

#print axioms returning_phase10_twelve_one_phase7_source
end UniformCapLeftTailDynamics
