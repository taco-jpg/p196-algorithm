import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenTenKFifteenTerminalSources

/-! The selected EightTen m7 branch retains its actual phase38/40
predecessor when the phase42 terminal prefix has selected Z=9::T.
Both complete source maps remain in the conclusion. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenFourSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenKTenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightSixteenTenKFifteenEightSources

private theorem thirteen_following_cell (u q b e : Nat)
    (hu : u≤18) (hq : q≤1) (hb : b≤18) (he : e≤1) (hlo : 5≤u)
    (hquot : (u+q)/10=0)
    (hbword : b=(u+1)%10+(u+q)%10)
    (hhead : b%10+(7+(b+e)/10)%10=13) :
    u=7 ∧ q=0 ∧ b=15 := by
  have hu9 : u≤9 := by omega
  have hpad : (7+(b+e)/10)%10=7+(b+e)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hpad] at hhead
  by_cases hn : u=9
  · have hq0 : q=0 := by omega
    have hb9 : b=9 := by
      simpa only [hn,hq0,Nat.reduceAdd,Nat.reduceMod] using hbword
    omega
  · have hu8 : u≤8 := by omega
    have hmod1 : (u+1)%10=u+1 := Nat.mod_eq_of_lt (by omega)
    have hmodq : (u+q)%10=u+q := Nat.mod_eq_of_lt (by omega)
    rw [hmod1,hmodq] at hbword
    omega

private theorem nine_following_cell (v q f e : Nat)
    (hv : v≤18) (hq : q≤1) (hf : f≤18) (he : e≤1)
    (hquot : (v+q)/10=0)
    (hfword : f=v%10+(v+q)%10)
    (hhead : (f+1)%10+5+(f+e)/10=9) :
    (v=1 ∧ q=1 ∧ f=3) ∨ (v=6 ∧ q=0 ∧ f=12) := by
  have hv9 : v≤9 := by omega
  have hmodv : v%10=v := Nat.mod_eq_of_lt (by omega)
  have hmodq : (v+q)%10=v+q := Nat.mod_eq_of_lt (by omega)
  rw [hmodv,hmodq] at hfword
  have hset : f=3 ∨ f=12 := by omega
  rcases hset with h3 | h12
  · exact Or.inl ⟨by omega,by omega,h3⟩
  · exact Or.inr ⟨by omega,by omega,h12⟩

/-- The same Z=9::T selected by phase42 is used in the complete phase40
map. The actual phase38 lower bound fixes U.head7 before its next cell is
selected. No bound on the length of T or its predecessor is assumed. -/
theorem phase38_phase40_eight_thirteen_nine_sources
    (R38 U B T : List Nat) (hR38 : bounded R38)
    (hU : bounded U) (hB : bounded B)
    (hUr : exitCarry U.reverse 1=0) (hBword : B=aligned U 1 1)
    (h38 : PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::13::U)
    (h40 : phase40FourRemainder B 0 ((7+exitCarry B.reverse 1)%10)=
      (13::9::T)++[10]) :
    (PhaseEightSixteenPrefix.phase8Prefix R38 8=11::6::10::13::U) ∧
    (phase40FourRemainder B 0 ((7+exitCarry B.reverse 1)%10)=
      (13::9::T)++[10]) ∧
    ∃ W J, bounded W ∧ bounded J ∧ J=aligned W 0 1 ∧
      ((U=7::1::W ∧ B=15::3::J ∧ exitCarry W.reverse 1=1 ∧
        phase40FourRemainder J 0 (3+exitCarry J.reverse 1)=T++[10]) ∨
       (U=7::6::W ∧ B=15::12::J ∧ exitCarry W.reverse 1=0 ∧
        phase40FourRemainder J 1 (2+exitCarry J.reverse 1)=T++[10])) := by
  refine ⟨h38,h40,?_⟩
  have hUne : U≠[] := by
    intro hn
    have hBnil : B=[] := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hBword
    have hh : (12:Nat)=13 := by
      simpa only [hBnil,phase40FourRemainder,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.headD_cons,List.cons_append,
        Nat.reduceAdd,Nat.reduceMod] using
          congrArg (fun A : List Nat => A.headD 0) h40
    exact (by decide : (12:Nat)≠13) hh
  have hUlower : 5≤U.headD 0 :=
    phase38_ten_thirteen_following_lower R38 U hR38 hUne h38
  obtain ⟨u,V,hUshape⟩ := List.exists_cons_of_ne_nil hUne
  have hu : u≤18 := hU u (by rw [hUshape]; exact List.mem_cons_self)
  have hlo : 5≤u := by simpa only [hUshape,List.headD_cons] using hUlower
  have hV : bounded V := fun x hx =>
    hU x (by rw [hUshape]; exact List.mem_cons_of_mem u hx)
  have hq : exitCarry V.reverse 1≤1 := exit_bound V.reverse 1 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hquot : (u+exitCarry V.reverse 1)/10=0 := by
    simpa only [hUshape,List.reverse_cons,exit_append,exitCarry] using hUr
  let b := (u+1)%10+(u+exitCarry V.reverse 1)%10
  let F := aligned V ((u+1)/10) 1
  have hBshape : B=b::F := by
    simpa only [hUshape,aligned_cons,b,F] using hBword
  have hb : b≤18 := hB b (by rw [hBshape]; exact List.mem_cons_self)
  have hF : bounded F := fun x hx =>
    hB x (by rw [hBshape]; exact List.mem_cons_of_mem b hx)
  have he : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hhead : b%10+(7+(b+exitCarry F.reverse 1)/10)%10=13 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) h40
    simpa only [hBshape,phase40FourRemainder,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,Nat.add_zero] using hh
  have hSeven := thirteen_following_cell u (exitCarry V.reverse 1) b
    (exitCarry F.reverse 1) hu hq hb he hlo hquot rfl hhead
  have hUfull : U=7::V := by simpa only [hSeven.1] using hUshape
  have hBfull : B=15::F := by simpa only [hSeven.2.2] using hBshape
  have hVr : exitCarry V.reverse 1=0 := hSeven.2.1
  have hFword : F=aligned V 0 1 := by
    simp only [F,hSeven.1,Nat.reduceAdd,Nat.reduceDiv]
  have hpad : (15+exitCarry F.reverse 1)%10=5+exitCarry F.reverse 1 := by omega
  have hcut : phase40FourRemainder F 1 (5+exitCarry F.reverse 1)=
      (9::T)++[10] := by
    have hh := congrArg (fun A : List Nat => A.tail) h40
    simpa only [hBfull,phase40_four_remainder_cons,List.cons_append,
      List.tail_cons,Nat.add_zero,Nat.reduceDiv,hpad] using hh
  have hFne : F≠[] := by
    intro hn
    have hh : (11:Nat)=9 := by
      simpa only [hn,phase40FourRemainder,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.headD_cons,List.cons_append,
        Nat.reduceAdd] using congrArg (fun A : List Nat => A.headD 0) hcut
    exact (by decide : (11:Nat)≠9) hh
  have hVne : V≠[] := by
    intro hn
    have hFnil : F=[] := by
      simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hFword
    exact hFne hFnil
  obtain ⟨v,W,hVshape⟩ := List.exists_cons_of_ne_nil hVne
  have hv : v≤18 := hV v (by rw [hVshape]; exact List.mem_cons_self)
  have hW : bounded W := fun x hx =>
    hV x (by rw [hVshape]; exact List.mem_cons_of_mem v hx)
  have hw : exitCarry W.reverse 1≤1 := exit_bound W.reverse 1 (by decide)
    (fun x hx => hW x (List.mem_reverse.mp hx))
  have hvquot : (v+exitCarry W.reverse 1)/10=0 := by
    simpa only [hVshape,List.reverse_cons,exit_append,exitCarry] using hVr
  have hv0 : v/10=0 := by omega
  let f := v%10+(v+exitCarry W.reverse 1)%10
  let J := aligned W 0 1
  have hFshape : F=f::J := by
    simpa only [hVshape,aligned_cons,Nat.add_zero,hv0,f,J] using hFword
  have hf : f≤18 := hF f (by rw [hFshape]; exact List.mem_cons_self)
  have hJ : bounded J := fun x hx =>
    hF x (by rw [hFshape]; exact List.mem_cons_of_mem f hx)
  have hj : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have hNine : (f+1)%10+5+(f+exitCarry J.reverse 1)/10=9 := by
    have hh := congrArg (fun A : List Nat => A.headD 0) hcut
    simpa only [hFshape,phase40FourRemainder,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry,Nat.add_assoc] using hh
  have hRows := nine_following_cell v (exitCarry W.reverse 1) f
    (exitCarry J.reverse 1) hv hw hf hj hvquot rfl hNine
  have hRemaining :
      phase40FourRemainder J ((f+1)/10) ((f+exitCarry J.reverse 1)%10)=
        T++[10] := by
    have hh := congrArg (fun A : List Nat => A.tail) hcut
    simpa only [hFshape,phase40_four_remainder_cons,List.cons_append,
      List.tail_cons] using hh
  refine ⟨W,J,hW,hJ,rfl,?_⟩
  rcases hRows with hOne | hSix
  · have hp : (3+exitCarry J.reverse 1)%10=3+exitCarry J.reverse 1 :=
      Nat.mod_eq_of_lt (by omega)
    refine Or.inl ⟨?_,?_,hOne.2.1,?_⟩
    · simpa only [hVshape,hOne.1] using hUfull
    · simpa only [hFshape,hOne.2.2] using hBfull
    · simpa only [hOne.2.2,Nat.reduceAdd,Nat.reduceDiv,hp] using hRemaining
  · have hp : (12+exitCarry J.reverse 1)%10=2+exitCarry J.reverse 1 := by omega
    refine Or.inr ⟨?_,?_,hSix.2.1,?_⟩
    · simpa only [hVshape,hSix.1] using hUfull
    · simpa only [hFshape,hSix.2.2] using hBfull
    · simpa only [hSix.2.2,Nat.reduceAdd,Nat.reduceDiv,hp] using hRemaining

#print axioms phase38_phase40_eight_thirteen_nine_sources

end PhaseFortyThreeSevenEightSixteenTenKFifteenEightSources
end UniformCapLeftTailDynamics
