import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeLater

/-! The accepted SAME ThreeLaterTrace cannot have original Q49 prefix7,8,12.
Its complete phase46 residual bounds the source head by15; the complete
phase48 residual would require18. No later C14/C13 supplier is imported.
The original hsix/hp/hk3 guard wrapper is explicit. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting
open PhaseFortyThreeThreeLater
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeThreePhase49TwelveExclusion

private theorem second_eight_rows
    (n v c q : Nat) (hnLower : 14≤n) (hnUpper : n≤18)
    (hc : c≤1) (hq : q≤1) (hv : v=2*n+c-19)
    (hz : 8=(v+1)%10+4+(v+q)/10) :
    n=15 ∧ c=1 ∧ v=12 := by
  have hnCases : n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=18 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hnCases with rfl|rfl|rfl|rfl|rfl <;>
    rcases hcCases with rfl|rfl <;> rcases hqCases with rfl|rfl
  all_goals
    simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub] at hv
    subst v
    refine ⟨?_,?_,?_⟩ <;> first | rfl | omega

private theorem fifteen_padding_head_upper (e q : Nat) (hq : q≤1) :
    (e+1)%10+(15+q)%10≤15 := by
  have hm : (e+1)%10≤9 := by
    have hh := Nat.mod_lt (e+1) (by decide : 0<10)
    omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hqCases with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod] <;> omega

private theorem phase46_fifteen_head_upper
    (E F : List Nat) (hE : bounded E) (hEne : E≠[])
    (hF : F=phase46NineResidual E 15) : F.headD 0≤15 := by
  cases E with
  | nil => exact False.elim (hEne rfl)
  | cons e E =>
    have hq : exitCarry (e::E).reverse 1≤1 :=
      exit_bound (e::E).reverse 1 (by decide)
        (fun x hx => hE x (List.mem_reverse.mp hx))
    have hHead : F.headD 0=(e+1)%10+(15+exitCarry (e::E).reverse 1)%10 := by
      have hh := congrArg (fun A : List Nat => A.headD 0) hF
      simpa only [phase46NineResidual,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons] using hh
    exact hHead.symm ▸ fifteen_padding_head_upper e
      (exitCarry (e::E).reverse 1) hq

private theorem phase48_twelve_scalar_impossible
    (f c q : Nat) (hf : f≤15) (hc : c≤1) (hq : q≤1)
    (hReverse : (f+c)/10=1)
    (hOutput :
      ((f+1)%10+(f+c)%10+1)%10+
        (12+((f+1)%10+(f+c)%10+q)/10)%10=12) : False := by
  have hfLower : 9≤f := by omega
  have hfCases : f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=15 := by omega
  have hcCases : c=0 ∨ c=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  rcases hfCases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hcCases with rfl|rfl <;> rcases hqCases with rfl|rfl <;> omega

private theorem phase48_aligned_fifteen_twelve_impossible
    (F V : List Nat) (hF : bounded F)
    (hFI : bounded (N152CarrySeparation.NeutralRunInverse.aligned F 1 1))
    (hFne : F≠[]) (hHead : F.headD 0≤15)
    (hReverse : exitCarry F.reverse 1=1)
    (hMap : phase48NineResidual
      (N152CarrySeparation.NeutralRunInverse.aligned F 1 1) 12=(12::V)++[4]) :
    False := by
  cases F with
  | nil => exact False.elim (hFne rfl)
  | cons f T =>
    let c := exitCarry T.reverse 1
    let g := (f+1)%10+(f+c)%10
    let J := N152CarrySeparation.NeutralRunInverse.aligned T ((f+1)/10) 1
    have hT : bounded T := by
      intro x hx
      exact hF x (List.mem_cons_of_mem f hx)
    have hc : c≤1 := exit_bound T.reverse 1 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    have hImage : N152CarrySeparation.NeutralRunInverse.aligned (f::T) 1 1=g::J := by
      simpa only [c,g,J] using aligned_cons f T 1 1
    have hJ : bounded J := by
      intro x hx
      apply hFI x
      rw [hImage]
      exact List.mem_cons_of_mem g hx
    let q := exitCarry J.reverse 0
    have hq : q≤1 := exit_bound J.reverse 0 (by decide)
      (fun x hx => hJ x (List.mem_reverse.mp hx))
    have hf : f≤15 := by simpa only [List.headD_cons] using hHead
    have hr : (f+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hReverse
    have hImageReverse : exitCarry (g::J).reverse 0=(g+q)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,q]
    have hMapJ : phase48NineResidual (g::J) 12=(12::V)++[4] := by
      simpa only [hImage] using hMap
    have hOutput : (g+1)%10+(12+(g+q)/10)%10=12 := by
      have hh := congrArg (fun A : List Nat => A.headD 0) hMapJ
      simpa only [phase48NineResidual,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,hImageReverse] using hh
    exact phase48_twelve_scalar_impossible f c q hf hc hq hr hOutput

theorem three_later_phase49_seven_eight_twelve_impossible
    (Q : Nat → List Nat) (V : List Nat)
    (hLater : ThreeLaterTrace Q) (h49 : Q 49=7::8::12::V) : False := by
  obtain ⟨U,W,h45,hU,hThree,hDownstream⟩ := hLater
  obtain ⟨w,n,v,z,s,P,E,F,Y,R,X,J,
    hW,hw,hP,hPne,hPf,hSource,hn,hnLower,hnUpper,
    hEword,hE,hEne,hAligned,h46word,h47word,hFword,hF,hFne,hFlen,hFf,
    hv,hvLower,hvUpper,hYword,hY,h48word,hz,hzLower,hzUpper,
    hzNine,hzLarge,h49word,hR,hRne,hRlen,hMap48,hRest⟩ := hDownstream
  have hTail : z::R=8::12::V := (List.cons.inj (h49word.symm.trans h49)).2
  have hzEight : z=8 := (List.cons.inj hTail).1
  have hRword : R=12::V := (List.cons.inj hTail).2
  let c := exitCarry F.reverse 1
  let q := exitCarry Y.reverse 0
  have hc : c≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  have hq : q≤1 := exit_bound Y.reverse 0 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have hvActual : v=2*n+c-19 := hv
  have hzActual : 8=(v+1)%10+4+(v+q)/10 := hzEight.symm.trans hz
  obtain ⟨hnFifteen,hcOne,hvTwelve⟩ :=
    second_eight_rows n v c q hnLower hnUpper hc hq hvActual hzActual
  have hFword15 : F=phase46NineResidual E 15 := by
    simpa only [hnFifteen] using hFword
  have hFUpper := phase46_fifteen_head_upper E F hE hEne hFword15
  have hFReverse : exitCarry F.reverse 1=1 := hcOne
  have hFI : bounded (N152CarrySeparation.NeutralRunInverse.aligned F 1 1) :=
    Eq.mp (congrArg bounded hYword) hY
  have hActualMap : phase48NineResidual
      (N152CarrySeparation.NeutralRunInverse.aligned F 1 1) 12=(12::V)++[4] := by
    simpa only [hYword,hvTwelve,hRword] using hMap48
  exact phase48_aligned_fifteen_twelve_impossible F V
    hF hFI hFne hFUpper hFReverse hActualMap

theorem returning_original_k3_phase49_twelve_impossible
    (Q : Nat → List Nat) (V : List Nat)
    (hReturn : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk3 : (Q 43).tail.headD 0=3)
    (h49 : Q 49=7::8::12::V) : False := by
  obtain ⟨hHead12,h50,h47,hSix,hThree,hRows,hActual,hLater⟩ :=
    returning_phase43_three_later Q hReturn hsix hp hk3
  exact three_later_phase49_seven_eight_twelve_impossible Q V hLater h49

#print axioms three_later_phase49_seven_eight_twelve_impossible
#print axioms returning_original_k3_phase49_twelve_impossible
end PhaseFortyThreeThreePhase49TwelveExclusion
end UniformCapLeftTailDynamics
