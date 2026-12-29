import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSeventeenEighteenSourceRefinement
import Lean.PrivateName

/-! The SAME17,18 residual is coupled to the exact late15,7 head cover.
All original phase20/22/24 states and maps are returned. The surviving
source rows retain their true reflected bits and the complete tail scans.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwoSeventeenEighteenLateHeadSources

macro "seventeen_eighteen_late_neutral_source" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoSeventeenEighteenSourceRefinement
    `UniformCapLeftTailDynamics.PhaseTwentyTwoSeventeenEighteenSourceRefinement.aligned_nine_reverse_one_low_sources))

abbrev SeventeenEighteenLateFirstRows (s f t a w c d : Nat) : Prop :=
  (s=17 ∧ f=14 ∧ t=4 ∧ a=9 ∧ w=9 ∧ c=0 ∧ d=0) ∨
  (s=9 ∧ f=9 ∧ t=9 ∧ a=9 ∧ w=9 ∧ c=1 ∧ d=0) ∨
  (s=14 ∧ f=9 ∧ t=9 ∧ a=9 ∧ w=9 ∧ c=1 ∧ d=0) ∨
  (s=15 ∧ f=10 ∧ t=0 ∧ a=1 ∧ w=11 ∧ c=0 ∧ d=0) ∨
  (s=15 ∧ f=11 ∧ t=1 ∧ a=4 ∧ w=14 ∧ c=1 ∧ d=1) ∨
  (s=16 ∧ f=12 ∧ t=2 ∧ a=5 ∧ w=15 ∧ c=0 ∧ d=0)

private theorem seventeen_eighteen_late_head_scalar
    (t d a w : Nat) (ht : t≤9) (hd : d≤1)
    (hquot : (t+d)/10=0)
    (hcoeff : a=(t+1)%10+(t+d)%10)
    (ha : a≤9)
    (hhead : w=(a+1)%10+9)
    (hw : w=9 ∨ w=10 ∨ w=11 ∨ w=14 ∨ w=15) :
    (w=9 ∧ t=4 ∧ d=0 ∧ a=9) ∨
    (w=9 ∧ t=9 ∧ d=0 ∧ a=9) ∨
    (w=11 ∧ t=0 ∧ d=0 ∧ a=1) ∨
    (w=14 ∧ t=1 ∧ d=1 ∧ a=4) ∨
    (w=15 ∧ t=2 ∧ d=0 ∧ a=5) := by
  by_cases ht9 : t=9
  · have hd0 : d=0 := by omega
    have ha9 : a=9 := by
      simpa only [ht9,hd0,Nat.reduceAdd,Nat.reduceMod] using hcoeff
    have hw9 : w=9 := by
      simpa only [ha9,Nat.reduceAdd,Nat.reduceMod] using hhead
    exact Or.inr (Or.inl ⟨hw9,ht9,hd0,ha9⟩)
  · have ht8 : t≤8 := by omega
    have hm0 : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
    have hm1 : (t+d)%10=t+d := Nat.mod_eq_of_lt (by omega)
    have halin : a=2*t+1+d := by
      rw [hm0,hm1] at hcoeff
      omega
    rcases hw with hw9|hw10|hw11|hw14|hw15
    · exact Or.inl ⟨hw9,by omega,by omega,by omega⟩
    · omega
    · exact Or.inr (Or.inr (Or.inl ⟨hw11,by omega,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw14,by omega,by omega,by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hw15,by omega,by omega,by omega⟩)))

theorem phase20_phase22_phase24_seventeen_eighteen_late_sources
    (S F T A W : List Nat)
    (hS : bounded S) (hF : bounded F) (hT : bounded T)
    (hA : bounded A) (hW : bounded W)
    (hSr : exitCarry S.reverse 1=1) (hStateS : Terminal16State S 8)
    (hFword : F=aligned S 0 1) (hFr : exitCarry F.reverse 1=1)
    (hTmap : T=paddedScan F 0 1 0 4) (hTr : exitCarry T.reverse 1=0)
    (hAword : A=aligned T 1 1) (hAr : exitCarry A.reverse 0=0)
    (hFinal : W++[4]=paddedScan A 1 0 9 2)
    (hWh : W.headD 0=9 ∨ W.headD 0=10 ∨ W.headD 0=11 ∨
      W.headD 0=14 ∨ W.headD 0=15) :
    exitCarry S.reverse 1=1 ∧ Terminal16State S 8 ∧
    F=aligned S 0 1 ∧ exitCarry F.reverse 1=1 ∧
    T=paddedScan F 0 1 0 4 ∧ exitCarry T.reverse 1=0 ∧
    A=aligned T 1 1 ∧ exitCarry A.reverse 0=0 ∧
    W++[4]=paddedScan A 1 0 9 2 ∧
    ∃ f J t D a G w Z, bounded J ∧ bounded D ∧ bounded G ∧ bounded Z ∧
      F=f::J ∧ T=t::D ∧ A=a::G ∧ W=w::Z ∧
      D=paddedScan J (f/10) 1 ((f+exitCarry J.reverse 1)%10) 4 ∧
      G=aligned D ((t+1)/10) 1 ∧
      (a=9 → exitCarry G.reverse 0=0) ∧
      Z++[4]=paddedScan G ((a+1)/10) 0 ((a+exitCarry G.reverse 0)%10) 2 ∧
      ∃ s C, bounded C ∧ S=s::C ∧
        J=aligned C (s/10) 1 ∧ Terminal16State C (s-8) ∧
        SeventeenEighteenLateFirstRows s f t a w
          (exitCarry C.reverse 1) (exitCarry D.reverse 1) := by
  refine ⟨hSr,hStateS,hFword,hFr,hTmap,hTr,hAword,hAr,hFinal,?_⟩
  cases F with
  | nil =>
    have hT4 : T=[4] := by
      simpa only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,Nat.reduceAdd] using hTmap
    have hA10 : A=[10] := by
      simpa only [hT4,aligned_cons,List.reverse_nil,exitCarry,
        N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.zipWith_nil_left,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hAword
    have hbad : (1:Nat)=0 := by
      simpa only [hA10,List.reverse_cons,List.reverse_nil,List.nil_append,
        exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hAr
    exact False.elim ((by decide : (1:Nat)≠0) hbad)
  | cons f J =>
    have hf : f≤18 := hF f List.mem_cons_self
    have hJ : bounded J := fun x hx => hF x (List.mem_cons_of_mem f hx)
    have hj : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
      (fun x hx => hJ x (List.mem_reverse.mp hx))
    have hfq : (f+exitCarry J.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hFr
    let t := f%10
    let D := paddedScan J (f/10) 1 ((f+exitCarry J.reverse 1)%10) 4
    have hTshape : T=t::D := by
      simpa only [padded_scan_cons,Nat.add_zero,t,D] using hTmap
    have hD : bounded D := by
      intro x hx
      apply hT x
      rw [hTshape]
      exact List.mem_cons_of_mem t hx
    let d := exitCarry D.reverse 1
    have hd : d≤1 := exit_bound D.reverse 1 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
    have ht : t≤9 := by
      have hm := Nat.mod_lt f (by decide : (0:Nat)<10)
      change f%10≤9
      omega
    have htq : (t+d)/10=0 := by
      simpa only [hTshape,List.reverse_cons,exit_append,exitCarry,d] using hTr
    let a := (t+1)%10+(t+d)%10
    let G := aligned D ((t+1)/10) 1
    have hAshape : A=a::G := by
      simpa only [hTshape,aligned_cons,a,d,G] using hAword
    have hG : bounded G := by
      intro x hx
      apply hA x
      rw [hAshape]
      exact List.mem_cons_of_mem a hx
    have haq : (a+exitCarry G.reverse 0)/10=0 := by
      simpa only [hAshape,List.reverse_cons,exit_append,exitCarry] using hAr
    have ha : a≤9 := by omega
    have hA9r : a=9 → exitCarry G.reverse 0=0 := by
      intro ha9
      omega
    have hCells : W++[4]=((a+1)%10+9)::
        paddedScan G ((a+1)/10) 0 ((a+exitCarry G.reverse 0)%10) 2 := by
      simpa only [hAshape,padded_scan_cons] using hFinal
    cases W with
    | nil =>
      have hh : (4:Nat)=(a+1)%10+9 := by
        simpa only [List.nil_append,List.headD_cons] using
          congrArg (fun X : List Nat => X.headD 0) hCells
      omega
    | cons w Z =>
      have hZ : bounded Z := fun x hx => hW x (List.mem_cons_of_mem w hx)
      have hw : w=9 ∨ w=10 ∨ w=11 ∨ w=14 ∨ w=15 := by
        simpa only [List.headD_cons] using hWh
      have hParts : w=(a+1)%10+9 ∧
          Z++[4]=paddedScan G ((a+1)/10) 0
            ((a+exitCarry G.reverse 0)%10) 2 :=
        List.cons.inj (by simpa only [List.cons_append] using hCells)
      have hRows := seventeen_eighteen_late_head_scalar t d a w ht hd htq
        rfl ha hParts.1 hw
      have hNextState (s : Nat) (C : List Nat) (hSshape : S=s::C)
          (hlo : 8≤s) (hhi : s≤17) : Terminal16State C (s-8) := by
        have hh : Terminal16State (s::C) 8 := by simpa only [hSshape] using hStateS
        exact terminal16_normal_step C 8 s hh hlo
          (by simpa only [Nat.reduceAdd] using hhi)
      have htmod : t=f%10 := rfl
      refine ⟨f,J,t,D,a,G,w,Z,hJ,hD,hG,hZ,rfl,hTshape,hAshape,rfl,
        rfl,rfl,hA9r,hParts.2,?_⟩
      rcases hRows with h94|h99|h110|h141|h152
      · have hf14 : f=14 := by omega
        have hF14 : f::J=14::J := by simp only [hf14]
        obtain ⟨C,hC,hS17,hCr,hJword⟩ :=
          seventeen_eighteen_aligned_source S (f::J) J 17 0 hS
            (by decide) (by decide)
            (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hSr)
            hFword (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hF14) (by decide)
        refine ⟨17,C,hC,hS17,hJword,hNextState 17 C hS17 (by decide) (by decide),?_⟩
        exact Or.inl ⟨rfl,hf14,h94.2.1,h94.2.2.2,h94.1,hCr,h94.2.2.1⟩
      · have hf9 : f=9 := by omega
        have hF9 : f::J=9::J := by simp only [hf9]
        obtain ⟨s,C,hSshape,hC,hs,hCr,hJword⟩ :=
          seventeen_eighteen_late_neutral_source S (f::J) J hS hSr hFword hF9
        have hslo : 8≤s := by rcases hs with h9|h14 <;> omega
        have hshi : s≤17 := by rcases hs with h9|h14 <;> omega
        refine ⟨s,C,hC,hSshape,hJword,hNextState s C hSshape hslo hshi,?_⟩
        rcases hs with hs9|hs14
        · exact Or.inr (Or.inl
            ⟨hs9,hf9,h99.2.1,h99.2.2.2,h99.1,hCr,h99.2.2.1⟩)
        · exact Or.inr (Or.inr (Or.inl
            ⟨hs14,hf9,h99.2.1,h99.2.2.2,h99.1,hCr,h99.2.2.1⟩))
      · have hf10 : f=10 := by omega
        have hF10 : f::J=10::J := by simp only [hf10]
        obtain ⟨C,hC,hS15,hCr,hJword⟩ :=
          seventeen_eighteen_aligned_source S (f::J) J 15 0 hS
            (by decide) (by decide)
            (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hSr)
            hFword (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hF10) (by decide)
        refine ⟨15,C,hC,hS15,hJword,hNextState 15 C hS15 (by decide) (by decide),?_⟩
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl,hf10,h110.2.1,h110.2.2.2,h110.1,hCr,h110.2.2.1⟩)))
      · have hf11 : f=11 := by omega
        have hF11 : f::J=11::J := by simp only [hf11]
        obtain ⟨C,hC,hS15,hCr,hJword⟩ :=
          seventeen_eighteen_aligned_source S (f::J) J 15 1 hS
            (by decide) (by decide)
            (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hSr)
            hFword (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hF11) (by decide)
        refine ⟨15,C,hC,hS15,hJword,hNextState 15 C hS15 (by decide) (by decide),?_⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl,hf11,h141.2.1,h141.2.2.2,h141.1,hCr,h141.2.2.1⟩))))
      · have hf12 : f=12 := by omega
        have hF12 : f::J=12::J := by simp only [hf12]
        obtain ⟨C,hC,hS16,hCr,hJword⟩ :=
          seventeen_eighteen_aligned_source S (f::J) J 16 0 hS
            (by decide) (by decide)
            (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hSr)
            hFword (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hF12) (by decide)
        refine ⟨16,C,hC,hS16,hJword,hNextState 16 C hS16 (by decide) (by decide),?_⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨rfl,hf12,h152.2.1,h152.2.2.2,h152.1,hCr,h152.2.2.1⟩))))

#print axioms seventeen_eighteen_late_head_scalar
#print axioms phase20_phase22_phase24_seventeen_eighteen_late_sources
end PhaseTwentyTwoSeventeenEighteenLateHeadSources
end UniformCapLeftTailDynamics
