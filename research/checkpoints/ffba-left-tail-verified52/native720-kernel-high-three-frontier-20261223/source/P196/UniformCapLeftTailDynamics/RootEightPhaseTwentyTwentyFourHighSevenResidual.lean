import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourHighSevenActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenFiveDeficit

/-! Symbolic same-word residual cuts in the actual head7 lane.
All terminal words and reflected carry inlets remain explicit.
No finite-prefix evaluator or accepted proof is rerun here.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentyPrefix PhaseTwentyFourPrefix
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySevenTenResidual PhaseTwentySevenTenTwoCellBounds
open PhaseTwentySevenTenFiveDeficit
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseTwentyTwentyFourHighSevenActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwentyFourHighSevenResidual

theorem phase22_seven_ten_ten_three_complete_cut
    (T R : List Nat) (hT : bounded T)
    (hG : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (7::10::10::T) 0 1))
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (7::10::10::T) 0 1) 0 1
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (7::10::10::T) 0 1).reverse 1) 4=
      10::7::3::R) :
    exitCarry T.reverse 1=1 ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=R := by
  let r := exitCarry T.reverse 1
  have hr : r≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  let H := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hTen : exitCarry (10::T).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (10+r)/10=1
    omega
  have hTenTen : exitCarry (10::10::T).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (10+exitCarry (10::T).reverse 1)/10=1
    rw [hTen]
  have hTenMod : (10+r)%10=r := by omega
  have hImage :
      N152CarrySeparation.NeutralRunInverse.aligned (7::10::10::T) 0 1=
        15::1::(1+r)::H := by
    simp only [aligned_cons,hTenTen,hTen,hTenMod,H,r,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
  have hH : bounded H := by
    intro x hx
    apply hG x
    rw [hImage]
    exact List.mem_cons_of_mem 15
      (List.mem_cons_of_mem 1 (List.mem_cons_of_mem (1+r) hx))
  let u := exitCarry H.reverse 1
  have hu : u≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hSmall : exitCarry ((1+r)::H).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (1+r+u)/10=0
    omega
  have hOne : exitCarry (1::(1+r)::H).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (1+exitCarry ((1+r)::H).reverse 1)/10=0
    rw [hSmall]
  have hWhole : exitCarry (15::1::(1+r)::H).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (15+exitCarry (1::(1+r)::H).reverse 1)/10=1
    rw [hOne]
  have hMod : (1+r)%10=1+r := by omega
  have hDiv : (1+r)/10=0 := by omega
  have hPad : (1+r+u)%10=1+r+u := by omega
  have hScan :
      paddedScan (15::1::(1+r)::H) 0 1
        (4+exitCarry (15::1::(1+r)::H).reverse 1) 4=
        10::7::((1+r)+1)::paddedScan H 0 1 (1+r+u) 4 := by
    simp only [padded_scan_cons,hWhole,hOne,hSmall,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,hMod,hDiv,hPad,u]
  have hm := hmap
  rw [hImage,hScan] at hm
  have hc := (List.cons.inj (List.cons.inj hm).2).2
  have hh := (List.cons.inj hc).1
  have ht := (List.cons.inj hc).2
  have hr1 : r=1 := by omega
  refine ⟨hr1,hH,?_⟩
  simpa only [hr1,Nat.reduceAdd,H,u] using ht

theorem phase24_seven_three_twelve_complete_cut
    (R Z : List Nat) (hR : bounded R)
    (hG : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (7::3::R) 1 1))
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (7::3::R) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (7::3::R) 1 1).reverse 0) 2=
      7::12::Z) :
    exitCarry R.reverse 1=0 ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) 0 0
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 0) 2=Z := by
  let r := exitCarry R.reverse 1
  have hr : r≤1 := exit_bound R.reverse 1 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 0 1
  have hThree : exitCarry (3::R).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (3+r)/10=0
    omega
  have hThreeMod : (3+r)%10=3+r := by omega
  have hAdd : 3+(3+r)=6+r := by omega
  have hImage :
      N152CarrySeparation.NeutralRunInverse.aligned (7::3::R) 1 1=
        15::(6+r)::H := by
    simp only [aligned_cons,hThree,hThreeMod,H,r,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,hAdd]
  have hH : bounded H := by
    intro x hx
    apply hG x
    rw [hImage]
    exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem (6+r) hx)
  let u := exitCarry H.reverse 0
  have hu : u≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hSmall : exitCarry ((6+r)::H).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (6+r+u)/10=0
    omega
  have hWhole : exitCarry (15::(6+r)::H).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (15+exitCarry ((6+r)::H).reverse 0)/10=1
    rw [hSmall]
  have hMod : (6+r+1)%10=6+r+1 := by omega
  have hDiv : (6+r+1)/10=0 := by omega
  have hPad : (6+r+u)%10=6+r+u := by omega
  have hScan :
      paddedScan (15::(6+r)::H) 0 0
        (1+exitCarry (15::(6+r)::H).reverse 0) 2=
        7::((6+r+1)+5)::paddedScan H 0 0 (6+r+u) 2 := by
    simp only [padded_scan_cons,hWhole,hSmall,Nat.reduceAdd,
      Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,hMod,hDiv,hPad,u]
  have hm := hmap
  rw [hImage,hScan] at hm
  have hc := (List.cons.inj hm).2
  have hh := (List.cons.inj hc).1
  have ht := (List.cons.inj hc).2
  have hr0 : r=0 := by omega
  refine ⟨hr0,hH,?_⟩
  simpa only [hr0,Nat.add_zero,H,u] using ht

private theorem phase24_residual_head_scalar
    (a r g u : Nat) (ha : a≤18) (hr : r≤1) (hg : g≤18) (hu : u≤1)
    (hrev : (a+r)/10=0) (hcell : g=a%10+(a+r)%10)
    (hhead : 12=g%10+6+(g+u)/10) :
    (a=3 ∧ r=0) ∨ (a=7 ∧ r=1) := by
  have har : a+r<10 := by omega
  have ha10 : a<10 := by omega
  have ham : a%10=a := Nat.mod_eq_of_lt ha10
  have harm : (a+r)%10=a+r := Nat.mod_eq_of_lt har
  have hlin : g=a+(a+r) := by simpa only [ham,harm] using hcell
  have hq : (g+u)/10≤1 := by omega
  by_cases hsmall : g<10
  · have hgm : g%10=g := Nat.mod_eq_of_lt hsmall
    have hgu : g+u<10 := by omega
    have hq0 : (g+u)/10=0 := Nat.div_eq_of_lt hgu
    have hg6 : g=6 := by omega
    exact Or.inl ⟨by omega,by omega⟩
  · have hq1 : (g+u)/10=1 := by omega
    have hgm : g%10=g-10 := by omega
    have hg15 : g=15 := by omega
    exact Or.inr ⟨by omega,by omega⟩

private theorem phase22_residual_head_scalar
    (b s g u y : Nat) (hb : b≤18) (hs : s≤1) (hg : g≤18) (hu : u≤1)
    (hrev : (b+s)/10=1) (hcell : g=(b+1)%10+(b+s)%10)
    (hhead : y=g%10+2+(g+u)/10) (hy : y=3 ∨ y=7) :
    (b=10 ∧ s=0 ∧ y=3) ∨ (b=14 ∧ s=1 ∧ y=3) ∨
      (b=12 ∧ s=0 ∧ y=7) ∨ (b=16 ∧ s=1 ∧ y=7) := by
  have hb9 : 9≤b := by omega
  by_cases heq : b=9
  · have hs1 : s=1 := by omega
    have hg0 : g=0 := by
      simpa only [heq,hs1,Nat.reduceAdd,Nat.reduceMod] using hcell
    have hy2 : y=2 := by
      have hq0 : (g+u)/10=0 := by omega
      simpa only [hg0,hq0,Nat.zero_mod,Nat.zero_add,Nat.add_zero] using hhead
    omega
  · have hb10 : 10≤b := by omega
    have hbmod : (b+1)%10=b+1-10 := by omega
    have hsmod : (b+s)%10=b+s-10 := by omega
    have hlin : g=2*b+s-19 := by
      rw [hbmod,hsmod] at hcell
      omega
    have hq : (g+u)/10≤1 := by omega
    by_cases hsmall : g<10
    · have hgm : g%10=g := Nat.mod_eq_of_lt hsmall
      have hgu : g+u<10 := by omega
      have hq0 : (g+u)/10=0 := Nat.div_eq_of_lt hgu
      omega
    · have hq1 : (g+u)/10=1 := by omega
      have hgm : g%10=g-10 := by omega
      omega

theorem high_seven_residual_head_rows
    (T R V : List Nat) (d : Nat)
    (hT : bounded T) (hR : bounded R)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hJ : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 1))
    (hTr : exitCarry T.reverse 1=1) (hRr : exitCarry R.reverse 1=0)
    (h22 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=R)
    (h24 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) 0 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 0) 2=
      (12::9::d::V)++[4]) :
    2≤T.length ∧
      ∃ b C a D, T=b::C ∧ R=a::D ∧ bounded C ∧ bounded D ∧
        ((b=10 ∧ exitCarry C.reverse 1=0 ∧ a=3 ∧ exitCarry D.reverse 1=0) ∨
         (b=14 ∧ exitCarry C.reverse 1=1 ∧ a=3 ∧ exitCarry D.reverse 1=0) ∨
         (b=12 ∧ exitCarry C.reverse 1=0 ∧ a=7 ∧ exitCarry D.reverse 1=1) ∨
         (b=16 ∧ exitCarry C.reverse 1=1 ∧ a=7 ∧ exitCarry D.reverse 1=1)) := by
  have hL22 := congrArg List.length h22
  have hL24 := congrArg List.length h24
  simp only [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,List.length_append,
    List.length_cons,List.length_nil] at hL22 hL24
  have hTlen : 2≤T.length := by omega
  have hTne : T≠[] := by
    intro hz
    simp only [hz,List.length_nil] at hTlen
    omega
  have hRne : R≠[] := by
    intro hz
    have hbad : (1 : Nat)=0 := by
      simpa only [hz,List.reverse_nil,exitCarry] using hRr
    omega
  let J := N152CarrySeparation.NeutralRunInverse.aligned R 0 1
  obtain ⟨a,D,g,N,r,hRshape,ha,hD,hrDef,hr,hcell,hJshape,hg,hN,_⟩ :=
    aligned_first_cell R J 0 hR hJ rfl hRne
  have hrevR : (a+r)/10=0 := by
    simpa only [hRshape,List.reverse_cons,exit_append,exitCarry,←hrDef] using hRr
  let u := exitCarry N.reverse 0
  have hu : u≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hJrev : exitCarry J.reverse 0=(g+u)/10 := by
    rw [hJshape,List.reverse_cons,exit_append]
    rfl
  have hhead24 := congrArg (fun X : List Nat => X.headD 0) h24
  have hheadR : 12=g%10+6+(g+u)/10 := by
    change (paddedScan J 0 0 (6+exitCarry J.reverse 0) 2).headD 0=
      ((12::9::d::V)++[4]).headD 0 at hhead24
    rw [hJrev,hJshape,padded_scan_cons] at hhead24
    simp only [List.headD_cons,List.cons_append,Nat.add_zero] at hhead24
    omega
  have hRrows := phase24_residual_head_scalar a r g u ha hr hg hu hrevR
    (by simpa only [Nat.add_zero] using hcell) hheadR
  have ha37 : a=3 ∨ a=7 := by
    rcases hRrows with ⟨ha3,_⟩|⟨ha7,_⟩
    · exact Or.inl ha3
    · exact Or.inr ha7
  let H := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  obtain ⟨b,C,f,M,s,hTshape,hb,hC,hsDef,hs,hfcell,hHshape,hf,hM,_⟩ :=
    aligned_first_cell T H 1 hT hH rfl hTne
  have hrevT : (b+s)/10=1 := by
    simpa only [hTshape,List.reverse_cons,exit_append,exitCarry,←hsDef] using hTr
  let v := exitCarry M.reverse 1
  have hv : v≤1 := exit_bound M.reverse 1 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hHrev : exitCarry H.reverse 1=(f+v)/10 := by
    rw [hHshape,List.reverse_cons,exit_append]
    rfl
  have hhead22 := congrArg (fun X : List Nat => X.headD 0) h22
  have hheadT : a=f%10+2+(f+v)/10 := by
    change (paddedScan H 0 1 (2+exitCarry H.reverse 1) 4).headD 0=R.headD 0
      at hhead22
    rw [hHrev,hHshape,padded_scan_cons,hRshape] at hhead22
    simp only [List.headD_cons,Nat.add_zero] at hhead22
    omega
  have hTrows := phase22_residual_head_scalar b s f v a hb hs hf hv
    hrevT hfcell hheadT ha37
  have hRows :
      ((b=10 ∧ exitCarry C.reverse 1=0 ∧ a=3 ∧ exitCarry D.reverse 1=0) ∨
       (b=14 ∧ exitCarry C.reverse 1=1 ∧ a=3 ∧ exitCarry D.reverse 1=0) ∨
       (b=12 ∧ exitCarry C.reverse 1=0 ∧ a=7 ∧ exitCarry D.reverse 1=1) ∨
       (b=16 ∧ exitCarry C.reverse 1=1 ∧ a=7 ∧ exitCarry D.reverse 1=1)) := by
    rw [←hsDef,←hrDef]
    omega
  exact ⟨hTlen,b,C,a,D,hTshape,hRshape,hC,hD,hRows⟩

abbrev HighSevenResidualParent (Q : Nat → List Nat) (R : List Nat) : Prop :=
    HighSevenWholeParent Q R ∧
      Q 29=highThreeTargetPrefix++R ∧ (Q 23).headD 0=7 ∧
      ∃ d V, (d=5 ∨ d=7) ∧ Q 25=[7,12,12,9,d]++V ∧
        exitCarry (Q 19).reverse 0=1 ∧
        exitCarry (Q 21).reverse 1=0 ∧
        exitCarry (Q 23).reverse 1=0 ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0) 0 0
          (exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0).reverse 0) 8=
          Q 21++[16]) ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1) 0 1
          (4+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 21) 0 1).reverse 1) 4=
          10::Q 23) ∧
        (paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1) 0 0
          (1+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned (Q 23) 1 1).reverse 0) 2=
          ([7,12,12,9,d]++V)++[4]) ∧
        (Q 23).take 2=[7,3] ∧ (Q 21).take 3=[7,10,10]

theorem returning_high_three_head_seven_residual
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R0 : List Nat) (h29 : Q 29=highThreeTargetPrefix++R0)
    (h7 : (Q 23).headD 0=7) :
    HighSevenResidualParent Q R0 ∧
      ∃ d V T R, (d=5 ∨ d=7) ∧ Q 25=[7,12,12,9,d]++V ∧
        Q 21=7::10::10::T ∧ Q 23=7::3::R ∧
        bounded T ∧ bounded R ∧
        exitCarry T.reverse 1=1 ∧ exitCarry T 1=1 ∧
        exitCarry R.reverse 1=0 ∧ exitCarry R 0=1 ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) ∧
        Terminal16State T 7 ∧ 2≤T.length ∧
        (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 1
          (2+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1) 4=R) ∧
        (paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R 0 1) 0 0
          (6+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned R 0 1).reverse 0) 2=
          (12::9::d::V)++[4]) ∧
        ∃ b C a D, T=b::C ∧ R=a::D ∧ bounded C ∧ bounded D ∧
          ((b=10 ∧ exitCarry C.reverse 1=0 ∧ a=3 ∧ exitCarry D.reverse 1=0) ∨
           (b=14 ∧ exitCarry C.reverse 1=1 ∧ a=3 ∧ exitCarry D.reverse 1=0) ∨
           (b=12 ∧ exitCarry C.reverse 1=0 ∧ a=7 ∧ exitCarry D.reverse 1=1) ∨
           (b=16 ∧ exitCarry C.reverse 1=1 ∧ a=7 ∧ exitCarry D.reverse 1=1)) := by
  have hParent : HighSevenResidualParent Q R0 :=
    returning_high_three_head_seven_prefixes Q h R0 h29 h7
  have hData := hParent
  rcases hData with
    ⟨hWhole,_,_,d,V,hd,h25,_,_,_,h20raw,h22raw,h24raw,hPtake,hAtake⟩
  have hEarly := hWhole.1.1
  have hEarlier := hEarly.2.1.2.1
  rcases hEarlier with
    ⟨hGS,_,hA,_,h22word,hAf,_,hGA,_,_,_⟩
  have h23 := hWhole.1.2.1
  rcases h23 with ⟨hP,_,hPf,_,_,h24word,hGP,_,_⟩
  let T := (Q 21).drop 3
  let R := (Q 23).drop 2
  have hAshape : Q 21=7::10::10::T := by
    have hb := (List.take_append_drop 3 (Q 21)).symm
    rw [hAtake] at hb
    simpa only [List.cons_append,List.nil_append,T] using hb
  have hPshape : Q 23=7::3::R := by
    have hb := (List.take_append_drop 2 (Q 23)).symm
    rw [hPtake] at hb
    simpa only [List.cons_append,List.nil_append,R] using hb
  have hT : bounded T := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 7
      (List.mem_cons_of_mem 10 (List.mem_cons_of_mem 10 hx))
  have hR : bounded R := by
    intro x hx
    apply hP x
    rw [hPshape]
    exact List.mem_cons_of_mem 7 (List.mem_cons_of_mem 3 hx)
  have hGAraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (7::10::10::T) 0 1) := by
    simpa only [h22word,hAshape] using hGA
  have hGPraw : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (7::3::R) 1 1) := by
    simpa only [h24word,hPshape] using hGP
  have h22full : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (7::10::10::T) 0 1) 0 1
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (7::10::10::T) 0 1).reverse 1) 4=
      10::7::3::R := by
    simpa only [hAshape,hPshape] using h22raw
  have h24full : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (7::3::R) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (7::3::R) 1 1).reverse 0) 2=
      7::12::((12::9::d::V)++[4]) := by
    simpa only [hPshape,List.cons_append,List.nil_append] using h24raw
  obtain ⟨hTr,hH,h22cut⟩ :=
    phase22_seven_ten_ten_three_complete_cut T R hT hGAraw h22full
  obtain ⟨hRr,hJ,h24cut⟩ :=
    phase24_seven_three_twelve_complete_cut R ((12::9::d::V)++[4])
      hR hGPraw h24full
  have hTf : exitCarry T 1=1 := by
    simpa only [hAshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hAf
  have hRf : exitCarry R 0=1 := by
    simpa only [hPshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hPf
  have h20full : phase20Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0)=
      (7::10::10::T)++[16] := by
    simpa only [phase20Prefix,paddedScan,Nat.zero_add,hAshape] using h20raw
  obtain ⟨F,i,p,hF,hi,hs,hm⟩ :=
    (phase20_seven_ten_complete_cut
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 19) 1 0)
      (10::T) hGS h20full).2
  have hState0 : Terminal16State (10::T) 3 := ⟨F,i,p,hF,hi,hs,hm⟩
  have hState : Terminal16State T 7 :=
    terminal16_normal_step T 3 10 hState0 (by decide) (by decide)
  obtain ⟨hLen,hRows⟩ :=
    high_seven_residual_head_rows T R V d hT hR hH hJ hTr hRr h22cut h24cut
  exact ⟨hParent,d,V,T,R,hd,h25,hAshape,hPshape,hT,hR,hTr,hTf,hRr,hRf,
    hH,hJ,hState,hLen,h22cut,h24cut,hRows⟩

#print axioms phase22_seven_ten_ten_three_complete_cut
#print axioms phase24_seven_three_twelve_complete_cut
#print axioms phase24_residual_head_scalar
#print axioms phase22_residual_head_scalar
#print axioms high_seven_residual_head_rows
#print axioms returning_high_three_head_seven_residual
end PhaseTwentyTwentyFourHighSevenResidual
end UniformCapLeftTailDynamics
