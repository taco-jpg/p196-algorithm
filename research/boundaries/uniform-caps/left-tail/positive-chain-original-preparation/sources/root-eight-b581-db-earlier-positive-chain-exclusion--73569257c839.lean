import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The complete positive phase20/22/24/26 chain is impossible.
The three following words and all aligned-image carries remain distinct.
The state7 border is literal [13]; the final map retains literal [16].
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DBEarlierPositiveChainExclusion

private theorem positive_head_rows (c s q a r u d j : Nat)
    (hcLow : 8≤c) (hcHigh : c≤9)
    (hs : s≤1) (hq : q≤1) (hr : r≤1) (hu : u≤1) (hj : j≤1)
    (hC : (c+s)/10=0)
    (h22 : a=((c+1)%10+(c+s)%10)%10+7+
      ((c+1)%10+(c+s)%10+q)/10)
    (h24 : d=((a+1)%10+(a+r)%10)%10+3+
      ((a+1)%10+(a+r)%10+u)/10)
    (hD : (d+j)/10=1) :
    c=9 ∧ s=0 ∧ a=17 ∧ d=9+r := by
  have hcCases : c=8 ∨ c=9 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  rcases hcCases with rfl | rfl
  all_goals rcases hsCases with rfl | rfl
  all_goals rcases hqCases with rfl | rfl
  all_goals rcases hrCases with rfl | rfl
  all_goals refine ⟨?_,?_,?_,?_⟩ <;> omega

/-- The SAME phase22/24 heads force the state7 excess coefficient17.
Its following port must be zero. The complete phase26 map then produces
head5 or6, incompatible with the actual target inlet1 value1. -/
theorem phase22_to_phase26_positive_impossible
    (C A D F : List Nat)
    (hC : bounded C) (hA : bounded A) (hD : bounded D) (hF : bounded F)
    (hImage22 : bounded (aligned C 1 1))
    (hImage24 : bounded (aligned A 1 1))
    (hImage26 : bounded (aligned D 0 0))
    (hCLower : 8≤C.headD 0)
    (hCr : exitCarry C.reverse 1=0)
    (hDr : exitCarry D.reverse 0=1)
    (hFr : exitCarry F.reverse 1=1)
    (hState : Terminal16State (A++[13]) 7)
    (h22 : paddedScan (aligned C 1 1) 0 1
      (7+exitCarry (aligned C 1 1).reverse 1) 4=A)
    (h24 : paddedScan (aligned A 1 1) 0 0
      (3+exitCarry (aligned A 1 1).reverse 0) 2=D++[4])
    (h26 : paddedScan (aligned D 0 0) 1 0
      (5+exitCarry (aligned D 0 0).reverse 0) 8=F++[16]) : False := by
  have hCNe : C≠[] := by
    intro hNil
    have hh : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hCr
    omega
  have hANe : A≠[] := by
    intro hNil
    have hh := congrArg List.length h22
    simp only [hNil,padded_scan_length,List.length_nil] at hh
    omega
  have hDNe : D≠[] := by
    intro hNil
    have hh : (0 : Nat)=1 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hDr
    omega
  obtain ⟨c,E,hCWord⟩ := List.exists_cons_of_ne_nil hCNe
  obtain ⟨a,B,hAWord⟩ := List.exists_cons_of_ne_nil hANe
  obtain ⟨d,G,hDWord⟩ := List.exists_cons_of_ne_nil hDNe
  have hE : bounded E := fun z hz =>
    hC z (by rw [hCWord]; exact List.mem_cons_of_mem c hz)
  have hB : bounded B := fun z hz =>
    hA z (by rw [hAWord]; exact List.mem_cons_of_mem a hz)
  have hG : bounded G := fun z hz =>
    hD z (by rw [hDWord]; exact List.mem_cons_of_mem d hz)
  let s := exitCarry E.reverse 1
  let r := exitCarry B.reverse 1
  let j := exitCarry G.reverse 0
  have hs : s≤1 := exit_bound E.reverse 1 (by decide)
    (fun z hz => hE z (List.mem_reverse.mp hz))
  have hr : r≤1 := exit_bound B.reverse 1 (by decide)
    (fun z hz => hB z (List.mem_reverse.mp hz))
  have hj : j≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hSourceC : (c+s)/10=0 := by
    simpa only [hCWord,List.reverse_cons,exit_append,exitCarry,s] using hCr
  have hSourceD : (d+j)/10=1 := by
    simpa only [hDWord,List.reverse_cons,exit_append,exitCarry,j] using hDr
  have hcLow : 8≤c := by
    simpa only [hCWord,List.headD_cons] using hCLower
  have hcHigh : c≤9 := by omega
  let J := aligned E ((c+1)/10) 1
  let g := (c+1)%10+(c+s)%10
  let q := exitCarry J.reverse 1
  have hImageWord22 : aligned C 1 1=g::J := by
    rw [hCWord,aligned_cons] <;> rfl
  have hJ : bounded J := fun z hz =>
    hImage22 z (by rw [hImageWord22]; exact List.mem_cons_of_mem g hz)
  have hq : q≤1 := exit_bound J.reverse 1 (by decide)
    (fun z hz => hJ z (List.mem_reverse.mp hz))
  have hImageReverse22 :
      exitCarry (aligned C 1 1).reverse 1=(g+q)/10 := by
    rw [hImageWord22,List.reverse_cons,exit_append] <;> rfl
  have hHead22 : a=g%10+7+(g+q)/10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) h22
    rw [hImageReverse22,hImageWord22,padded_scan_cons] at hh
    have he : g%10+(7+(g+q)/10)=a := by
      simpa only [hAWord,List.headD_cons,Nat.add_zero] using hh
    omega
  let K := aligned B ((a+1)/10) 1
  let k := (a+1)%10+(a+r)%10
  let u := exitCarry K.reverse 0
  have hImageWord24 : aligned A 1 1=k::K := by
    rw [hAWord,aligned_cons] <;> rfl
  have hK : bounded K := fun z hz =>
    hImage24 z (by rw [hImageWord24]; exact List.mem_cons_of_mem k hz)
  have hu : u≤1 := exit_bound K.reverse 0 (by decide)
    (fun z hz => hK z (List.mem_reverse.mp hz))
  have hImageReverse24 :
      exitCarry (aligned A 1 1).reverse 0=(k+u)/10 := by
    rw [hImageWord24,List.reverse_cons,exit_append] <;> rfl
  have hHead24 : d=k%10+3+(k+u)/10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) h24
    rw [hImageReverse24,hImageWord24,padded_scan_cons] at hh
    have he : k%10+(3+(k+u)/10)=d := by
      simpa only [hDWord,List.cons_append,List.headD_cons,Nat.add_zero] using hh
    omega
  have hRows := positive_head_rows c s q a r u d j hcLow hcHigh
    hs hq hr hu hj hSourceC
    (by simpa only [g] using hHead22)
    (by simpa only [k] using hHead24) hSourceD
  have hrZero : r=0 := by
    by_cases hrOne : r=1
    · have hBPad : bounded (B++[13]) := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hB z hz
        · have he : z=13 := List.mem_singleton.mp hz
          rw [he]
          decide
      have hExcess : Terminal16State ((7+10)::(B++[13])) 7 := by
        simpa only [hAWord,hRows.2.2.1,List.cons_append,Nat.reduceAdd] using hState
      have hLiteral :
          exitCarry (B++[13]).reverse 1=exitCarry B.reverse 1 := by
        rw [List.reverse_append,exit_append] <;> rfl
      have hBOne : exitCarry B.reverse 1=1 := hrOne
      exact False.elim (terminal16_excess_reverse_impossible (B++[13]) 7
        hExcess hBPad (hLiteral.trans hBOne))
    · omega
  have hdNine : d=9 := by
    have hh := hRows.2.2.2
    rw [hrZero] at hh
    omega
  have hjOne : j=1 := by
    rw [hdNine] at hSourceD
    omega
  have hGOne : exitCarry G.reverse 0=1 := hjOne
  let M := aligned G 0 0
  let w := exitCarry M.reverse 0
  have hImageWord26 : aligned D 0 0=9::M := by
    rw [hDWord,aligned_cons,hdNine,hGOne] <;>
      simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,M]
  have hM : bounded M := fun z hz =>
    hImage26 z (by rw [hImageWord26]; exact List.mem_cons_of_mem 9 hz)
  have hw : w≤1 := exit_bound M.reverse 0 (by decide)
    (fun z hz => hM z (List.mem_reverse.mp hz))
  have hImageReverse26 :
      exitCarry (aligned D 0 0).reverse 0=(9+w)/10 := by
    rw [hImageWord26,List.reverse_cons,exit_append] <;> rfl
  have hFinalHead : (F++[16]).headD 0=5+(9+w)/10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) h26
    rw [hImageReverse26,hImageWord26,padded_scan_cons] at hh
    have he : 5+(9+w)/10=(F++[16]).headD 0 := by
      simpa only [List.headD_cons,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hh
    exact he.symm
  have hFNe : F≠[] := by
    intro hNil
    have hh : (16 : Nat)=5+(9+w)/10 := by
      simpa only [hNil,List.nil_append,List.headD_cons] using hFinalHead
    omega
  obtain ⟨f,H,hFWord⟩ := List.exists_cons_of_ne_nil hFNe
  have hH : bounded H := fun z hz =>
    hF z (by rw [hFWord]; exact List.mem_cons_of_mem f hz)
  have hHBit : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun z hz => hH z (List.mem_reverse.mp hz))
  have hFPositive : (f+exitCarry H.reverse 1)/10=1 := by
    simpa only [hFWord,List.reverse_cons,exit_append,exitCarry] using hFr
  have hfSmall : f=5+(9+w)/10 := by
    simpa only [hFWord,List.cons_append,List.headD_cons] using hFinalHead
  omega

/-- The original positive phase20 map supplies the lower head bound used
above. All four complete maps and both literal target borders are retained. -/
theorem phase20_to_phase26_positive_impossible
    (T C A D F : List Nat)
    (hT : bounded T) (hC : bounded C) (hA : bounded A)
    (hD : bounded D) (hF : bounded F)
    (hImage20 : bounded (aligned T 1 0))
    (hImage22 : bounded (aligned C 1 1))
    (hImage24 : bounded (aligned A 1 1))
    (hImage26 : bounded (aligned D 0 0))
    (hTr : exitCarry T.reverse 0=1)
    (hCr : exitCarry C.reverse 1=0)
    (hDr : exitCarry D.reverse 0=1)
    (hFr : exitCarry F.reverse 1=1)
    (hState : Terminal16State (A++[13]) 7)
    (h20 : paddedScan (aligned T 1 0) 0 0
      (8+exitCarry (aligned T 1 0).reverse 0) 8=C++[16])
    (h22 : paddedScan (aligned C 1 1) 0 1
      (7+exitCarry (aligned C 1 1).reverse 1) 4=A)
    (h24 : paddedScan (aligned A 1 1) 0 0
      (3+exitCarry (aligned A 1 1).reverse 0) 2=D++[4])
    (h26 : paddedScan (aligned D 0 0) 1 0
      (5+exitCarry (aligned D 0 0).reverse 0) 8=F++[16]) : False := by
  have hTNe : T≠[] := by
    intro hNil
    have hh : (0 : Nat)=1 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hTr
    omega
  have hCNe : C≠[] := by
    intro hNil
    have hh : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hCr
    omega
  obtain ⟨t,S,hTWord⟩ := List.exists_cons_of_ne_nil hTNe
  obtain ⟨c,E,hCWord⟩ := List.exists_cons_of_ne_nil hCNe
  let J := aligned S ((t+1)/10) 0
  let g := (t+1)%10+(t+exitCarry S.reverse 0)%10
  have hImageWord : aligned T 1 0=g::J := by
    rw [hTWord,aligned_cons] <;> rfl
  have hCLower : 8≤C.headD 0 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) h20
    rw [hImageWord,padded_scan_cons] at hh
    have he : g%10+(8+exitCarry (g::J).reverse 0)=c := by
      simpa only [hCWord,List.cons_append,List.headD_cons,Nat.add_zero] using hh
    have hc : 8≤c := by omega
    simpa only [hCWord,List.headD_cons] using hc
  exact phase22_to_phase26_positive_impossible C A D F hC hA hD hF
    hImage22 hImage24 hImage26 hCLower hCr hDr hFr hState h22 h24 h26

#print axioms phase22_to_phase26_positive_impossible
#print axioms phase20_to_phase26_positive_impossible
end B581DBEarlierPositiveChainExclusion
end UniformCapLeftTailDynamics
