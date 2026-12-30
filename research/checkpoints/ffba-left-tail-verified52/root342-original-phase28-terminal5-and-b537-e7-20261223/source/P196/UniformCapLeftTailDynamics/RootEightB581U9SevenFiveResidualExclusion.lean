import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact remaining phase2/4/6 obstruction in the original U9 source7,5 arm.
All three complete scans, their independent image carries, and the final
positive phase8 source port are retained. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenFiveResidualExclusion

theorem phase2_five_phase4_eight_phase6_eight_positive_impossible
    (P A V K : List Nat)
    (hPState : Terminal16State (P++[10]) 5)
    (hPMap : AlignedPaddedState P (A++[16]) 0 0 0 2 8 1)
    (hPExact : paddedScan (aligned P 0 0) 1 0
      (1+exitCarry (aligned P 0 0).reverse 0) 8=A++[16])
    (hAMap : AlignedPaddedState A (V++[10]) 0 1 1 8 4 1)
    (hAExact : paddedScan (aligned A 0 1) 1 1
      (7+exitCarry (aligned A 0 1).reverse 1) 4=V++[10])
    (hVMap : AlignedPaddedState V K 1 1 0 8 2 1)
    (hVExact : paddedScan (aligned V 1 1) 0 0
      (8+exitCarry (aligned V 1 1).reverse 0) 2=K)
    (hK : bounded K) (hKReverse : exitCarry K.reverse 0=1) : False := by
  have hPNe : P≠[] := by
    intro hn
    have hh := hPMap.source_reverse
    rw [hn] at hh
    change (0 : Nat)=1 at hh
    omega
  obtain ⟨p,B,hPWord⟩ : ∃ p B, P=p::B := by
    cases P with
    | nil => exact False.elim (hPNe rfl)
    | cons p B => exact ⟨p,B,rfl⟩
  have hANe : A≠[] := by
    intro hn
    have hh := congrArg (fun W : List Nat => W.length) hPExact
    rw [padded_scan_length,aligned_length] at hh
    simp only [hn,hPWord,List.length_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨a,C,hAWord⟩ : ∃ a C, A=a::C := by
    cases A with
    | nil => exact False.elim (hANe rfl)
    | cons a C => exact ⟨a,C,rfl⟩
  have hVNe : V≠[] := by
    intro hn
    have hh := congrArg (fun W : List Nat => W.length) hAExact
    rw [padded_scan_length,aligned_length] at hh
    simp only [hn,hAWord,List.length_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨v,D,hVWord⟩ : ∃ v D, V=v::D := by
    cases V with
    | nil => exact False.elim (hVNe rfl)
    | cons v D => exact ⟨v,D,rfl⟩
  have hKNe : K≠[] := by
    intro hn
    rw [hn] at hKReverse
    change (0 : Nat)=1 at hKReverse
    omega
  obtain ⟨k,E,hKWord⟩ : ∃ k E, K=k::E := by
    cases K with
    | nil => exact False.elim (hKNe rfl)
    | cons k E => exact ⟨k,E,rfl⟩
  have hB : bounded B := fun x hx => hPMap.source_bounded x
    (by rw [hPWord]; exact List.mem_cons_of_mem p hx)
  have hC : bounded C := fun x hx => hAMap.source_bounded x
    (by rw [hAWord]; exact List.mem_cons_of_mem a hx)
  have hD : bounded D := fun x hx => hVMap.source_bounded x
    (by rw [hVWord]; exact List.mem_cons_of_mem v hx)
  have hE : bounded E := fun x hx => hK x
    (by rw [hKWord]; exact List.mem_cons_of_mem k hx)
  let sP := exitCarry B.reverse 0
  let sA := exitCarry C.reverse 1
  let sV := exitCarry D.reverse 1
  let sK := exitCarry E.reverse 0
  have hsP : sP≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hsA : sA≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hsV : sV≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hsK : sK≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hPReverse : (p+sP)/10=1 := by
    simpa only [hPWord,List.reverse_cons,exit_append,exitCarry,sP]
      using hPMap.source_reverse
  have hAReverse : (a+sA)/10=1 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry,sA]
      using hAMap.source_reverse
  have hVReverse : (v+sV)/10=1 := by
    simpa only [hVWord,List.reverse_cons,exit_append,exitCarry,sV]
      using hVMap.source_reverse
  have hKReverseHead : (k+sK)/10=1 := by
    simpa only [hKWord,List.reverse_cons,exit_append,exitCarry,sK]
      using hKReverse
  have hpUpper : p≤15 := by
    have hh := (terminal16_head_bounds (P++[10]) 5 hPState).2
    simpa only [hPWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  let gP := p%10+(p+sP)%10
  let GP := aligned B (p/10) 0
  let gA := a%10+(a+sA)%10
  let GA := aligned C (a/10) 1
  let gV := (v+1)%10+(v+sV)%10
  let GV := aligned D ((v+1)/10) 1
  have hPForm : aligned P 0 0=gP::GP := by
    simp only [hPWord,aligned_cons,gP,GP,sP,Nat.add_zero]
  have hAForm : aligned A 0 1=gA::GA := by
    simp only [hAWord,aligned_cons,gA,GA,sA,Nat.add_zero]
  have hVForm : aligned V 1 1=gV::GV := by
    simp only [hVWord,aligned_cons,gV,GV,sV]
  have hGP : bounded GP := fun x hx => hPMap.image_bounded x
    (by rw [hPForm]; exact List.mem_cons_of_mem gP hx)
  have hGA : bounded GA := fun x hx => hAMap.image_bounded x
    (by rw [hAForm]; exact List.mem_cons_of_mem gA hx)
  have hGV : bounded GV := fun x hx => hVMap.image_bounded x
    (by rw [hVForm]; exact List.mem_cons_of_mem gV hx)
  let uP := exitCarry GP.reverse 0
  let uA := exitCarry GA.reverse 1
  let uV := exitCarry GV.reverse 0
  have huP : uP≤1 := exit_bound GP.reverse 0 (by decide)
    (fun x hx => hGP x (List.mem_reverse.mp hx))
  have huA : uA≤1 := exit_bound GA.reverse 1 (by decide)
    (fun x hx => hGA x (List.mem_reverse.mp hx))
  have huV : uV≤1 := exit_bound GV.reverse 0 (by decide)
    (fun x hx => hGV x (List.mem_reverse.mp hx))
  have hPImage : exitCarry (aligned P 0 0).reverse 0=(gP+uP)/10 := by
    simp only [hPForm,List.reverse_cons,exit_append,exitCarry,uP]
  have hAImage : exitCarry (aligned A 0 1).reverse 1=(gA+uA)/10 := by
    simp only [hAForm,List.reverse_cons,exit_append,exitCarry,uA]
  have hVImage : exitCarry (aligned V 1 1).reverse 0=(gV+uV)/10 := by
    simp only [hVForm,List.reverse_cons,exit_append,exitCarry,uV]
  have hPHead : (gP+1)%10+(1+(gP+uP)/10)=a := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hPExact
    rw [hPImage,hPForm,padded_scan_cons] at hh
    simpa only [hAWord,List.cons_append,List.headD_cons] using hh
  have hAHead : (gA+1)%10+(7+(gA+uA)/10)=v := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hAExact
    rw [hAImage,hAForm,padded_scan_cons] at hh
    simpa only [hVWord,List.cons_append,List.headD_cons] using hh
  have hVHead : gV%10+(8+(gV+uV)/10)=k := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hVExact
    rw [hVImage,hVForm,padded_scan_cons] at hh
    simpa only [hKWord,List.headD_cons,Nat.add_zero] using hh
  have hACases : a=9 ∨ a=10 := by
    dsimp only [gP] at hPHead
    omega
  rcases hACases with hANine | hATen
  · have hsAOne : sA=1 := by omega
    have hgA : gA=9 := by
      dsimp only [gA]
      rw [hANine,hsAOne]
      rfl
    rw [hgA] at hAHead
    omega
  · have hgA : gA=sA := by
      dsimp only [gA]
      rw [hATen]
      omega
    rw [hgA] at hAHead
    have hsAOne : sA=1 := by omega
    have hVNine : v=9 := by omega
    have hsVOne : sV=1 := by omega
    have hgV : gV=0 := by
      dsimp only [gV]
      rw [hVNine,hsVOne]
      rfl
    rw [hgV] at hVHead
    omega

#print axioms phase2_five_phase4_eight_phase6_eight_positive_impossible
end B581U9SevenFiveResidualExclusion
end UniformCapLeftTailDynamics
