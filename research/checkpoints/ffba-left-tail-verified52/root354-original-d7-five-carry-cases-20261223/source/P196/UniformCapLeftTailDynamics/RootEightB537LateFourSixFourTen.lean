import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete first-cell correlation for the SAME B537 phase20/22/24/26
maps, conditional on Q19 residual head4. Every remaining word is
unbounded. The phase26 target zero port excludes Q25 head9.
All four complete remainders retain their original borders.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537LateFourSixFourTen

def B537FourSixFourTenData (R T P X Y : List Nat) : Prop :=
  ∃ A B C D F : List Nat,
    R=4::A ∧ T=6::B ∧ P=4::C ∧ X=10::D ∧
    Y=(7+exitCarry D.reverse 0)::F ∧
    bounded A ∧ bounded B ∧ bounded C ∧ bounded D ∧ bounded F ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 0) ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned B 0 1) ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned C 0 1) ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) ∧
    exitCarry A.reverse 0=1 ∧
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0=1 ∧
    exitCarry B.reverse 1=0 ∧ exitCarry C.reverse 1=0 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 0)
      1 0 0 8=B++[16] ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned B 0 1)
      1 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 0 1).reverse 1)
      4=C ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned C 0 1)
      0 0
      (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned C 0 1).reverse 0)
      2=D++[4] ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 1 0)
      0 0
      (exitCarry D.reverse 0+
        exitCarry (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).reverse 0)
      8=F++[16] ∧
    Terminal16State (B++[16,16]) 0 ∧
    Terminal16State (C++[13]) 4 ∧
    Terminal16State (D++[4,10]) 8 ∧
    Terminal16State (F++[16,16]) (exitCarry D.reverse 0)

theorem b537_late_four_six_four_ten_complete
    (R T P X Y : List Nat)
    (hR : bounded R) (hT : bounded T) (hP : bounded P)
    (hX : bounded X) (hY : bounded Y)
    (hImage20 : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 0))
    (hImage22 : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hImage24 : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 0 1))
    (hImage26 : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hRHead : R.headD 0=4)
    (hTReverse : exitCarry T.reverse 1=0)
    (hXReverse : exitCarry X.reverse 0=1)
    (hYReverse : exitCarry Y.reverse 1=0)
    (h20 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R 0 0)
      1 0
      (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned R 0 0).reverse 0)
      8=T++[16])
    (h22 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1)
      1 1 0 4=P)
    (h24 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned P 0 1)
      1 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 0 1).reverse 0)
      2=X++[4])
    (h26 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 0)
      0 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0)
      8=Y++[16]) :
    B537FourSixFourTenData R T P X Y := by
  obtain ⟨A,hRWord⟩ : ∃ A : List Nat, R=4::A := by
    cases R with
    | nil => simp only [List.headD_nil] at hRHead; omega
    | cons r A =>
        have hr : r=4 := by simpa only [List.headD_cons] using hRHead
        subst r
        exact ⟨A,rfl⟩
  have hTNe : T≠[] := by
    intro hn
    have hh := hTReverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  have hPNe : P≠[] := by
    intro hn
    have hh := congrArg List.length h22
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,List.length_nil] at hh
    omega
  have hXNe : X≠[] := by
    intro hn
    have hh := hXReverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  have hYNe : Y≠[] := by
    intro hn
    have hh := hYReverse
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨t,B,hTWord⟩ : ∃ t B, T=t::B := by
    cases T with
    | nil => exact False.elim (hTNe rfl)
    | cons t B => exact ⟨t,B,rfl⟩
  obtain ⟨p,C,hPWord⟩ : ∃ p C, P=p::C := by
    cases P with
    | nil => exact False.elim (hPNe rfl)
    | cons p C => exact ⟨p,C,rfl⟩
  obtain ⟨x,D,hXWord⟩ : ∃ x D, X=x::D := by
    cases X with
    | nil => exact False.elim (hXNe rfl)
    | cons x D => exact ⟨x,D,rfl⟩
  obtain ⟨y,F,hYWord⟩ : ∃ y F, Y=y::F := by
    cases Y with
    | nil => exact False.elim (hYNe rfl)
    | cons y F => exact ⟨y,F,rfl⟩
  have hA : bounded A := fun z hz => hR z
    (by rw [hRWord]; exact List.mem_cons_of_mem 4 hz)
  have hB : bounded B := fun z hz => hT z
    (by rw [hTWord]; exact List.mem_cons_of_mem t hz)
  have hC : bounded C := fun z hz => hP z
    (by rw [hPWord]; exact List.mem_cons_of_mem p hz)
  have hD : bounded D := fun z hz => hX z
    (by rw [hXWord]; exact List.mem_cons_of_mem x hz)
  have hF : bounded F := fun z hz => hY z
    (by rw [hYWord]; exact List.mem_cons_of_mem y hz)
  let a := exitCarry A.reverse 0
  let b := exitCarry B.reverse 1
  let c := exitCarry C.reverse 1
  let d := exitCarry D.reverse 0
  have ha : a≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => hA z (List.mem_reverse.mp hz))
  have hb : b≤1 := exit_bound B.reverse 1 (by decide)
    (fun z hz => hB z (List.mem_reverse.mp hz))
  have hc : c≤1 := exit_bound C.reverse 1 (by decide)
    (fun z hz => hC z (List.mem_reverse.mp hz))
  have hd : d≤1 := exit_bound D.reverse 0 (by decide)
    (fun z hz => hD z (List.mem_reverse.mp hz))
  have hFBit : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun z hz => hF z (List.mem_reverse.mp hz))
  have hTCell : (t+b)/10=0 := by
    simpa only [hTWord,List.reverse_cons,exit_append,exitCarry,b] using hTReverse
  have hXCell : (x+d)/10=1 := by
    simpa only [hXWord,List.reverse_cons,exit_append,exitCarry,d] using hXReverse
  have hYCell : (y+exitCarry F.reverse 1)/10=0 := by
    simpa only [hYWord,List.reverse_cons,exit_append,exitCarry] using hYReverse
  have htUpper : t≤9 := by omega
  have hxLower : 9≤x := by omega
  have hyUpper : y≤9 := by omega
  let g := 4%10+(4+a)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 0
  have hAlign20 : N152CarrySeparation.NeutralRunInverse.aligned R 0 0=g::G := by
    simp only [hRWord,aligned_cons,Nat.add_zero,Nat.reduceDiv,g,G,a]
  have hG : bounded G := fun z hz => hImage20 z
    (by rw [hAlign20]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hg : g=8+a := by dsimp only [g]; omega
  have hCell20 : (g+1)%10+(5+(g+u)/10)=t := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h20
    rw [hAlign20,padded_scan_cons] at hh
    simpa only [hTWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,u] using hh
  have haOne : a=1 := by omega
  have htValue : t=5+u := by omega
  let k := (t+1)%10+(t+b)%10
  let K := N152CarrySeparation.NeutralRunInverse.aligned B 0 1
  have htDiv : (t+1)/10=0 := by omega
  have hAlign22 : N152CarrySeparation.NeutralRunInverse.aligned T 1 1=k::K := by
    simp only [hTWord,aligned_cons,htDiv,k,K,b]
  have hK : bounded K := fun z hz => hImage22 z
    (by rw [hAlign22]; exact List.mem_cons_of_mem k hz)
  let v := exitCarry K.reverse 1
  have hv : v≤1 := exit_bound K.reverse 1 (by decide)
    (fun z hz => hK z (List.mem_reverse.mp hz))
  have hk : k=2*t+1+b := by dsimp only [k]; omega
  have hCell22 : (k+1)%10=p := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h22
    rw [hAlign22,padded_scan_cons] at hh
    simpa only [hPWord,List.headD_cons,Nat.add_zero] using hh
  have hpRange : 2≤p ∧ p≤5 := by omega
  let q := p%10+(p+c)%10
  let H := N152CarrySeparation.NeutralRunInverse.aligned C 0 1
  have hpDiv : p/10=0 := by omega
  have hAlign24 : N152CarrySeparation.NeutralRunInverse.aligned P 0 1=q::H := by
    simp only [hPWord,aligned_cons,Nat.add_zero,hpDiv,q,H,c]
  have hH : bounded H := fun z hz => hImage24 z
    (by rw [hAlign24]; exact List.mem_cons_of_mem q hz)
  let w := exitCarry H.reverse 0
  have hw : w≤1 := exit_bound H.reverse 0 (by decide)
    (fun z hz => hH z (List.mem_reverse.mp hz))
  have hq : q=2*p+c := by dsimp only [q]; omega
  have hCell24 : (q+1)%10+(1+(q+w)/10)=x := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h24
    rw [hAlign24,padded_scan_cons] at hh
    simpa only [hXWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,w] using hh
  let z := x%10+(x+d)%10
  let I := N152CarrySeparation.NeutralRunInverse.aligned D (x/10) 0
  have hAlign26 : N152CarrySeparation.NeutralRunInverse.aligned X 0 0=z::I := by
    simp only [hXWord,aligned_cons,Nat.add_zero,z,I,d]
  have hI : bounded I := fun n hn => hImage26 n
    (by rw [hAlign26]; exact List.mem_cons_of_mem z hn)
  let e := exitCarry I.reverse 0
  have he : e≤1 := exit_bound I.reverse 0 (by decide)
    (fun n hn => hI n (List.mem_reverse.mp hn))
  have hCell26 : z%10+(7+(z+e)/10)=y := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h26
    rw [hAlign26,padded_scan_cons] at hh
    simpa only [hYWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,Nat.add_zero,e] using hh
  have htSix : t=6 := by
    by_cases hFive : t=5
    · have hxNine : x=9 := by omega
      have hdOne : d=1 := by omega
      have hzNine : z=9 := by dsimp only [z]; omega
      have hFalse : False := by omega
      exact False.elim hFalse
    · omega
  have huOne : u=1 := by omega
  have hbZero : b=0 := by omega
  have hpFour : p=4 := by omega
  have hcZero : c=0 := by omega
  have hxTen : x=10 := by omega
  have hz : z=d := by dsimp only [z]; omega
  have hy : y=7+d := by omega
  have hT6 : T=6::B := by simpa only [htSix] using hTWord
  have hP4 : P=4::C := by simpa only [hpFour] using hPWord
  have hX10 : X=10::D := by simpa only [hxTen] using hXWord
  have hY7 : Y=(7+exitCarry D.reverse 0)::F := by
    simpa only [hy,d] using hYWord
  have hIActual : bounded (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) := by
    simpa only [I,hxTen,Nat.reduceDiv] using hI
  have hTail20 : paddedScan G 1 0 0 8=B++[16] := by
    have hh := congrArg List.tail h20
    rw [hAlign20,padded_scan_cons] at hh
    simp only [hTWord,List.cons_append,List.tail_cons] at hh
    change paddedScan G ((g+1)/10) 0 ((g+u)%10) 8=B++[16] at hh
    have hi : (g+1)/10=1 := by omega
    have hp0 : (g+u)%10=0 := by omega
    simpa only [hi,hp0] using hh
  have hTail22 : paddedScan K 1 1 (3+v) 4=C := by
    have hh := congrArg List.tail h22
    rw [hAlign22,padded_scan_cons] at hh
    simp only [hPWord,List.tail_cons] at hh
    change paddedScan K ((k+1)/10) 1 ((k+v)%10) 4=C at hh
    have hi : (k+1)/10=1 := by omega
    have hp3 : (k+v)%10=3+v := by omega
    simpa only [hi,hp3] using hh
  have hTail24 : paddedScan H 0 0 (8+w) 2=D++[4] := by
    have hh := congrArg List.tail h24
    rw [hAlign24,padded_scan_cons] at hh
    simp only [hXWord,List.cons_append,List.tail_cons] at hh
    change paddedScan H ((q+1)/10) 0 ((q+w)%10) 2=D++[4] at hh
    have hi : (q+1)/10=0 := by omega
    have hp8 : (q+w)%10=8+w := by omega
    simpa only [hi,hp8] using hh
  have hTail26Raw : paddedScan I 0 0 (d+e) 8=F++[16] := by
    have hh := congrArg List.tail h26
    rw [hAlign26,padded_scan_cons] at hh
    simp only [hYWord,List.cons_append,List.tail_cons] at hh
    change paddedScan I ((z+0)/10) 0 ((z+e)%10) 8=F++[16] at hh
    have hi : (z+0)/10=0 := by omega
    have hpD : (z+e)%10=d+e := by omega
    simpa only [hi,hpD] using hh
  have hTail26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned D 1 0) 0 0
      (d+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 1 0).reverse 0)
      8=F++[16] := by
    simpa only [I,e,hxTen,Nat.reduceDiv] using hTail26Raw
  have hBState : Terminal16State (B++[16,16]) 0 := by
    have hh := padded_terminal16_state G (B++[16]) 1 0 0 8 0 hG
      (by decide) (by decide) (by decide) (by change 0+1=0+u; omega) hTail20.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hh
  have hCState : Terminal16State (C++[13]) 4 := by
    have hh := padded_terminal16_state K C 1 1 (3+v) 4 4 hK
      (by decide) (by decide) (by decide) (by change (3+v)+1=4+v; omega)
      hTail22.symm
    simpa only [Nat.reduceAdd] using hh
  have hDState : Terminal16State (D++[4,10]) 8 := by
    have hh := padded_terminal16_state H (D++[4]) 0 0 (8+w) 2 8 hH
      (by decide) (by decide) (by decide) (by change (8+w)+0=8+w; omega)
      hTail24.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hh
  have hFState : Terminal16State (F++[16,16]) d := by
    have hh := padded_terminal16_state I (F++[16]) 0 0 (d+e) 8 d hI
      (by decide) (by decide) (by decide) (by change (d+e)+0=d+e; omega)
      hTail26Raw.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hh
  exact ⟨A,B,C,D,F,hRWord,hT6,hP4,hX10,hY7,hA,hB,hC,hD,hF,hG,hK,hH,hIActual,
    haOne,huOne,hbZero,hcZero,hTail20,hTail22,hTail24,hTail26,
    hBState,hCState,hDState,hFState⟩

#print axioms b537_late_four_six_four_ten_complete
end B537LateFourSixFourTen
end UniformCapLeftTailDynamics
