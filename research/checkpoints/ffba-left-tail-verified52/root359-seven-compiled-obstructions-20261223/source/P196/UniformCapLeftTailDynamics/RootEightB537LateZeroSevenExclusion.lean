import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The first original B537 late0 correlation cannot have Q17
residual head7 once the SAME Q25 residual has reverse0 port1.
The four complete phase18/20/22/24 maps retain their original
outer/reflected inlets, independent image ports and literal
right borders. The source lists have arbitrary length.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537LateZeroSevenExclusion

theorem b537_late_zero_phase18_seven_impossible
    (E R T P X : List Nat)
    (hE : bounded E) (hR : bounded R) (hT : bounded T)
    (hP : bounded P) (hX : bounded X)
    (hImage18 : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 0 1))
    (hImage20 : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 0))
    (hImage22 : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hImage24 : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 0 1))
    (hEHead : E.headD 0=7)
    (hTReverse : exitCarry T.reverse 1=0)
    (hXReverse : exitCarry X.reverse 0=1)
    (h18 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 0 1)
      1 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 0 1).reverse 0)
      2=R++[4])
    (h20 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R 0 0)
      1 0
      (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned R 0 0).reverse 0)
      8=T++[16])
    (h22 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1)
      1 1 0 4=P)
    (h24 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned P 0 1)
      1 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 0 1).reverse 0)
      2=X++[4]) : False := by
  obtain ⟨A,hEWord⟩ : ∃ A : List Nat, E=7::A := by
    cases E with
    | nil =>
        simp only [List.headD_nil] at hEHead
        omega
    | cons e A =>
        have he : e=7 := by simpa only [List.headD_cons] using hEHead
        subst e
        exact ⟨A,rfl⟩
  have hRNe : R≠[] := by
    intro hn
    have hh := congrArg List.length h18
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hEWord,hn,List.length_append,List.length_cons,List.length_nil] at hh
    omega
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
  obtain ⟨r,B,hRWord⟩ : ∃ r B, R=r::B := by
    cases R with
    | nil => exact False.elim (hRNe rfl)
    | cons r B => exact ⟨r,B,rfl⟩
  obtain ⟨t,C,hTWord⟩ : ∃ t C, T=t::C := by
    cases T with
    | nil => exact False.elim (hTNe rfl)
    | cons t C => exact ⟨t,C,rfl⟩
  obtain ⟨p,D,hPWord⟩ : ∃ p D, P=p::D := by
    cases P with
    | nil => exact False.elim (hPNe rfl)
    | cons p D => exact ⟨p,D,rfl⟩
  obtain ⟨x,L,hXWord⟩ : ∃ x L, X=x::L := by
    cases X with
    | nil => exact False.elim (hXNe rfl)
    | cons x L => exact ⟨x,L,rfl⟩
  have hA : bounded A := fun z hz => hE z
    (by rw [hEWord]; exact List.mem_cons_of_mem 7 hz)
  have hB : bounded B := fun z hz => hR z
    (by rw [hRWord]; exact List.mem_cons_of_mem r hz)
  have hC : bounded C := fun z hz => hT z
    (by rw [hTWord]; exact List.mem_cons_of_mem t hz)
  have hD : bounded D := fun z hz => hP z
    (by rw [hPWord]; exact List.mem_cons_of_mem p hz)
  have hL : bounded L := fun z hz => hX z
    (by rw [hXWord]; exact List.mem_cons_of_mem x hz)
  let s := exitCarry A.reverse 1
  have hs : s≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => hA z (List.mem_reverse.mp hz))
  let g := 7%10+(7+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
  have hAlign18 : N152CarrySeparation.NeutralRunInverse.aligned E 0 1=g::G := by
    simp only [hEWord,aligned_cons,Nat.add_zero,Nat.reduceDiv,g,G,s]
  have hG : bounded G := fun z hz => hImage18 z
    (by rw [hAlign18]; exact List.mem_cons_of_mem g hz)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hg : g=14+s := by dsimp only [g]; omega
  have hCell18 : (g+1)%10+(g+u)/10=r := by
    have hh := congrArg (fun Y : List Nat => Y.headD 0) h18
    rw [hAlign18,padded_scan_cons] at hh
    simpa only [hRWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,u] using hh
  have hr : 6≤r ∧ r≤7 := by omega
  let a := exitCarry B.reverse 0
  have ha : a≤1 := exit_bound B.reverse 0 (by decide)
    (fun z hz => hB z (List.mem_reverse.mp hz))
  let k := r%10+(r+a)%10
  let K := N152CarrySeparation.NeutralRunInverse.aligned B 0 0
  have hrDiv : r/10=0 := by omega
  have hAlign20 : N152CarrySeparation.NeutralRunInverse.aligned R 0 0=k::K := by
    simp only [hRWord,aligned_cons,Nat.add_zero,hrDiv,k,K,a]
  have hK : bounded K := fun z hz => hImage20 z
    (by rw [hAlign20]; exact List.mem_cons_of_mem k hz)
  let v := exitCarry K.reverse 0
  have hv : v≤1 := exit_bound K.reverse 0 (by decide)
    (fun z hz => hK z (List.mem_reverse.mp hz))
  have hk : k=2*r+a := by dsimp only [k]; omega
  have hCell20 : (k+1)%10+(5+(k+v)/10)=t := by
    have hh := congrArg (fun Y : List Nat => Y.headD 0) h20
    rw [hAlign20,padded_scan_cons] at hh
    simpa only [hTWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,v] using hh
  have htRange : 9≤t ∧ t≤12 := by omega
  have hCBit : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun z hz => hC z (List.mem_reverse.mp hz))
  have hTCell : (t+exitCarry C.reverse 1)/10=0 := by
    simpa only [hTWord,List.reverse_cons,exit_append,exitCarry] using hTReverse
  have ht : t=9 := by omega
  have hCZero : exitCarry C.reverse 1=0 := by omega
  have hTWordNine : T=9::C := by simpa only [ht] using hTWord
  have hAlign22 : N152CarrySeparation.NeutralRunInverse.aligned T 1 1=
      9::N152CarrySeparation.NeutralRunInverse.aligned C 1 1 := by
    simp only [hTWordNine,aligned_cons,hCZero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hp : p=0 := by
    have hh := congrArg (fun Y : List Nat => Y.headD 0) h22
    rw [hAlign22,padded_scan_cons] at hh
    simpa only [hPWord,List.headD_cons,Nat.reduceAdd,Nat.reduceMod] using hh.symm
  have hPWordZero : P=0::D := by simpa only [hp] using hPWord
  let b := exitCarry D.reverse 1
  have hb : b≤1 := exit_bound D.reverse 1 (by decide)
    (fun z hz => hD z (List.mem_reverse.mp hz))
  let w := 0%10+(0+b)%10
  let W := N152CarrySeparation.NeutralRunInverse.aligned D 0 1
  have hAlign24 : N152CarrySeparation.NeutralRunInverse.aligned P 0 1=w::W := by
    simp only [hPWordZero,aligned_cons,Nat.reduceAdd,Nat.reduceDiv,w,W,b]
  have hW : bounded W := fun z hz => hImage24 z
    (by rw [hAlign24]; exact List.mem_cons_of_mem w hz)
  let e := exitCarry W.reverse 0
  have he : e≤1 := exit_bound W.reverse 0 (by decide)
    (fun z hz => hW z (List.mem_reverse.mp hz))
  have hw : w=b := by dsimp only [w]; omega
  have hCell24 : (w+1)%10+(1+(w+e)/10)=x := by
    have hh := congrArg (fun Y : List Nat => Y.headD 0) h24
    rw [hAlign24,padded_scan_cons] at hh
    simpa only [hXWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,e] using hh
  have hx : x≤3 := by omega
  have hLBit : exitCarry L.reverse 0≤1 := exit_bound L.reverse 0 (by decide)
    (fun z hz => hL z (List.mem_reverse.mp hz))
  have hXCell : (x+exitCarry L.reverse 0)/10=1 := by
    simpa only [hXWord,List.reverse_cons,exit_append,exitCarry] using hXReverse
  omega

#print axioms b537_late_zero_phase18_seven_impossible
end B537LateZeroSevenExclusion
end UniformCapLeftTailDynamics
