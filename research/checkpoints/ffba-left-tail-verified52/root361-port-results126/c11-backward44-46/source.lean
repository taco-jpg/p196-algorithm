import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightFiftyOriginalElevenPositiveCoupling

/-! The actual phase45 predecessor of the positive C11 coupling.
The complete earlier carrier and both original44/46 traces are retained.
All carries belong to the same canonical words. Source-only pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyNinePrefixFilters PhaseTwentySevenTenFiveDeficit
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseFortyOneFortyFiveComplete PhaseFortySixFiftyComplete
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenEvenOpening
open PhaseFortyEightFiftyOriginalElevenPositiveCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortySixOriginalElevenPositivePredecessor

abbrev PositiveC11Earlier46Row (v b u beta : Nat) : Prop :=
  (v=10 ∧ b=13 ∧ u=6 ∧ beta=0) ∨
  (v=15 ∧ b=13 ∧ u=8 ∧ beta=1) ∨
  (v=12 ∧ b=13 ∧ u=2 ∧ beta=1) ∨
  (v=12 ∧ b=13 ∧ u=7 ∧ beta=0) ∨
  (v=10 ∧ b=17 ∧ u=11 ∧ beta=1) ∨
  (v=10 ∧ b=17 ∧ u=16 ∧ beta=0) ∨
  (v=12 ∧ b=17 ∧ u=12 ∧ beta=1) ∨
  (v=12 ∧ b=17 ∧ u=17 ∧ beta=0)

private theorem reverse_bit (U : List Nat) (i : Nat)
    (hU : bounded U) (hi : i≤1) : exitCarry U.reverse i≤1 :=
  exit_bound U.reverse i hi (fun x hx => hU x (List.mem_reverse.mp hx))

private theorem deficit_six_state_ten (U : List Nat)
    (hstate : Terminal16State (5::U) 6) : Terminal16State U 10 := by
  obtain ⟨F,i,p,hF,hi,hs,hm⟩ := hstate
  have hmap : phase38Scan F i p=(6-1)::(U++[16]) := by
    simpa only [List.cons_append,Nat.reduceSub] using hm.symm
  have hne : U++[16]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨A,_,hA,_,_,hAr,hcut⟩ :=
    scan_deficit_one_step F (U++[16]) i p 6 hF hi hne (by decide) hs hmap
  exact ⟨A,1,9,hA,by decide,by omega,hcut⟩

private theorem phase46_source_first
    (b c q : Nat) (hb : b≤18) (hc : c≤1) (hq : q≤1)
    (hport : (b+c)/10=1)
    (hout : (b%10+(b+c)%10+1)%10+
      (1+(b%10+(b+c)%10+q)/10)=8) :
    (b=13 ∧ c=0) ∨ (b=17 ∧ c=1) := by
  have hbc : b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨
      b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  have hcc : c=0 ∨ c=1 := by omega
  have hqc : q=0 ∨ q=1 := by omega
  rcases hbc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hcc with rfl|rfl <;> rcases hqc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at * <;> omega

private theorem phase46_source_second
    (b c u beta eta q v : Nat)
    (hfirst : (b=13 ∧ c=0) ∨ (b=17 ∧ c=1))
    (hu : u≤18) (hbeta : beta≤1) (heta : eta≤1)
    (hport : (u+beta)/10=c)
    (hlo : b-10≤u+1) (hhi : u≤b)
    (hqr : q=((u+1)%10+(u+beta)%10+eta)/10)
    (hout : ((u+1)%10+(u+beta)%10+
        (b%10+(b+c)%10+1)/10)%10+
      (b%10+(b+c)%10+q)%10=v)
    (hv : v=10 ∨ v=12 ∨ v=15)
    (hbad : ¬(v=15 ∧ b=13 ∧ (u=4 ∨ u=9))) :
    PositiveC11Earlier46Row v b u beta := by
  rw [hqr] at hout
  have hbc : beta=0 ∨ beta=1 := by omega
  have hec : eta=0 ∨ eta=1 := by omega
  rcases hfirst with h13|h17
  · rcases h13 with ⟨rfl,rfl⟩
    have huc : u=2 ∨ u=3 ∨ u=4 ∨ u=5 ∨ u=6 ∨ u=7 ∨ u=8 ∨ u=9 := by
      omega
    rcases huc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hbc with rfl|rfl <;> rcases hec with rfl|rfl <;>
      simp only [PositiveC11Earlier46Row,Nat.reduceAdd,Nat.reduceSub,
        Nat.reduceDiv,Nat.reduceMod] at * <;> omega
  · rcases h17 with ⟨rfl,rfl⟩
    have huc : u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨
        u=14 ∨ u=15 ∨ u=16 ∨ u=17 := by omega
    rcases huc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hbc with rfl|rfl <;> rcases hec with rfl|rfl <;>
      simp only [PositiveC11Earlier46Row,Nat.reduceAdd,Nat.reduceSub,
        Nat.reduceDiv,Nat.reduceMod] at * <;> omega

private theorem four_nine_predecessor_impossible
    (u : Nat) (T V : List Nat) (hu : u=4 ∨ u=9)
    (hTr : exitCarry T.reverse 1=0)
    (hJr : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned T ((u+1)/10) 1).reverse 1=0)
    (hstate : Terminal16State ((u::T)++[16,16]) 3)
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T ((u+1)/10) 1)
      0 1 9 4=9::V) : False := by
  have hTne : T≠[] := by
    intro ht
    have hh : (1:Nat)=0 := by simpa only [ht,List.reverse_nil,exitCarry] using hTr
    omega
  obtain ⟨t,N,hTword⟩ := List.exists_cons_of_ne_nil hTne
  let r := exitCarry N.reverse 1
  let l := (u+1)/10
  let g := (t+l)%10+(t+r)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned N ((t+l)/10) 1
  have hJword :
      N152CarrySeparation.NeutralRunInverse.aligned T ((u+1)/10) 1=g::G := by
    simp only [hTword,aligned_cons,g,G,r,l]
  have hPort : (t+r)/10=0 := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry,r] using hTr
  have hImagePort : (g+exitCarry G.reverse 1)/10=0 := by
    simpa only [hJword,List.reverse_cons,exit_append,exitCarry] using hJr
  have hSmall : g<10 := by omega
  have hHead : g%10+9=9 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hmap
    simpa only [hJword,padded_scan_cons,Nat.add_zero,List.headD_cons] using hh
  have hgZero : g=0 := by
    rw [Nat.mod_eq_of_lt hSmall] at hHead
    omega
  have hsum : t+r<10 := by omega
  have hScalar : (t+l)%10+(t+r)=0 := by
    simpa only [g,Nat.mod_eq_of_lt hsum] using hgZero
  have htZero : t=0 := by omega
  have hrZero : r=0 := by omega
  have huFour : u=4 := by
    rcases hu with h4|h9
    · exact h4
    · have hl : l=1 := by simp only [l,h9,Nat.reduceAdd,Nat.reduceDiv]
      have hf : (1:Nat)=0 := by
        simpa only [htZero,hrZero,hl,Nat.reduceAdd,Nat.reduceMod] using hScalar
      omega
  have hStateT : Terminal16State (T++[16,16]) 1 :=
    terminal16_normal_step (T++[16,16]) 3 4
      (by simpa only [huFour,List.cons_append] using hstate) (by decide) (by decide)
  have hStateZero : Terminal16State ((1-1)::(N++[16,16])) 1 := by
    simpa only [hTword,htZero,List.cons_append,Nat.reduceSub] using hStateT
  have hNr : exitCarry (N++[16,16]).reverse 1=0 := by
    have hh : exitCarry N.reverse 1=0 := hrZero
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using hh
  exact terminal16_deficit_reverse_zero_impossible (N++[16,16]) 1
    (by decide) hStateZero hNr

structure SeventeenElevenPositivePhase46Data
    (Q : Nat → List Nat) (C D E F K R A B X S W : List Nat)
    (v a : Nat) (V P : List Nat) (b u : Nat) (T : List Nat) : Prop where
  earlier : SeventeenElevenPositiveCouplingData Q C D E F K R A B X S W v a V
  history44 : FortyOneFortyFiveTrace Q
  history46 : FortySixFiftyTrace Q
  word45 : Q 45=8::9::5::P
  canonical45 : P=(Q 45).drop 3
  bounded45 : bounded P
  reverse45 : exitCarry P.reverse 1=1
  forward45 : exitCarry P 0=1
  state45 : Terminal16State (P++[16,16]) 10
  word46 : Q 46=(18::11::N152CarrySeparation.NeutralRunInverse.aligned P 0 1)++[14]
  image46_bounded : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 0 1)
  full46 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned P 0 1)
    1 1 (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 0 1).reverse 1)
    4=8::W
  predecessor45 : P=b::u::T
  canonical_predecessor45 : T=(Q 45).drop 5
  bounded_predecessor45 : bounded T
  first_reverse : (b=13 ∧ exitCarry (u::T).reverse 1=0) ∨
    (b=17 ∧ exitCarry (u::T).reverse 1=1)
  forward_predecessor45 : exitCarry T ((u+1)/10)=1
  state_after_first : Terminal16State ((u::T)++[16,16]) (b-10)
  image_predecessor45_bounded :
    bounded (N152CarrySeparation.NeutralRunInverse.aligned T ((u+1)/10) 1)
  rows : PositiveC11Earlier46Row v b u (exitCarry T.reverse 1)
  residual46 : paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned T ((u+1)/10) 1)
    (((u+1)%10+(u+exitCarry T.reverse 1)%10+
      (b%10+(b+exitCarry (u::T).reverse 1)%10+1)/10)/10) 1
    (((u+1)%10+(u+exitCarry T.reverse 1)%10+
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T ((u+1)/10) 1).reverse 1)%10)
    4=a::V

theorem original_c11_positive_phase46_predecessor
    (Q : Nat → List Nat) (C D E F K R A B X S W : List Nat)
    (v a : Nat) (V : List Nat)
    (h : SeventeenElevenPositiveCouplingData Q C D E F K R A B X S W v a V) :
    ∃ (P : List Nat) (b u : Nat) (T : List Nat),
      SeventeenElevenPositivePhase46Data Q C D E F K R A B X S W v a V P b u T := by
  have hReturn : ReturningLeftCap 0 Q :=
    h.earlier.earlier.earlier.earlier.earlier.earlier.returning
  have hHistory := returning_phase46_fifty_complete Q hReturn
  have hHistory44 : FortyOneFortyFiveTrace Q := hHistory.2.2.2.1
  have hHistory46 : FortySixFiftyTrace Q := hHistory.2.2.2.2
  obtain ⟨w,q0,n,r0,y,e,k,P,G0,K0,D0,R0,h45,h46,h47,h48,h49,
    hP,hG0,hK0,hD0,hR0,hPne,hGne,hKne,hDne,hRne,
    hqDef,hrDef,heDef,hqBit,hrBit,heBit,hPf,hKf,hRf,hGdef,hDdef,
    h46R,h48R,hGP,hKP,hDK,hRK,hOpeningRows⟩ := h.even_opening
  have hw : w=5 := by
    have hh := congrArg (fun L : List Nat => L.tail.tail.headD 0) h45
    simp only [List.tail_cons,List.headD_cons] at hh
    have hf := h.opening.1
    omega
  have h47Eq : 16::n::K0=16::11::8::W := h47.symm.trans h.word47
  have hn : n=11 := (List.cons.inj (List.cons.inj h47Eq).2).1
  have hKword : K0=8::W := (List.cons.inj (List.cons.inj h47Eq).2).2
  have hqOne : q0=1 := by
    unfold SevenEvenOpeningRows at hOpeningRows
    omega
  have hPr : exitCarry P.reverse 1=1 := hqDef.symm.trans hqOne
  have h45Word : Q 45=8::9::5::P := by simpa only [hw] using h45
  have h46Word :
      Q 46=(18::11::N152CarrySeparation.NeutralRunInverse.aligned P 0 1)++[14] := by
    simpa only [hn,hGdef] using h46
  have hPcanonical : P=(Q 45).drop 3 := by rw [h45Word]; rfl
  have hG0r : exitCarry G0.reverse 1≤1 := reverse_bit G0 1 hG0 (by decide)
  have h11d : (11+exitCarry G0.reverse 1)/10=1 := by omega
  have h11m : (11+exitCarry G0.reverse 1)%10=1+exitCarry G0.reverse 1 := by omega
  have hR46 : 11::8::W=sevenPhase46Residual (11::G0) 1 0 := by
    simpa only [hn,hKword] using h46R
  change 11::8::W=paddedScan (11::G0) 1 1
    (8+exitCarry (11::G0).reverse 1) 4 at hR46
  simp only [List.reverse_cons,exit_append,exitCarry,h11d,h11m,
    padded_scan_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hR46
  have hCutG0 : paddedScan G0 1 1 (1+exitCarry G0.reverse 1) 4=8::W :=
    (List.cons.inj hR46).2.symm
  let G := N152CarrySeparation.NeutralRunInverse.aligned P 0 1
  have hG : bounded G := by simpa only [hGdef,G] using hG0
  have hCut : paddedScan G 1 1 (1+exitCarry G.reverse 1) 4=8::W := by
    simpa only [hGdef,G] using hCutG0
  have hPW : P.length=W.length := by
    have hl := hKP
    simp only [hKword,List.length_cons] at hl
    omega
  have hPtwo : 2≤P.length := by
    have hl := hPW
    rw [h.predecessor] at hl
    simp only [List.length_cons] at hl
    omega
  obtain ⟨_,U44,h42b,h43b,h44b,h45b,h41f,h42Word,h42map,
    h43f,h43r,h44Word,h44map,h45Even,h45U,hU44,hU44ne,hU44r,h45r,h46U⟩ := hHistory44
  have hFull44 : paddedScan (Q 44) 1 0
      (4+exitCarry (Q 44).reverse 0) 8=Q 45++[16] := h44map
  have hState45 : Terminal16State (Q 45++[16,16]) 5 := by
    have hh := padded_terminal16_state (Q 44) (Q 45++[16])
      1 0 (4+exitCarry (Q 44).reverse 0) 8 5 h44b
      (by decide) (by decide) (by decide) (by omega) hFull44.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
      using hh
  have hState8 : Terminal16State (8::9::5::(P++[16,16])) 5 := by
    simpa only [h45Word,List.cons_append] using hState45
  have hState9 : Terminal16State (9::5::(P++[16,16])) 3 :=
    terminal16_normal_step (9::5::(P++[16,16])) 5 8 hState8 (by decide) (by decide)
  have hState5 : Terminal16State (5::(P++[16,16])) 6 :=
    terminal16_normal_step (5::(P++[16,16])) 3 9 hState9 (by decide) (by decide)
  have hStateP : Terminal16State (P++[16,16]) 10 :=
    deficit_six_state_ten (P++[16,16]) hState5
  obtain ⟨b,U,hPword⟩ := List.exists_cons_of_ne_nil hPne
  have hb : b≤18 := hP b (by rw [hPword]; exact List.mem_cons_self)
  have hU : bounded U := by
    intro x hx
    apply hP x
    rw [hPword]
    exact List.mem_cons_of_mem b hx
  let c := exitCarry U.reverse 1
  have hc : c≤1 := reverse_bit U 1 hU (by decide)
  have hPort : (b+c)/10=1 := by
    simpa only [hPword,List.reverse_cons,exit_append,exitCarry,c] using hPr
  let g := b%10+(b+c)%10
  let J := N152CarrySeparation.NeutralRunInverse.aligned U (b/10) 1
  have hGword : G=g::J := by
    simp only [G,hPword,aligned_cons,Nat.add_zero,g,c,J]
  have hJ : bounded J := by
    intro x hx
    apply hG x
    rw [hGword]
    exact List.mem_cons_of_mem g hx
  let q := exitCarry J.reverse 1
  have hq : q≤1 := reverse_bit J 1 hJ (by decide)
  have hFirstHead : (g+1)%10+(1+(g+q)/10)=8 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCut
    simpa only [hGword,List.reverse_cons,exit_append,exitCarry,
      padded_scan_cons,List.headD_cons,q] using hh
  have hFirst := phase46_source_first b c q hb hc hq hPort
    (by simpa only [g] using hFirstHead)
  have hbDiv : b/10=1 := by
    rcases hFirst with h13|h17
    · rw [h13.1]; decide
    · rw [h17.1]; decide
  have hbNormal : 10≤b ∧ b≤19 := by omega
  have hStateU : Terminal16State (U++[16,16]) (b-10) :=
    terminal16_normal_step (U++[16,16]) 10 b
      (by simpa only [hPword,List.cons_append] using hStateP)
      hbNormal.1 hbNormal.2
  have hUne : U≠[] := by
    intro hu
    have hl := hPtwo
    simp only [hPword,hu,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨u,T,hUword⟩ := List.exists_cons_of_ne_nil hUne
  have hu : u≤18 := hU u (by rw [hUword]; exact List.mem_cons_self)
  have hT : bounded T := by
    intro x hx
    apply hU x
    rw [hUword]
    exact List.mem_cons_of_mem u hx
  let beta := exitCarry T.reverse 1
  have hBeta : beta≤1 := reverse_bit T 1 hT (by decide)
  have hPortU : (u+beta)/10=c := by
    have hh : exitCarry U.reverse 1=c := rfl
    simpa only [hUword,List.reverse_cons,exit_append,exitCarry,beta] using hh
  have hBoundsU := terminal16_head_bounds (U++[16,16]) (b-10) hStateU
  have huLow : b-10≤u+1 := by
    simpa only [hUword,List.cons_append,List.headD_cons] using hBoundsU.1
  have huHigh : u≤b := by
    have hh := hBoundsU.2
    simp only [hUword,List.cons_append,List.headD_cons] at hh
    omega
  let g2 := (u+1)%10+(u+beta)%10
  let M := N152CarrySeparation.NeutralRunInverse.aligned T ((u+1)/10) 1
  have hJword : J=g2::M := by
    simp only [J,hUword,aligned_cons,hbDiv,g2,beta,M]
  have hM : bounded M := by
    intro x hx
    apply hJ x
    rw [hJword]
    exact List.mem_cons_of_mem g2 hx
  let eta := exitCarry M.reverse 1
  have hEta : eta≤1 := reverse_bit M 1 hM (by decide)
  have hQr : q=(g2+eta)/10 := by
    simp only [q,hJword,List.reverse_cons,exit_append,exitCarry,eta]
  have hAfterFirst : paddedScan J ((g+1)/10) 1 ((g+q)%10) 4=W := by
    have hh := congrArg List.tail hCut
    simpa only [hGword,padded_scan_cons,List.tail_cons,q] using hh
  have hVHead : (g2+(g+1)/10)%10+(g+q)%10=v := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hAfterFirst
    simpa only [hJword,padded_scan_cons,h.predecessor,List.headD_cons] using hh
  have hAfterTwo : paddedScan M ((g2+(g+1)/10)/10) 1
      ((g2+eta)%10) 4=a::V := by
    have hh := congrArg List.tail hAfterFirst
    simpa only [hJword,padded_scan_cons,h.predecessor,List.tail_cons,eta] using hh
  have hv : v=10 ∨ v=12 ∨ v=15 := by
    have hh := h.rows
    unfold PositiveElevenRow at hh
    omega
  have hBad : ¬(v=15 ∧ b=13 ∧ (u=4 ∨ u=9)) := by
    intro hh
    have hcZero : c=0 := by omega
    have hgSix : g=6 := by simp only [g,hh.2.1,hcZero,Nat.reduceMod,Nat.reduceAdd]
    have hPorts : beta=0 ∧ eta=0 := by
      have hvEq := hVHead
      rw [hgSix,hh.1] at hvEq
      have hqEq := hQr
      have hbc : beta=0 ∨ beta=1 := by omega
      have hec : eta=0 ∨ eta=1 := by omega
      rcases hh.2.2 with rfl|rfl <;>
        rcases hbc with rfl|rfl <;> rcases hec with rfl|rfl <;>
        simp only [g2,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hvEq hqEq ⊢ <;>
        omega
    have haNine : a=9 := by
      have hRows := h.rows
      unfold PositiveElevenRow at hRows
      omega
    have hgNine : g2=9 := by
      rcases hh.2.2 with hu4|hu9
      · simp only [g2,hu4,hPorts.1,Nat.reduceAdd,Nat.reduceMod]
      · simp only [g2,hu9,hPorts.1,Nat.reduceAdd,Nat.reduceMod]
    have hStateU3 : Terminal16State ((u::T)++[16,16]) 3 := by
      simpa only [hUword,hh.2.1,Nat.reduceSub] using hStateU
    have hMapBad : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T ((u+1)/10) 1)
        0 1 9 4=9::V := by
      simpa only [M,hgNine,hgSix,hPorts.2,haNine,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hAfterTwo
    exact four_nine_predecessor_impossible u T V hh.2.2 hPorts.1 hPorts.2
      hStateU3 hMapBad
  have hRows := phase46_source_second b c u beta eta q v
    hFirst hu hBeta hEta hPortU huLow huHigh
    (by simpa only [g2] using hQr)
    (by simpa only [g,g2] using hVHead) hv hBad
  have hPtwoWord : P=b::u::T := by simpa only [hUword] using hPword
  have hCanonicalT : T=(Q 45).drop 5 := by rw [h45Word,hPtwoWord]; rfl
  have hForwardT : exitCarry T ((u+1)/10)=1 := by
    simpa only [hPword,hUword,exitCarry,Nat.add_zero,hbDiv] using hPf
  have hReverseU : exitCarry (u::T).reverse 1=c := by
    simpa only [hUword] using (show exitCarry U.reverse 1=c from rfl)
  refine ⟨P,b,u,T,
    { earlier := h
      history44 := hHistory44
      history46 := hHistory46
      word45 := h45Word
      canonical45 := hPcanonical
      bounded45 := hP
      reverse45 := hPr
      forward45 := hPf
      state45 := hStateP
      word46 := h46Word
      image46_bounded := hG
      full46 := hCut
      predecessor45 := hPtwoWord
      canonical_predecessor45 := hCanonicalT
      bounded_predecessor45 := hT
      first_reverse := by simpa only [hReverseU] using hFirst
      forward_predecessor45 := hForwardT
      state_after_first := by simpa only [hUword] using hStateU
      image_predecessor45_bounded := hM
      rows := hRows
      residual46 := ?_ }⟩
  simpa only [g,g2,beta,eta,M,hReverseU] using hAfterTwo

theorem original_c11_positive_fifteen_phase45_thirteen_eight
    (Q : Nat → List Nat) (C D E F K R A B X S W : List Nat)
    (v a : Nat) (V : List Nat)
    (h : SeventeenElevenPositiveCouplingData Q C D E F K R A B X S W v a V)
    (hv : v=15) :
    ∃ (P T : List Nat),
      SeventeenElevenPositivePhase46Data Q C D E F K R A B X S W v a V P 13 8 T ∧
      exitCarry T.reverse 1=1 ∧ Terminal16State (T++[16,16]) 5 := by
  obtain ⟨P,b,u,T,hNew⟩ :=
    original_c11_positive_phase46_predecessor Q C D E F K R A B X S W v a V h
  have hRows := hNew.rows
  unfold PositiveC11Earlier46Row at hRows
  have hb : b=13 := by omega
  have hu : u=8 := by omega
  have hr : exitCarry T.reverse 1=1 := by omega
  have hNew13 :
      SeventeenElevenPositivePhase46Data Q C D E F K R A B X S W v a V P 13 8 T := by
    simpa only [hb,hu] using hNew
  have hState : Terminal16State (8::(T++[16,16])) 3 := by
    simpa only [List.cons_append,Nat.reduceSub] using hNew13.state_after_first
  have hTail : Terminal16State (T++[16,16]) 5 :=
    terminal16_normal_step (T++[16,16]) 3 8 hState (by decide) (by decide)
  exact ⟨P,T,hNew13,hr,hTail⟩

#print axioms original_c11_positive_phase46_predecessor
#print axioms original_c11_positive_fifteen_phase45_thirteen_eight
end PhaseFortySixOriginalElevenPositivePredecessor
end UniformCapLeftTailDynamics
