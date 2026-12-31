import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility
import P196.MovingWall.Norm
import P196.N76LiteralBridge.Adapter
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters

/-! Complete earlier-map obstructions for the original D/source10 predecessor.
Every reflected inlet and terminal border remains literal. Source and image
ports are independent. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open BackwardResidualCarryCompatibility
open PhaseThirtyNinePrefixFilters
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DElevenSourceTenEarlierObstructions

private theorem phase32_head_le_ten_scalar
    (x s u : Nat) (hx : x≤13) (hs : s≤1) (hu : u≤1)
    (hReverse : (x+s)/10=1) (hExcess : x=13 → s=0) :
    (x%10+(x+s)%10+1)%10+
      (3+(x%10+(x+s)%10+u)/10)≤10 := by
  have hxLower : 9≤x := by omega
  by_cases hThirteen : x=13
  · have hZero := hExcess hThirteen
    subst x
    subst s
    change (6+1)%10+(3+(6+u)/10)≤10
    omega
  · by_cases hSmall : x<10
    · have hNine : x=9 := by omega
      have hOne : s=1 := by omega
      subst x
      subst s
      change (9+1)%10+(3+(9+u)/10)≤10
      omega
    · have hxQuotient : x/10=1 := by omega
      have hImage : x%10+(x+s)%10≤5 := by omega
      have hQuotient : (x%10+(x+s)%10+u)/10=0 := by omega
      have hRemainder : (x%10+(x+s)%10+1)%10=
          x%10+(x+s)%10+1 := by omega
      omega

private theorem positive_low_one_image_bounds
    (x s : Nat) (hx : x≤12) (hs : s≤1)
    (hReverse : (x+s)/10=1) :
    (x+1)%10+(x+s)%10≤6 ∧
      (x≤10 → (x+1)%10+(x+s)%10≤2) := by
  have hxLower : 9≤x := by omega
  by_cases hNine : x=9
  · have hOne : s=1 := by omega
    subst x
    subst s
    constructor
    · decide
    · intro _; decide
  · have hQuotient : (x+1)/10=1 := by omega
    constructor
    · omega
    · intro hTen
      omega

private theorem small_image_padded_head_le_eight
    (g u p : Nat) (hg : g≤6) (hu : u≤1) (hSum : g+p≤8) :
    g%10+(p+(g+u)/10)≤8 := by
  have hQuotient : (g+u)/10=0 := by omega
  have hRemainder : g%10=g := by omega
  omega

theorem phase32_phase34_positive_ports_impossible
    (W V P : List Nat)
    (hW : bounded W) (hV : bounded V) (hP : bounded P)
    (hImage32 : bounded (aligned W 0 0))
    (hImage34 : bounded (aligned V 1 1))
    (hVNe : V≠[]) (hPNe : P≠[])
    (hState : Terminal16State (W++[10]) 3)
    (hWReverse : exitCarry W.reverse 0=1)
    (hVReverse : exitCarry V.reverse 1=1)
    (hPReverse : exitCarry P.reverse 1=1)
    (h32 : paddedScan (aligned W 0 0) 1 0
      (3+exitCarry (aligned W 0 0).reverse 0) 8=V++[16])
    (h34 : paddedScan (aligned V 1 1) 0 1
      (6+exitCarry (aligned V 1 1).reverse 1) 4=P++[10]) : False := by
  obtain ⟨x,A,hWWord⟩ : ∃ x A, W=x::A := by
    cases W with
    | nil => exact False.elim (Nat.zero_ne_one hWReverse)
    | cons x A => exact ⟨x,A,rfl⟩
  obtain ⟨y,B,hVWord⟩ : ∃ y B, V=y::B := by
    cases V with
    | nil => exact False.elim (hVNe rfl)
    | cons y B => exact ⟨y,B,rfl⟩
  obtain ⟨p,C,hPWord⟩ : ∃ p C, P=p::C := by
    cases P with
    | nil => exact False.elim (hPNe rfl)
    | cons p C => exact ⟨p,C,rfl⟩
  have hA : bounded A := fun a ha => hW a
    (by rw [hWWord]; exact List.mem_cons_of_mem x ha)
  let s := exitCarry A.reverse 0
  have hs : s≤1 := exit_bound A.reverse 0 (by decide)
    (fun a ha => hA a (List.mem_reverse.mp ha))
  have hSource : (x+s)/10=1 := by
    simpa only [hWWord,List.reverse_cons,exit_append,exitCarry,s] using hWReverse
  have hx : x≤13 := by
    have hh := (terminal16_head_bounds (W++[10]) 3 hState).2
    simpa only [hWWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hExcess : x=13 → s=0 := by
    intro hThirteen
    by_cases hZero : s=0
    · exact hZero
    · have hOne : exitCarry A.reverse 0=1 := by change s=1; omega
      have hMono : exitCarry A.reverse 0 ≤ exitCarry A.reverse 1 := by
        simpa only [N76LiteralBridge.norm_eq] using
          (MovingWall.norm_carry_mono 10 (by decide) A.reverse 0 1 (by decide))
      have hOneBit : exitCarry A.reverse 1≤1 :=
        exit_bound A.reverse 1 (by decide)
          (fun a ha => hA a (List.mem_reverse.mp ha))
      have hOneReverse : exitCarry A.reverse 1=1 := by omega
      have hTailBound : bounded (A++[10]) := by
        intro a ha
        rcases List.mem_append.mp ha with ha|ha
        · exact hA a ha
        · have heq : a=10 := List.mem_singleton.mp ha
          subst a
          decide
      have hTailReverse : exitCarry (A++[10]).reverse 1=1 :=
        (terminal_ten_reverse_one A).trans hOneReverse
      have hExcessState : Terminal16State ((3+10)::(A++[10])) 3 := by
        simpa only [hWWord,hThirteen,List.cons_append] using hState
      exact False.elim (terminal16_excess_reverse_impossible
        (A++[10]) 3 hExcessState hTailBound hTailReverse)
  let g := x%10+(x+s)%10
  let G := aligned A (x/10) 0
  have hForm : aligned W 0 0=g::G := by
    simp only [hWWord,aligned_cons,Nat.add_zero,g,G,s]
  have hG : bounded G := fun a ha => hImage32 a
    (by rw [hForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hCell32 : (g+1)%10+(3+(g+u)/10)=y := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h32
    rw [hForm,padded_scan_cons] at hh
    simpa only [hVWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,u] using hh
  have hy : y≤10 := by
    have hh := phase32_head_le_ten_scalar x s u hx hs hu hSource hExcess
    change (g+1)%10+(3+(g+u)/10)≤10 at hh
    exact Eq.mp (congrArg (fun n : Nat => n≤10) hCell32) hh
  have hB : bounded B := fun a ha => hV a
    (by rw [hVWord]; exact List.mem_cons_of_mem y ha)
  let t := exitCarry B.reverse 1
  have ht : t≤1 := exit_bound B.reverse 1 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  have hVSource : (y+t)/10=1 := by
    simpa only [hVWord,List.reverse_cons,exit_append,exitCarry,t] using hVReverse
  let f := (y+1)%10+(y+t)%10
  let F := aligned B ((y+1)/10) 1
  have hf : f≤2 :=
    (positive_low_one_image_bounds y t (Nat.le_trans hy (by decide)) ht hVSource).2 hy
  have hForm34 : aligned V 1 1=f::F := by
    simp only [hVWord,aligned_cons,f,F,t]
  have hF : bounded F := fun a ha => hImage34 a
    (by rw [hForm34]; exact List.mem_cons_of_mem f ha)
  let v := exitCarry F.reverse 1
  have hv : v≤1 := exit_bound F.reverse 1 (by decide)
    (fun a ha => hF a (List.mem_reverse.mp ha))
  have hCell34 : f%10+(6+(f+v)/10)=p := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h34
    rw [hForm34,padded_scan_cons] at hh
    simpa only [hPWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,v,Nat.add_zero] using hh
  have hp : p≤8 := by
    have hh := small_image_padded_head_le_eight f v 6
      (Nat.le_trans hf (by decide)) hv (by omega)
    exact Eq.mp (congrArg (fun n : Nat => n≤8) hCell34) hh
  have hC : bounded C := fun a ha => hP a
    (by rw [hPWord]; exact List.mem_cons_of_mem p ha)
  have hCBit : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun a ha => hC a (List.mem_reverse.mp ha))
  have hPSource : (p+exitCarry C.reverse 1)/10=1 := by
    simpa only [hPWord,List.reverse_cons,exit_append,exitCarry] using hPReverse
  have hpLower : 9≤p := by omega
  exact (Nat.not_succ_le_self 8) (Nat.le_trans hpLower hp)

theorem phase38_phase40_pad_two_positive_ports_impossible
    (G S T : List Nat) (nu : Nat)
    (hS : bounded S) (hT : bounded T)
    (hImage : bounded (aligned S 1 1))
    (hSNe : S≠[]) (hTNe : T≠[]) (hNu : nu≤1)
    (hSReverse : exitCarry S.reverse 1=1)
    (hTReverse : exitCarry T.reverse 1=1)
    (h38 : phase38Scan G 0 (2+nu)=S)
    (h40 : paddedScan (aligned S 1 1) 0 1
      (2+exitCarry (aligned S 1 1).reverse 1) 4=T++[10]) : False := by
  have hScanUpper : (phase38Scan G 0 (2+nu)).headD 0≤12 := by
    cases G with
    | nil =>
      change (8+0)+(2+nu)≤12
      omega
    | cons g A =>
      have hm : g%10<10 := Nat.mod_lt g (by decide)
      simp only [phase38_scan_cons,Nat.add_zero,List.headD_cons]
      omega
  have hSUpper : S.headD 0≤12 :=
    Eq.mp (congrArg (fun L : List Nat => L.headD 0≤12) h38) hScanUpper
  obtain ⟨x,A,hSWord⟩ : ∃ x A, S=x::A := by
    cases S with
    | nil => exact False.elim (hSNe rfl)
    | cons x A => exact ⟨x,A,rfl⟩
  obtain ⟨y,B,hTWord⟩ : ∃ y B, T=y::B := by
    cases T with
    | nil => exact False.elim (hTNe rfl)
    | cons y B => exact ⟨y,B,rfl⟩
  have hx : x≤12 := by simpa only [hSWord,List.headD_cons] using hSUpper
  have hA : bounded A := fun a ha => hS a
    (by rw [hSWord]; exact List.mem_cons_of_mem x ha)
  let s := exitCarry A.reverse 1
  have hs : s≤1 := exit_bound A.reverse 1 (by decide)
    (fun a ha => hA a (List.mem_reverse.mp ha))
  have hSource : (x+s)/10=1 := by
    simpa only [hSWord,List.reverse_cons,exit_append,exitCarry,s] using hSReverse
  let g := (x+1)%10+(x+s)%10
  let A' := aligned A ((x+1)/10) 1
  have hg : g≤6 := (positive_low_one_image_bounds x s hx hs hSource).1
  have hForm : aligned S 1 1=g::A' := by
    simp only [hSWord,aligned_cons,g,A',s]
  have hA' : bounded A' := fun a ha => hImage a
    (by rw [hForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry A'.reverse 1
  have hu : u≤1 := exit_bound A'.reverse 1 (by decide)
    (fun a ha => hA' a (List.mem_reverse.mp ha))
  have hCell : g%10+(2+(g+u)/10)=y := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h40
    rw [hForm,padded_scan_cons] at hh
    simpa only [hTWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,u,Nat.add_zero] using hh
  have hy : y≤8 := by
    have hh := small_image_padded_head_le_eight g u 2 hg hu (by omega)
    exact Eq.mp (congrArg (fun n : Nat => n≤8) hCell) hh
  have hB : bounded B := fun a ha => hT a
    (by rw [hTWord]; exact List.mem_cons_of_mem y ha)
  have hBBit : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  have hTarget : (y+exitCarry B.reverse 1)/10=1 := by
    simpa only [hTWord,List.reverse_cons,exit_append,exitCarry] using hTReverse
  have hyLower : 9≤y := by omega
  exact (Nat.not_succ_le_self 8) (Nat.le_trans hyLower hy)

end B581DElevenSourceTenEarlierObstructions
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DElevenSourceTenEarlierObstructions.phase32_phase34_positive_ports_impossible
#print axioms UniformCapLeftTailDynamics.B581DElevenSourceTenEarlierObstructions.phase38_phase40_pad_two_positive_ports_impossible
