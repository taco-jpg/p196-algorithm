import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightOneNineReverseZeroObstruction

/-! Complete padded maps embedded in the existing terminal16 state.
The normal-cell interface retains the actual source, aligned image,
reflected inlet, and complete output tail. No finite word table is used.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyEightZeroScanReverseObstruction
open PhaseTwentySevenTenFiveDeficit
open PhaseThirtyEightOneNineReverseZeroObstruction
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixteenTwentyPaddedTerminalStates

theorem phase38_padded_two_tail_embedding
    (G : List Nat) (i j p t : Nat) :
    bounded G → i≤1 → j≤1 → t≤8 →
    phase38Scan (G++[10*j+t,8]) i p =
      paddedScan G i j p t ++ [8+j+t,16] := by
  induction G generalizing i p with
  | nil =>
    intro hG hi hj ht
    have hm : (10*j+t+i)%10=t+i := by omega
    have hd : (10*j+t+i)/10=j := by omega
    have hm0 : (10*j+t)%10=t := by omega
    have hm8 : (8+j)%10=8+j := by omega
    have hd8 : (8+j)/10=0 := by omega
    change phase38Scan [10*j+t,8] i p=[t+i+p,8+j+t,16]
    simp only [phase38_scan_cons,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exitCarry,Nat.reduceAdd,Nat.reduceDiv,
      Nat.add_zero,Nat.zero_add,hm,hd,hm0,hm8,hd8,
      phase38Scan,digits,List.zipWith_cons_cons,List.zipWith_nil_left]
  | cons g G ih =>
    intro hAll hi hj ht
    have hg : g≤18 := hAll g List.mem_cons_self
    have hG : bounded G := fun x hx => hAll x (List.mem_cons_of_mem g hx)
    have hiNext : (g+i)/10≤1 := by omega
    have hjTail : (10*j+t)/10=j := by omega
    have hReverse :
        exitCarry (G++[10*j+t,8]).reverse 0=exitCarry G.reverse j := by
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,hjTail]
    have hTail := ih ((g+i)/10) ((g+exitCarry G.reverse j)%10)
      hG hiNext hj ht
    simpa only [List.cons_append,phase38_scan_cons,padded_scan_cons,hReverse]
      using congrArg (fun X : List Nat => ((g+i)%10+p)::X) hTail

theorem padded_terminal16_state
    (G X : List Nat) (i j p t b : Nat)
    (hG : bounded G) (hi : i≤1) (hj : j≤1) (ht : t≤8)
    (hstate : p+i=b+exitCarry G.reverse j)
    (hmap : X=paddedScan G i j p t) :
    Terminal16State (X++[8+j+t]) b := by
  have hTail : 10*j+t≤18 := by omega
  have hSource : bounded (G++[10*j+t,8]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hG x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · exact hTail
      · decide
  have hjTail : (10*j+t)/10=j := by omega
  have hReverse :
      exitCarry (G++[10*j+t,8]).reverse 0=exitCarry G.reverse j := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,hjTail]
  refine ⟨G++[10*j+t,8],i,p,hSource,hi,?_,?_⟩
  · simpa only [hReverse] using hstate
  · have hemb := phase38_padded_two_tail_embedding G i j p t hG hi hj ht
    simpa only [List.append_assoc,List.cons_append,List.nil_append,←hmap]
      using hemb.symm

private theorem terminal16_pad_nonempty (U : List Nat) : U++[16]≠[] := by
  intro hz
  have hl := congrArg List.length hz
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  omega

theorem terminal16_deficit_reverse_zero_impossible
    (U : List Nat) (b : Nat) (hb : 0<b)
    (hstate : Terminal16State ((b-1)::U) b)
    (hUr : exitCarry U.reverse 1=0) : False := by
  obtain ⟨F,i,p,hF,hi,hs,hm⟩ := hstate
  have hmap : phase38Scan F i p=(b-1)::(U++[16]) := by
    simpa only [List.cons_append] using hm.symm
  obtain ⟨A,_,hA,_,_,hAr,hcut⟩ :=
    scan_deficit_one_step F (U++[16]) i p b hF hi
      (terminal16_pad_nonempty U) hb hs hmap
  exact phase38_one_nine_terminal_sixteen_reverse_zero_impossible A U
    hA hAr hUr hcut

theorem terminal16_excess_low_step
    (U : List Nat) (b y : Nat) (hy0 : 1≤y) (hy8 : y≤8)
    (hstate : Terminal16State ((b+10)::y::U) b) :
    Terminal16State U (y+1) := by
  obtain ⟨F,i,p,hF,hi,hs,hm⟩ := hstate
  have hmap : phase38Scan F i p=(b+10)::((y::U)++[16]) := by
    simpa only [List.cons_append] using hm.symm
  obtain ⟨G,hG,hGr,hGmap⟩ :=
    o17_scan_excess_ten_step F ((y::U)++[16]) i p b hF hi
      (terminal16_pad_nonempty (y::U)) hs hmap
  have hGne : G≠[] := by
    intro hn
    have hl := congrArg List.length hGmap
    simp only [hn,phase38Scan,digits,exitCarry,List.reverse_nil,List.nil_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,List.length_cons,
      List.length_nil,List.length_append] at hl
    omega
  obtain ⟨g,A,hshape⟩ : ∃ g A, G=g::A := by
    cases G with
    | nil => exact False.elim (hGne rfl)
    | cons g A => exact ⟨g,A,rfl⟩
  have hg : g≤18 := hG g (by rw [hshape]; exact List.mem_cons_self)
  have hA : bounded A := fun x hx => hG x
    (by rw [hshape]; exact List.mem_cons_of_mem g hx)
  have hr : exitCarry A.reverse 0≤1 :=
    exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
  have hReverse : (g+exitCarry A.reverse 0)/10=1 := by
    simpa only [hshape,List.reverse_cons,exit_append,exitCarry] using hGr
  have hCut :
      ((g+0)%10+0)::phase38Scan A ((g+0)/10)
        ((g+exitCarry A.reverse 0)%10)=y::(U++[16]) := by
    simpa only [hshape,phase38_scan_cons,List.cons_append] using hGmap.symm
  have hHead := (List.cons.inj hCut).1
  have hTail := (List.cons.inj hCut).2
  have hgval : g=y+10 := by omega
  have hiNext : (g+0)/10=1 := by omega
  have hpNext : (g+exitCarry A.reverse 0)%10=y+exitCarry A.reverse 0 := by omega
  refine ⟨A,1,y+exitCarry A.reverse 0,hA,by decide,by omega,?_⟩
  simpa only [hiNext,hpNext] using hTail.symm

structure AlignedPaddedState (X Y : List Nat) (l h j b t r : Nat) : Prop where
  source_bounded : bounded X
  image_bounded : bounded (N152CarrySeparation.NeutralRunInverse.aligned X l h)
  low_bit : l≤1
  high_bit : h≤1
  reflected_bit : j≤1
  source_reverse : exitCarry X.reverse h=r
  source_reverse_bit : r≤1
  scan : ∃ i p, i≤1 ∧
    p+i=b+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X l h) i j p t=Y

private theorem normal_aligned_cell
    (x l s r g u i p b d : Nat)
    (hx : x≤18) (hl : l≤1) (hs : s≤1) (hr : r≤1)
    (hg : g≤18) (hu : u≤1) (hi : i≤1)
    (hrdef : (x+s)/10=r)
    (hgdef : g=(x+l)%10+(x+s)%10)
    (hstate : p+i=b+(g+u)/10)
    (hhead : (g+i)%10+p=b+d) (hd0 : 1≤d) (hd8 : d≤8) :
    (g+i)/10=(g+u)/10 ∧ (x+l)/10=r ∧
    2*x+l+s=d+9*((g+u)/10)+20*r ∧
    (g+u)%10=d-(g+u)/10+u := by
  have _ := hr
  have hgf : (g+i)/10≤1 := by omega
  have hgr : (g+u)/10≤1 := by omega
  have hxf : (x+l)/10≤1 := by omega
  have hsame : (g+i)/10=(g+u)/10 := by omega
  have hgval : g=d+9*((g+u)/10) := by omega
  have hsource : (x+l)/10=r := by
    by_cases hn : (x+l)/10=r
    · exact hn
    · have hcross : g=9 := by omega
      omega
  refine ⟨hsame,hsource,?_,?_⟩ <;> omega

theorem aligned_padded_normal_step
    (X Z : List Nat) (l h j b t r d : Nat)
    (hstate : AlignedPaddedState X ((b+d)::Z) l h j b t r)
    (hZ : Z≠[]) (hd0 : 1≤d) (hd8 : d≤8) :
    ∃ x T s k, X=x::T ∧ x≤18 ∧ s≤1 ∧ k≤1 ∧
      2*x+l+s=d+9*k+20*r ∧
      AlignedPaddedState T Z r h j d t s := by
  obtain ⟨i,p,hi,hs,hm⟩ := hstate.scan
  have hXne : X≠[] := by
    intro hn
    have hl := congrArg List.length hm
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
    simp only [hn,List.length_nil,List.length_cons] at hl
    have hz : Z.length=0 := by omega
    exact hZ (List.length_eq_zero_iff.mp hz)
  obtain ⟨x,T,hX⟩ : ∃ x T, X=x::T := by
    cases X with
    | nil => exact False.elim (hXne rfl)
    | cons x T => exact ⟨x,T,rfl⟩
  have hx : x≤18 := hstate.source_bounded x
    (by rw [hX]; exact List.mem_cons_self)
  have hT : bounded T := fun a ha => hstate.source_bounded a
    (by rw [hX]; exact List.mem_cons_of_mem x ha)
  let s := exitCarry T.reverse h
  have hsbit : s≤1 := exit_bound T.reverse h hstate.high_bit
    (fun a ha => hT a (List.mem_reverse.mp ha))
  let g := (x+l)%10+(x+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned T ((x+l)/10) h
  have hword : N152CarrySeparation.NeutralRunInverse.aligned X l h=g::G := by
    simp only [hX,N152CarrySeparation.NeutralRunInverse.aligned_cons,g,G,s]
  have hg : g≤18 := hstate.image_bounded g
    (by rw [hword]; exact List.mem_cons_self)
  have hG : bounded G := fun a ha => hstate.image_bounded a
    (by rw [hword]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse j
  have hu : u≤1 := exit_bound G.reverse j hstate.reflected_bit
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hrdef : (x+s)/10=r := by
    simpa only [hX,List.reverse_cons,exit_append,exitCarry,s]
      using hstate.source_reverse
  have hs' : p+i=b+(g+u)/10 := by
    simpa only [hword,List.reverse_cons,exit_append,exitCarry,u] using hs
  have hm' :
      ((g+i)%10+p)::paddedScan G ((g+i)/10) j ((g+u)%10) t=(b+d)::Z := by
    simpa only [hword,padded_scan_cons,u] using hm
  obtain ⟨hforward,hsource,heq,hpad⟩ :=
    normal_aligned_cell x l s r g u i p b d hx hstate.low_bit hsbit
      hstate.source_reverse_bit hg hu hi hrdef rfl hs' (List.cons.inj hm').1
      hd0 hd8
  let k := (g+u)/10
  have hk : k≤1 := by dsimp [k]; omega
  have hGword : G=N152CarrySeparation.NeutralRunInverse.aligned T r h := by
    dsimp [G]
    rw [hsource]
  have hcut :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T r h) k j
        (d-k+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T r h).reverse j) t=Z := by
    have ht := (List.cons.inj hm').2
    rw [hforward,hpad] at ht
    simpa only [k,u,hGword] using ht
  refine ⟨x,T,s,k,hX,hx,hsbit,hk,by simpa only [k] using heq,?_⟩
  refine
    { source_bounded := hT
      image_bounded := by simpa only [hGword] using hG
      low_bit := hstate.source_reverse_bit
      high_bit := hstate.high_bit
      reflected_bit := hstate.reflected_bit
      source_reverse := rfl
      source_reverse_bit := hsbit
      scan := ?_ }
  refine ⟨k,d-k+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T r h).reverse j,
    hk,?_,hcut⟩
  omega

#print axioms phase38_padded_two_tail_embedding
#print axioms padded_terminal16_state
#print axioms terminal16_pad_nonempty
#print axioms terminal16_deficit_reverse_zero_impossible
#print axioms terminal16_excess_low_step
#print axioms normal_aligned_cell
#print axioms aligned_padded_normal_step
end PhaseSixteenTwentyPaddedTerminalStates
end UniformCapLeftTailDynamics
