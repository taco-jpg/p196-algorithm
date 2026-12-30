import P196.UniformCapLeftTailDynamics.RootEightB537HeadSevenContinuationScalar
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Arbitrary-length obstructions for two exact phase12/14 continuations.
Both complete maps and all source/image reflected carries remain literal.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse B537HeadSevenContinuationScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537HeadSevenContinuation

private theorem one_scan_head_data
    (X Y : List Nat) (h j p t : Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 h))
    (hXne : X≠[]) (hh : h≤1) (hj : j≤1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 h) 1 j
      (p+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 h).reverse j) t=Y) :
    ∃ x s g v,
      x=X.headD 0 ∧ x≤18 ∧ s≤1 ∧ v≤1 ∧
      (x+s)/10=exitCarry X.reverse h ∧
      g=x%10+(x+s)%10 ∧
      Y.headD 0=(g+1)%10+(p+(g+v)/10) := by
  cases X with
  | nil => exact False.elim (hXne rfl)
  | cons x A =>
    have hx : x≤18 := hX x List.mem_cons_self
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse h
    have hs : s≤1 := exit_bound A.reverse h hh
      (fun a ha => hA a (List.mem_reverse.mp ha))
    let g := x%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) h
    have hForm :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 h=g::G := by
      simpa only [g,G,s,Nat.add_zero] using aligned_cons x A 0 h
    have hG : bounded G := by
      intro a ha
      apply hImage a
      rw [hForm]
      exact List.mem_cons_of_mem g ha
    let v := exitCarry G.reverse j
    have hv : v≤1 := exit_bound G.reverse j hj
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hSource :
        (x+s)/10=exitCarry (x::A).reverse h := by
      simp only [List.reverse_cons,exit_append,exitCarry,s]
    have hReverse :
        exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 h).reverse j=
          (g+v)/10 := by
      simp only [hForm,List.reverse_cons,exit_append,exitCarry,v]
    have hHead : Y.headD 0=(g+1)%10+(p+(g+v)/10) := by
      have hEq := congrArg (fun L : List Nat => L.headD 0) hMap
      simpa only [hReverse,hForm,padded_scan_cons,List.headD_cons] using hEq.symm
    exact ⟨x,s,g,v,rfl,hx,hs,hv,hSource,rfl,hHead⟩

private theorem padded_head_ge_pad
    (G : List Nat) (i j p t : Nat) :
    p≤(paddedScan G i j p t).headD 0 := by
  cases G with
  | nil =>
    simp only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
      List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons]
    omega
  | cons g G =>
    rw [padded_scan_cons]
    simp only [List.headD_cons]
    omega

private theorem positive_source_complete_head_le
    (X Y : List Nat) (p t : Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hSource : exitCarry X.reverse 1=1) (ht : t≤8)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (p+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) t=Y) :
    Y.headD 0≤p+9 := by
  by_cases hXne : X=[]
  · subst X
    have hEq := congrArg (fun L : List Nat => L.headD 0) hMap
    have hHead : Y.headD 0=(t+1)+p := by
      simpa [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
        using hEq.symm
    omega
  · obtain ⟨x,s,g,v,_,hx,hs,hv,hReverse,hImageCell,hHead⟩ :=
      one_scan_head_data X Y 1 0 p t hX hImage hXne (by decide) (by decide) hMap
    have hSourceCell : (x+s)/10=1 := hReverse.trans hSource
    have hg := positive_reverse_zero_low_image_le_seventeen
      x s g hx hs hSourceCell hImageCell
    exact small_image_scan_head_le g v p (Y.headD 0) hg hv hHead

private theorem positive_small_complete_head_le
    (X Y : List Nat) (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hSource : exitCarry X.reverse 0=1) (hHead : X.headD 0≤13)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 1 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0) 8=Y) :
    Y.headD 0≤8 := by
  have hXne : X≠[] := by
    intro hz
    simp only [hz,List.reverse_nil,exitCarry] at hSource
  have hMap' : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 1 0
      (0+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0) 8=Y := by
    simpa only [Nat.zero_add] using hMap
  obtain ⟨x,s,g,v,hxHead,_,hs,hv,hReverse,hImageCell,hOutput⟩ :=
    one_scan_head_data X Y 0 0 0 8 hX hImage hXne (by decide) (by decide) hMap'
  have hx : x≤13 := by omega
  have hSourceCell : (x+s)/10=1 := hReverse.trans hSource
  apply head_four_small_positive_tail_le_eight x s g v (Y.headD 0)
    hx hs hv hSourceCell hImageCell
  simpa only [Nat.zero_add] using hOutput

private theorem zero_large_complete_head_ge
    (X Y : List Nat) (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hSource : exitCarry X.reverse 0=0) (hHead : 7≤X.headD 0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 1 0
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0) 8=Y) :
    11≤Y.headD 0 := by
  have hXne : X≠[] := by
    intro hz
    simp only [hz,List.headD_nil] at hHead
    omega
  obtain ⟨x,s,g,v,hxHead,_,hs,hv,hReverse,hImageCell,hOutput⟩ :=
    one_scan_head_data X Y 0 0 5 8 hX hImage hXne (by decide) (by decide) hMap
  have hx : 7≤x := by omega
  have hSourceCell : (x+s)/10=0 := hReverse.trans hSource
  exact head_seven_large_zero_tail_ge_eleven x s g v (Y.headD 0)
    hx hs hv hSourceCell hImageCell hOutput

theorem head_six_positive_tail_impossible
    (A D N : List Nat) (hA : bounded A) (hD : bounded D) (hN : bounded N)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned D 0 0))
    (hAr : exitCarry A.reverse 1=1)
    (hDr : exitCarry D.reverse 0=1)
    (hNr : exitCarry N.reverse 1=1)
    (hMap12 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 0
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0) 2=D++[4])
    (hMap14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned D 0 0) 1 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 0 0).reverse 0) 8=N++[16]) :
    False := by
  have hDHead := positive_source_complete_head_le A (D++[4]) 4 2
    hA hH hAr (by decide) hMap12
  have hDLe : D.headD 0≤13 := by
    cases D with
    | nil => decide
    | cons d D =>
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hDHead
  have hNHead := positive_small_complete_head_le D (N++[16])
    hD hK hDr hDLe hMap14
  cases N with
  | nil =>
    simp only [List.nil_append,List.headD_cons] at hNHead
    omega
  | cons n N =>
    have hNLe : n≤8 := by
      simpa only [List.cons_append,List.headD_cons] using hNHead
    have hTail : bounded N := fun x hx => hN x (List.mem_cons_of_mem n hx)
    have hBit : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
      (fun x hx => hTail x (List.mem_reverse.mp hx))
    have hPort : (n+exitCarry N.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hNr
    omega

theorem head_eight_zero_tail_impossible
    (A D N : List Nat) (hD : bounded D)
    (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned D 0 0))
    (hDr : exitCarry D.reverse 0=0)
    (hNr : exitCarry N.reverse 1=0)
    (hMap12 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0) 2=D++[4])
    (hMap14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned D 0 0) 1 0
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 0 0).reverse 0) 8=N++[16]) :
    False := by
  have hPad := padded_head_ge_pad
    (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 0
    (7+exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0) 2
  rw [hMap12] at hPad
  have hDGe : 7≤D.headD 0 := by
    cases D with
    | nil =>
      simp only [List.nil_append,List.headD_cons] at hPad
      omega
    | cons d D =>
      simp only [List.cons_append,List.headD_cons] at hPad
      omega
  have hNHead := zero_large_complete_head_ge D (N++[16])
    hD hK hDr hDGe hMap14
  cases N with
  | nil => simp only [List.reverse_nil,exitCarry] at hNr
  | cons n N =>
    have hNGe : 11≤n := by
      simpa only [List.cons_append,List.headD_cons] using hNHead
    have hPort : (n+exitCarry N.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hNr
    omega

#print axioms one_scan_head_data
#print axioms padded_head_ge_pad
#print axioms positive_source_complete_head_le
#print axioms positive_small_complete_head_le
#print axioms zero_large_complete_head_ge
#print axioms head_six_positive_tail_impossible
#print axioms head_eight_zero_tail_impossible
end B537HeadSevenContinuation
end UniformCapLeftTailDynamics
