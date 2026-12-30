import P196.UniformCapLeftTailDynamics.RootEightB537HeadSevenContinuation

/-! Lift the two arbitrary-length continuation obstructions through
the exact original phase12 and phase14 first cells.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse B537HeadSevenContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537HeadSevenPrefixes

private theorem first_aligned_full_cut
    (A D : List Nat) (a c h r t z : Nat)
    (ha : a≤8) (hc : c≤8)
    (hAr : exitCarry A.reverse h=r)
    (hCell : (a+1)%10+(a+r)%10=10+c)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (a::A) 1 h))
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (a::A) 1 h) 0 0 0 t=
        (c::D)++[z]) :
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 h) ∧
      paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 h) 1 0
        (c+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 h).reverse 0) t=
        D++[z] := by
  have hLow : (a+1)/10=0 := Nat.div_eq_of_lt (by omega)
  let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 h
  have hForm :
      N152CarrySeparation.NeutralRunInverse.aligned (a::A) 1 h=(10+c)::G := by
    simpa only [hAr,hCell,hLow,G] using aligned_cons a A 1 h
  have hG : bounded G := by
    intro x hx
    apply hImage x
    rw [hForm]
    exact List.mem_cons_of_mem (10+c) hx
  have hReverse : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hFirstMod : (10+c)%10=c := by omega
  have hFirstDiv : (10+c)/10=1 := by omega
  have hPad : (10+c+exitCarry G.reverse 0)%10=c+exitCarry G.reverse 0 := by omega
  have hCut :
      c::paddedScan G 1 0 (c+exitCarry G.reverse 0) t=c::(D++[z]) := by
    simpa only [hForm,padded_scan_cons,Nat.add_zero,
      hFirstMod,hFirstDiv,hPad,List.cons_append] using hMap
  exact ⟨hG,(List.cons.inj hCut).2⟩

theorem head_six_full_maps_impossible
    (A D N : List Nat) (hA : bounded A) (hD : bounded D) (hN : bounded N)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned (6::A) 1 1))
    (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned (4::D) 1 0))
    (hAr : exitCarry A.reverse 1=1)
    (hDr : exitCarry D.reverse 0=1)
    (hNr : exitCarry N.reverse 1=1)
    (hMap12 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (6::A) 1 1) 0 0 0 2=
      (4::D)++[4])
    (hMap14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (4::D) 1 0) 0 0 0 8=
      (0::N)++[16]) : False := by
  have h12 := first_aligned_full_cut A D 6 4 1 1 2 4
    (by decide) (by decide) hAr (by decide) hH hMap12
  have h14 := first_aligned_full_cut D N 4 0 0 1 8 16
    (by decide) (by decide) hDr (by decide) hK hMap14
  have h14Cut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned D 0 0) 1 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 0 0).reverse 0) 8=N++[16] := by
    simpa only [Nat.zero_add] using h14.2
  exact head_six_positive_tail_impossible A D N
    hA hD hN h12.1 h14.1 hAr hDr hNr h12.2 h14Cut

theorem head_eight_full_maps_impossible
    (A D N : List Nat) (hD : bounded D)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned (8::A) 1 1))
    (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned (7::D) 1 0))
    (hAr : exitCarry A.reverse 1=0)
    (hDr : exitCarry D.reverse 0=0)
    (hNr : exitCarry N.reverse 1=0)
    (hMap12 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (8::A) 1 1) 0 0 0 2=
      (7::D)++[4])
    (hMap14 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (7::D) 1 0) 0 0 0 8=
      (5::N)++[16]) : False := by
  have h12 := first_aligned_full_cut A D 8 7 1 0 2 4
    (by decide) (by decide) hAr (by decide) hH hMap12
  have h14 := first_aligned_full_cut D N 7 5 0 0 8 16
    (by decide) (by decide) hDr (by decide) hK hMap14
  exact head_eight_zero_tail_impossible A D N hD h14.1 hDr hNr h12.2 h14.2

#print axioms first_aligned_full_cut
#print axioms head_six_full_maps_impossible
#print axioms head_eight_full_maps_impossible
end B537HeadSevenPrefixes
end UniformCapLeftTailDynamics
