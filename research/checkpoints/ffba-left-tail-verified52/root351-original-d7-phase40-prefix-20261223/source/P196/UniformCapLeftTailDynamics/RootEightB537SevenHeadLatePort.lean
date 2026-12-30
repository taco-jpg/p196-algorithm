import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The SAME complete phase18 and phase20 maps force a positive
phase19 reverse-zero port when the phase17 source begins8 or9.
The reflected source and image ports remain distinct.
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
namespace B537SevenHeadLatePort

theorem phase18_eight_nine_phase20_positive_reverse
    (E R T : List Nat)
    (hE : bounded E) (hR : bounded R) (hT : bounded T)
    (hEImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 0 1))
    (hRImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 0 0))
    (hEHeadLo : 8≤E.headD 0) (hEHeadHi : E.headD 0≤9)
    (hEReverse : exitCarry E.reverse 1=0)
    (hTReverse : exitCarry T.reverse 1=0)
    (h18 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 0 1)
      1 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 0 1).reverse 0)
      2=R++[4])
    (h20 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned R 0 0)
      1 0
      (5+exitCarry R.reverse 0+
        exitCarry (N152CarrySeparation.NeutralRunInverse.aligned R 0 0).reverse 0)
      8=T++[16]) :
    exitCarry R.reverse 0=1 ∧ 9≤R.headD 0 ∧ R.headD 0≤10 := by
  have hENe : E≠[] := by
    intro hn
    simp only [hn,List.headD_nil] at hEHeadLo
    omega
  obtain ⟨e,V,hEWord⟩ : ∃ e V, E=e::V := by
    cases E with
    | nil => exact False.elim (hENe rfl)
    | cons e V => exact ⟨e,V,rfl⟩
  have heLo : 8≤e := by simpa only [hEWord,List.headD_cons] using hEHeadLo
  have heHi : e≤9 := by simpa only [hEWord,List.headD_cons] using hEHeadHi
  have hV : bounded V := fun x hx => hE x
    (by rw [hEWord]; exact List.mem_cons_of_mem e hx)
  let s := exitCarry V.reverse 1
  have hs : s≤1 := exit_bound V.reverse 1 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hESource : (e+s)/10=0 := by
    simpa only [hEWord,List.reverse_cons,exit_append,exitCarry,s] using hEReverse
  let g := e%10+(e+s)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned V (e/10) 1
  have hEAlign :
      N152CarrySeparation.NeutralRunInverse.aligned E 0 1=g::G := by
    simp only [hEWord,aligned_cons,Nat.add_zero,g,G,s]
  have hG : bounded G := fun x hx => hEImage x
    (by rw [hEAlign]; exact List.mem_cons_of_mem g hx)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hgLo : 16≤g := by dsimp only [g]; omega
  have hgHi : g≤18 := by dsimp only [g]; omega
  have hRNe : R≠[] := by
    intro hn
    have hh := congrArg List.length h18
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hEWord,hn,List.length_append,List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨a,A,hRWord⟩ : ∃ a A, R=a::A := by
    cases R with
    | nil => exact False.elim (hRNe rfl)
    | cons a A => exact ⟨a,A,rfl⟩
  have hCell18 : (g+1)%10+(g+u)/10=a := by
    have hh := congrArg (fun L : List Nat => L.headD 0) h18
    rw [hEAlign,padded_scan_cons] at hh
    simpa only [hRWord,List.cons_append,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,u] using hh
  have haLo : 8≤a := by omega
  have haHi : a≤10 := by omega
  have hA : bounded A := fun x hx => hR x
    (by rw [hRWord]; exact List.mem_cons_of_mem a hx)
  let v := exitCarry A.reverse 0
  have hv : v≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hRBit : exitCarry R.reverse 0≤1 :=
    exit_bound R.reverse 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hNotZero : exitCarry R.reverse 0≠0 := by
    intro hZero
    have hRSource : (a+v)/10=0 := by
      simpa only [hRWord,List.reverse_cons,exit_append,exitCarry,v] using hZero
    let c := a%10+(a+v)%10
    let J := N152CarrySeparation.NeutralRunInverse.aligned A (a/10) 0
    have hRAlign :
        N152CarrySeparation.NeutralRunInverse.aligned R 0 0=c::J := by
      simp only [hRWord,aligned_cons,Nat.add_zero,c,J,v]
    have hJ : bounded J := fun x hx => hRImage x
      (by rw [hRAlign]; exact List.mem_cons_of_mem c hx)
    let j := exitCarry J.reverse 0
    have hj : j≤1 := exit_bound J.reverse 0 (by decide)
      (fun x hx => hJ x (List.mem_reverse.mp hx))
    have hcLo : 16≤c := by dsimp only [c]; omega
    have hcHi : c≤18 := by dsimp only [c]; omega
    have hTNe : T≠[] := by
      intro hn
      simp only [hn,List.reverse_nil,exitCarry] at hTReverse
      omega
    obtain ⟨t,U,hTWord⟩ : ∃ t U, T=t::U := by
      cases T with
      | nil => exact False.elim (hTNe rfl)
      | cons t U => exact ⟨t,U,rfl⟩
    have hTSource : (t+exitCarry U.reverse 1)/10=0 := by
      simpa only [hTWord,List.reverse_cons,exit_append,exitCarry] using hTReverse
    have htHi : t≤9 := by omega
    have hCell20 : (c+1)%10+(5+(c+j)/10)=t := by
      have hh := congrArg (fun L : List Nat => L.headD 0) h20
      rw [hRAlign,padded_scan_cons] at hh
      simpa only [hZero,hTWord,List.cons_append,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,j,Nat.add_zero] using hh
    omega
  have hOne : exitCarry R.reverse 0=1 := by omega
  have hSourceOne : (a+v)/10=1 := by
    simpa only [hRWord,List.reverse_cons,exit_append,exitCarry,v] using hOne
  have haNine : 9≤a := by omega
  exact ⟨hOne,by simpa only [hRWord,List.headD_cons] using haNine,
    by simpa only [hRWord,List.headD_cons] using haHi⟩

#print axioms phase18_eight_nine_phase20_positive_reverse
end B537SevenHeadLatePort
end UniformCapLeftTailDynamics
