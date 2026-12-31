import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Complete phase30 high-second-cell refinement. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DPhaseThirtyHighSecondCut

theorem phase30_eight_tail_complete
    (T W : List Nat) (s : Nat)
    (hReverse : exitCarry ((8+s)::T).reverse 1=0)
    (hImage : bounded (aligned ((8+s)::T) 0 1))
    (hMap : paddedScan (aligned ((8+s)::T) 0 1) 0 0
      (8+exitCarry (aligned ((8+s)::T) 0 1).reverse 0) 2=W) :
    ∃ v u G, v=exitCarry T.reverse 1 ∧ u=exitCarry G.reverse 0 ∧
      s+v≤1 ∧ u≤1 ∧ G=aligned T 0 1 ∧ bounded G ∧
      W=(15+2*s+v)::W.tail ∧
      15≤W.headD 0 ∧ W.headD 0≤17 ∧
      paddedScan G 1 0 (6+2*s+v+u) 2=W.tail := by
  let v := exitCarry T.reverse 1
  have hSource : (8+s+v)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry,v] using hReverse
  have hSmall : s+v≤1 := by omega
  have hFirstDiv : (8+s)/10=0 := by omega
  have hFirstMod : (8+s)%10=8+s := by omega
  have hReflectedMod : (8+s+v)%10=8+s+v := by omega
  have hSum : (8+s)+(8+s+v)=16+2*s+v := by omega
  let g := 16+2*s+v
  let G := aligned T 0 1
  have hWord : aligned ((8+s)::T) 0 1=g::G := by
    simp only [aligned_cons,Nat.add_zero,hFirstDiv,hFirstMod,
      hReflectedMod,hSum,g,G,v]
  have hG : bounded G := fun x hx => hImage x
    (by rw [hWord]; exact List.mem_cons_of_mem g hx)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hg : 16≤g ∧ g≤18 := by dsimp [g]; omega
  have hImageCarry : (g+u)/10=1 := by omega
  have hWholeReverse : exitCarry (aligned ((8+s)::T) 0 1).reverse 0=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,u]
      using hImageCarry
  have hForward : g/10=1 := by omega
  have hHead : g%10+9=15+2*s+v := by dsimp [g]; omega
  have hPad : (g+u)%10=6+2*s+v+u := by dsimp [g]; omega
  have hFull : W=(15+2*s+v)::paddedScan G 1 0 (6+2*s+v+u) 2 := by
    have hx := hMap
    rw [hWholeReverse,hWord] at hx
    rw [padded_scan_cons] at hx
    change (g%10+9)::paddedScan G (g/10) 0 ((g+u)%10) 2=W at hx
    simpa only [hForward,hHead,hPad] using hx.symm
  have hTail : paddedScan G 1 0 (6+2*s+v+u) 2=W.tail := by
    simpa only [List.tail_cons] using (congrArg List.tail hFull).symm
  have hCanonical : W=(15+2*s+v)::W.tail :=
    hFull.trans (congrArg (fun L : List Nat => (15+2*s+v)::L) hTail)
  have hHeadValue : W.headD 0=15+2*s+v := by
    rw [hCanonical,List.headD_cons]
  refine ⟨v,u,G,rfl,rfl,hSmall,hu,rfl,hG,hCanonical,?_,?_,hTail⟩
  · omega
  · omega

theorem phase32_high_tail_heads
    (E V : List Nat) (hE : bounded E)
    (hImage : bounded (aligned E 1 0))
    (hVNe : V≠[]) (hLow : 15≤E.headD 0) (hHigh : E.headD 0≤17)
    (hMap : paddedScan (aligned E 1 0) 0 0
      (3+exitCarry (aligned E 1 0).reverse 0) 8=V++[16]) :
    5≤V.headD 0 ∧ V.headD 0≤10 := by
  obtain ⟨e,A,hEWord⟩ : ∃ e A, E=e::A := by
    cases E with
    | nil => change 15≤0 at hLow; omega
    | cons e A => exact ⟨e,A,rfl⟩
  obtain ⟨v,B,hVWord⟩ : ∃ v B, V=v::B := by
    cases V with
    | nil => exact False.elim (hVNe rfl)
    | cons v B => exact ⟨v,B,rfl⟩
  have heLow : 15≤e := by simpa only [hEWord,List.headD_cons] using hLow
  have heHigh : e≤17 := by simpa only [hEWord,List.headD_cons] using hHigh
  have hA : bounded A := fun x hx => hE x
    (by rw [hEWord]; exact List.mem_cons_of_mem e hx)
  let r := exitCarry A.reverse 0
  have hr : r≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  let g := (e+1)%10+(e+r)%10
  let G := aligned A ((e+1)/10) 0
  have hAligned : aligned E 1 0=g::G := by
    simp only [hEWord,aligned_cons,g,G,r]
  have hG : bounded G := fun x hx => hImage x
    (by rw [hAligned]; exact List.mem_cons_of_mem g hx)
  let q := exitCarry G.reverse 0
  have hq : q≤1 := exit_bound G.reverse 0 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hg : 11≤g ∧ g≤16 := by dsimp [g]; omega
  have hReverse : exitCarry (aligned E 1 0).reverse 0=(g+q)/10 := by
    simp only [hAligned,List.reverse_cons,exit_append,exitCarry,q]
  have hHead : g%10+(3+(g+q)/10)=v := by
    have hx := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hReverse,hAligned,padded_scan_cons,hVWord] at hx
    simpa only [List.headD_cons,List.cons_append,Nat.add_zero] using hx
  have hv : 5≤v ∧ v≤10 := by omega
  simpa only [hVWord,List.headD_cons] using hv

theorem phase34_positive_low_tail_reverse_zero
    (V P : List Nat) (hV : bounded V) (hP : bounded P)
    (hImage : bounded (aligned V 0 1))
    (hVNe : V≠[]) (hPNe : P≠[])
    (hHead : V.headD 0≤10) (hReverse : exitCarry V.reverse 1=1)
    (hMap : paddedScan (aligned V 0 1) 1 1
      (6+exitCarry (aligned V 0 1).reverse 1) 4=P++[10]) :
    P.headD 0≤8 ∧ exitCarry P.reverse 1=0 := by
  obtain ⟨v,A,hVWord⟩ : ∃ v A, V=v::A := by
    cases V with
    | nil => exact False.elim (hVNe rfl)
    | cons v A => exact ⟨v,A,rfl⟩
  obtain ⟨p,B,hPWord⟩ : ∃ p B, P=p::B := by
    cases P with
    | nil => exact False.elim (hPNe rfl)
    | cons p B => exact ⟨p,B,rfl⟩
  have hvHigh : v≤10 := by simpa only [hVWord,List.headD_cons] using hHead
  have hA : bounded A := fun x hx => hV x
    (by rw [hVWord]; exact List.mem_cons_of_mem v hx)
  have hB : bounded B := fun x hx => hP x
    (by rw [hPWord]; exact List.mem_cons_of_mem p hx)
  let r := exitCarry A.reverse 1
  let t := exitCarry B.reverse 1
  have hr : r≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have ht : t≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hSource : (v+r)/10=1 := by
    simpa only [hVWord,List.reverse_cons,exit_append,exitCarry,r] using hReverse
  let g := v%10+(v+r)%10
  let G := aligned A (v/10) 1
  have hAligned : aligned V 0 1=g::G := by
    simp only [hVWord,aligned_cons,Nat.add_zero,g,G,r]
  have hG : bounded G := fun x hx => hImage x
    (by rw [hAligned]; exact List.mem_cons_of_mem g hx)
  let q := exitCarry G.reverse 1
  have hq : q≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hImageReverse : exitCarry (aligned V 0 1).reverse 1=(g+q)/10 := by
    simp only [hAligned,List.reverse_cons,exit_append,exitCarry,q]
  have hTargetHead : (g+1)%10+(6+(g+q)/10)=p := by
    have hx := congrArg (fun L : List Nat => L.headD 0) hMap
    rw [hImageReverse,hAligned,padded_scan_cons,hPWord] at hx
    simpa only [List.cons_append,List.headD_cons] using hx
  have hp : p≤8 := by dsimp [g] at hTargetHead; omega
  have hTargetReverse : exitCarry P.reverse 1=(p+t)/10 := by
    simp only [hPWord,List.reverse_cons,exit_append,exitCarry,t]
  constructor
  · simpa only [hPWord,List.headD_cons] using hp
  · rw [hTargetReverse]
    omega

end B581DPhaseThirtyHighSecondCut
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581DPhaseThirtyHighSecondCut.phase30_eight_tail_complete
#print axioms UniformCapLeftTailDynamics.B581DPhaseThirtyHighSecondCut.phase32_high_tail_heads
#print axioms UniformCapLeftTailDynamics.B581DPhaseThirtyHighSecondCut.phase34_positive_low_tail_reverse_zero
