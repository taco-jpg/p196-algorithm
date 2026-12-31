import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The complete phase46/48 maps after the shared phase45 head6.
Every carry is evaluated on the SAME remaining word. Both full maps and
both residual maps are retained; no later head lower bound is assumed.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DSixLateCoupling

structure SixLateData (L M N : List Nat) : Prop where
  bounded45 : bounded L
  bounded47 : bounded M
  bounded49 : bounded N
  image46_bounded : bounded (aligned L 1 1)
  image48_bounded : bounded (aligned M 0 1)
  map46 : paddedScan (aligned L 1 1) 0 1
    (6+exitCarry (aligned L 1 1).reverse 1) 4=M
  map48 : paddedScan (aligned M 0 1) 1 0
    (8+exitCarry (aligned M 0 1).reverse 0) 2=N++[4]
  word45 : L=6::L.tail
  following45_bit : exitCarry L.tail.reverse 1≤1
  word47 : M=(10+exitCarry L.tail.reverse 1)::M.tail
  following47_bit : exitCarry M.tail.reverse 1≤1
  word49 : N=(9+2*exitCarry L.tail.reverse 1+
    exitCarry M.tail.reverse 1)::N.tail
  image46_word : aligned L 1 1=
    (13+exitCarry L.tail.reverse 1)::aligned L.tail 0 1
  image46_reverse : exitCarry (aligned L 1 1).reverse 1=1
  image48_word : aligned M 0 1=
    (2*exitCarry L.tail.reverse 1+exitCarry M.tail.reverse 1)::
      aligned M.tail 1 1
  image48_reverse : exitCarry (aligned M 0 1).reverse 0=0
  phase45_reverse : exitCarry L.reverse 1=0
  phase47_reverse : exitCarry M.reverse 1=1
  residual46 : paddedScan (aligned L.tail 0 1) 1 1
    (3+exitCarry L.tail.reverse 1+
      exitCarry (aligned L.tail 0 1).reverse 1) 4=M.tail
  residual48 : paddedScan (aligned M.tail 1 1) 0 0
    (2*exitCarry L.tail.reverse 1+exitCarry M.tail.reverse 1+
      exitCarry (aligned M.tail 1 1).reverse 0) 2=N.tail++[4]
  phase49_bounds : 9≤N.headD 0 ∧ N.headD 0≤12
  phase49_nine_iff :
    N.headD 0=9 ↔
      exitCarry L.tail.reverse 1=0 ∧ exitCarry M.tail.reverse 1=0

theorem phase46_phase48_six_complete
    (L M N : List Nat)
    (hL : bounded L) (hM : bounded M) (hN : bounded N)
    (h46B : bounded (aligned L 1 1))
    (h48B : bounded (aligned M 0 1))
    (hSix : L.headD 0=6)
    (h46 : paddedScan (aligned L 1 1) 0 1
      (6+exitCarry (aligned L 1 1).reverse 1) 4=M)
    (h48 : paddedScan (aligned M 0 1) 1 0
      (8+exitCarry (aligned M 0 1).reverse 0) 2=N++[4]) :
    SixLateData L M N := by
  have hLWord : L=6::L.tail := by
    cases L with
    | nil =>
      have hBad : (0 : Nat)=6 := hSix
      omega
    | cons ell R =>
      have he : ell=6 := hSix
      simpa only [he,List.tail_cons]
  let d := exitCarry L.tail.reverse 1
  have hLT : bounded L.tail := fun x hx =>
    hL x (List.mem_of_mem_tail hx)
  have hd : d≤1 := exit_bound L.tail.reverse 1 (by decide)
    (fun x hx => hLT x (List.mem_reverse.mp hx))
  let G := aligned L.tail 0 1
  have hModSix : (6+d)%10=6+d := by omega
  have hSumSix : 7+(6+d)=13+d := by omega
  have hImage46 : aligned L 1 1=(13+d)::G := by
    have hh := (congrArg (fun X : List Nat => aligned X 1 1) hLWord).trans
      (aligned_cons 6 L.tail 1 1)
    change aligned L 1 1=((6+1)%10+(6+d)%10)::
      aligned L.tail ((6+1)/10) 1 at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,hModSix,hSumSix,G]
      using hh
  have hG : bounded G := fun x hx =>
    h46B x (by rw [hImage46]; exact List.mem_cons_of_mem (13+d) hx)
  let q := exitCarry G.reverse 1
  have hq : q≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have h46Reverse : exitCarry (aligned L 1 1).reverse 1=1 := by
    rw [hImage46,List.reverse_cons,exit_append]
    change (13+d+q)/10=1
    omega
  have h46Head : (13+d)%10+7=10+d := by omega
  have h46Div : (13+d)/10=1 := by omega
  have h46Pad : (13+d+q)%10=3+d+q := by omega
  have h46Full : (10+d)::paddedScan G 1 1 (3+d+q) 4=M := by
    have hh := h46
    rw [h46Reverse,hImage46,padded_scan_cons] at hh
    change ((13+d+0)%10+(6+1))::paddedScan G ((13+d+0)/10) 1
      ((13+d+q)%10) 4=M at hh
    simpa only [Nat.add_zero,Nat.reduceAdd,h46Head,h46Div,h46Pad] using hh
  have h46Tail : paddedScan G 1 1 (3+d+q) 4=M.tail :=
    congrArg (fun X : List Nat => X.tail) h46Full
  have hMWord : M=(10+d)::M.tail :=
    h46Full.symm.trans (congrArg (fun X : List Nat => (10+d)::X) h46Tail)
  have hMNe : M≠[] := by
    intro hNil
    have hh := hMWord
    rw [hNil] at hh
    cases hh
  let e := exitCarry M.tail.reverse 1
  have hMT : bounded M.tail := fun x hx =>
    hM x (List.mem_of_mem_tail hx)
  have he : e≤1 := exit_bound M.tail.reverse 1 (by decide)
    (fun x hx => hMT x (List.mem_reverse.mp hx))
  let H := aligned M.tail 1 1
  have h10Mod : (10+d)%10=d := by omega
  have h10Other : (10+d+e)%10=d+e := by omega
  have h10Div : (10+d)/10=1 := by omega
  have h10Sum : d+(d+e)=2*d+e := by omega
  have hImage48 : aligned M 0 1=(2*d+e)::H := by
    have hh := (congrArg (fun X : List Nat => aligned X 0 1) hMWord).trans
      (aligned_cons (10+d) M.tail 0 1)
    change aligned M 0 1=((10+d+0)%10+(10+d+e)%10)::
      aligned M.tail ((10+d+0)/10) 1 at hh
    simpa only [Nat.add_zero,h10Mod,h10Other,h10Div,h10Sum,H] using hh
  have hH : bounded H := fun x hx =>
    h48B x (by rw [hImage48]; exact List.mem_cons_of_mem (2*d+e) hx)
  let v := exitCarry H.reverse 0
  have hv : v≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have h48Reverse : exitCarry (aligned M 0 1).reverse 0=0 := by
    rw [hImage48,List.reverse_cons,exit_append]
    change (2*d+e+v)/10=0
    omega
  have h48Head : (2*d+e+1)%10+8=9+2*d+e := by omega
  have h48Div : (2*d+e+1)/10=0 := by omega
  have h48Pad : (2*d+e+v)%10=2*d+e+v := by omega
  have h48Full :
      (9+2*d+e)::paddedScan H 0 0 (2*d+e+v) 2=N++[4] := by
    have hh := h48
    rw [h48Reverse,hImage48,padded_scan_cons] at hh
    change ((2*d+e+1)%10+(8+0))::paddedScan H ((2*d+e+1)/10) 0
      ((2*d+e+v)%10) 2=N++[4] at hh
    simpa only [Nat.add_zero,h48Head,h48Div,h48Pad] using hh
  have hNNe : N≠[] := by
    intro hNil
    have hh := congrArg List.length h48
    simp only [padded_scan_length,aligned_length,hNil,List.length_append,
      List.length_cons,List.length_nil,Nat.add_zero] at hh
    have hLength : M.length=0 := by omega
    exact hMNe (List.length_eq_zero_iff.mp hLength)
  have hNHead : N.headD 0=9+2*d+e := by
    obtain ⟨n,R,hNR⟩ := List.exists_cons_of_ne_nil hNNe
    have hh := congrArg (fun X : List Nat => X.headD 0) h48Full
    simpa only [hNR,List.cons_append,List.headD_cons] using hh.symm
  have hNWord : N=(9+2*d+e)::N.tail := by
    obtain ⟨n,R,hNR⟩ := List.exists_cons_of_ne_nil hNNe
    have hn : n=9+2*d+e := by simpa only [hNR,List.headD_cons] using hNHead
    simpa only [hNR,hn,List.tail_cons]
  have h48Tail : paddedScan H 0 0 (2*d+e+v) 2=N.tail++[4] := by
    obtain ⟨n,R,hNR⟩ := List.exists_cons_of_ne_nil hNNe
    have hh := congrArg (fun X : List Nat => X.tail) h48Full
    simpa only [hNR,List.cons_append,List.tail_cons] using hh
  have hLReverse : exitCarry L.reverse 1=0 := by
    rw [hLWord,List.reverse_cons,exit_append]
    change (6+d)/10=0
    omega
  have hMReverse : exitCarry M.reverse 1=1 := by
    rw [hMWord,List.reverse_cons,exit_append]
    change (10+d+e)/10=1
    omega
  refine
    { bounded45 := hL
      bounded47 := hM
      bounded49 := hN
      image46_bounded := h46B
      image48_bounded := h48B
      map46 := h46
      map48 := h48
      word45 := hLWord
      following45_bit := hd
      word47 := hMWord
      following47_bit := he
      word49 := hNWord
      image46_word := hImage46
      image46_reverse := h46Reverse
      image48_word := hImage48
      image48_reverse := h48Reverse
      phase45_reverse := hLReverse
      phase47_reverse := hMReverse
      residual46 := h46Tail
      residual48 := h48Tail
      phase49_bounds := ?_
      phase49_nine_iff := ?_ }
  · constructor <;> omega
  · constructor
    · intro hn
      constructor <;> omega
    · intro hz
      rcases hz with ⟨hd0,he0⟩
      omega

end B581DSixLateCoupling
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DSixLateCoupling.phase46_phase48_six_complete
