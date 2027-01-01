import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyInterior
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneTerminal
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeadPhysical

/-! Retain both ends of the same head10 word through phases29--33.
The interior P is extracted from Q29 itself. No earlier existential B is
reselected, and no terminal alternative is asserted to be impossible. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open OpeningThirdInternal PhaseTwentyEightPrefix PhaseThirtyTwoPrefix
open PhaseThirtyInterior
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

abbrev PhaseTwentyNineTenInteriorState (a b u z c : Nat) : Prop :=
  (a=10 ∧ b=1 ∧ u=2 ∧ z=4 ∧ c=0) ∨
  (a=12 ∧ b=1 ∧ u=6 ∧ z=8 ∧ c=1) ∨
  (a=15 ∧ b=0 ∧ u=11 ∧ z=4 ∧ c=0) ∨
  (a=17 ∧ b=0 ∧ u=15 ∧ z=8 ∧ c=1)

abbrev PhaseTwentyNineTenInteriorTrace (Q : Nat → List Nat) : Prop :=
  ∃ (P R X Y : List Nat) (a b u z c : Nat),
    bounded P ∧ P≠[] ∧ Q 29=10::(P++[a]) ∧
    exitCarry P 1=b ∧ exitCarry P.reverse 1=0 ∧
    R=N152CarrySeparation.NeutralRunInverse.aligned P 1 1 ∧
    bounded R ∧ Q 30=0::(R++[u]) ∧
    X=phase30Interior R u ∧ bounded X ∧ X≠[] ∧
    Q 31=X++[z] ∧ exitCarry X 0=c ∧ exitCarry X.reverse 0=0 ∧
    Y=N152CarrySeparation.NeutralRunInverse.aligned X 0 0 ∧
    bounded Y ∧ Q 32=Y++[8+9*c] ∧ Q 33=phase32Interior Y c ∧
    exitCarry (phase32Interior Y c) 0=1 ∧
    exitCarry (phase32Interior Y c).reverse 1=1 ∧
    PhaseTwentyNineTenInteriorState a b u z c

private theorem terminal_state_lift
    (a b z c : Nat) (hs : PhaseTwentyNineThirtyOneTerminalState a b z c) :
    PhaseTwentyNineTenInteriorState a b
      ((a+b)%10+(a+1)%10) z c := by
  rcases hs with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩))

/-- A consequence of the complete actual maps and their existing head
and terminal restrictions. Both reverse inlets in the interior maps are
computed from the same terminal state. -/
theorem phase29_ten_head_terminal_interior
    (Q : Nat → List Nat)
    (h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27))
    (h31 : PhaseThirtyOneThirtyEightTrace Q)
    (hheads : PhaseThirtyOneHeadState ((Q 31).headD 0)
      (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0))
    (hhead29 : (Q 29).headD 0=10) :
    PhaseTwentyNineTenInteriorTrace Q := by
  obtain ⟨hne29,_,hterm⟩ := phase29_thirty_three_terminal_states Q h27 h31
  have ht27 := h27
  rcases ht27 with ⟨_,_,_,_,_,_,_,h29,hrow30,_,_,h30,hm30,_,hc29cases⟩
  have ht31 := h31
  rcases ht31 with ⟨h31b,_,hr31,hrow32,h32,hm32,_,_,hc33,hr33,_⟩
  obtain ⟨T,hform29⟩ : ∃ T : List Nat, Q 29=10::T := by
    cases he : Q 29 with
    | nil => exact False.elim (hne29 he)
    | cons a T =>
      have ha : a=10 := by simpa only [he,List.headD_cons] using hhead29
      exact ⟨T,by simpa only [ha] using he⟩
  have hT : bounded T := by
    intro x hx
    apply h29 x
    rw [hform29]
    exact List.mem_cons_of_mem 10 hx
  have hTne : T≠[] := by
    intro hz
    have hs := hterm
    simp [PhaseTwentyNineThirtyOneTerminalState,hform29,hz,exitCarry] at hs
  have hrT : exitCarry T.reverse 1=0 := by
    rcases hc29cases with ⟨hh,_,_⟩|⟨_,hc⟩|⟨hh,_,_⟩
    · omega
    · simpa only [hform29,List.tail_cons] using hc
    · omega
  let P := T.dropLast
  let a := T.getLastD 0
  let b := exitCarry P 1
  let u := (a+b)%10+(a+1)%10
  let z := (Q 31).getLastD 0
  let c := exitCarry (Q 31).dropLast 0
  have hsplit : T=P++[a] := opening_split_last T hTne
  have hP : bounded P := phase14_drop_bound T hT hTne
  have hrow29 : Q 29=10::(P++[a]) := by
    simpa only [hsplit] using hform29
  have hlast29 : (Q 29).getLastD 0=a := by
    rw [hrow29]
    change ((10::P)++[a]).getLastD 0=a
    simp only [List.getLastD_concat]
  have hdrop29 : (Q 29).dropLast=10::P := by
    rw [hrow29]
    change ((10::P)++[a]).dropLast=10::P
    simp only [List.dropLast_concat]
  have hterm' : PhaseTwentyNineThirtyOneTerminalState a b z c := by
    simpa only [hlast29,hdrop29,exitCarry,Nat.reduceAdd,Nat.reduceDiv,b,z,c]
      using hterm
  have hs : PhaseTwentyNineTenInteriorState a b u z c :=
    terminal_state_lift a b z c hterm'
  have haq : (a+1)/10=1 := by
    rcases hs with ⟨ha,_,_,_,_⟩|⟨ha,_,_,_,_⟩|
      ⟨ha,_,_,_,_⟩|⟨ha,_,_,_,_⟩ <;> omega
  have hzq : z/10=0 := by
    rcases hs with ⟨_,_,_,hz,_⟩|⟨_,_,_,hz,_⟩|
      ⟨_,_,_,hz,_⟩|⟨_,_,_,hz,_⟩ <;> omega
  have hcb : c≤1 := by
    rcases hs with ⟨_,_,_,_,hc⟩|⟨_,_,_,_,hc⟩|
      ⟨_,_,_,_,hc⟩|⟨_,_,_,_,hc⟩ <;> omega
  have hrP : exitCarry P.reverse 1=0 := by
    simpa only [hsplit,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,haq] using hrT
  let R := N152CarrySeparation.NeutralRunInverse.aligned P 1 1
  have hsingleA : exitCarry [a].reverse 1=1 := by
    simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry] using haq
  have halignT : N152CarrySeparation.NeutralRunInverse.aligned T 1 1=R++[u] := by
    rw [hsplit,aligned_append,hsingleA]
    have he : N152CarrySeparation.NeutralRunInverse.aligned [a] (exitCarry P 1) 1=
        [u] := rfl
    exact congrArg (List.append R) he
  have hform30 : Q 30=0::(R++[u]) := by
    rw [hform29,aligned_cons,hrT] at hrow30
    change Q 30=0::N152CarrySeparation.NeutralRunInverse.aligned T 1 1 at hrow30
    simpa only [halignT] using hrow30
  have hR : bounded R := by
    intro x hx
    apply h30 x
    rw [hform30]
    exact List.mem_cons_of_mem 0 (List.mem_append_left [u] hx)
  have hu : u≤18 := by
    apply h30 u
    rw [hform30]
    exact List.mem_cons_of_mem 0 (List.mem_append_right R (List.mem_singleton_self u))
  have hRc : exitCarry R 0≤1 := exit_bound R 0 (by decide) hR
  have hterminal : 2+(u+exitCarry R 0)/10+u%10=z := by
    rcases hs with ⟨_,_,hu,hz,_⟩|⟨_,_,hu,hz,_⟩|
      ⟨_,_,hu,hz,_⟩|⟨_,_,hu,hz,_⟩ <;> rw [hu,hz] <;> omega
  let X := phase30Interior R u
  have hform31 : Q 31=X++[z] := by
    have hf := phase30_zero_head_terminal_factor R u hR hu
    have hf' : phase30Prefix (0::(R++[u]))=6::(X++[z]) := by
      simpa only [hterminal,X] using hf
    have he : 6::(X++[z])=6::Q 31 := by
      rw [hform30] at hm30
      exact hf'.symm.trans hm30
    exact (congrArg (fun L : List Nat => L.tail) he).symm
  have hX : bounded X := by
    intro x hx
    apply h31b x
    rw [hform31]
    exact List.mem_append_left [z] hx
  have hXne : X≠[] := by
    have hlen : X.length=R.length+1 := by
      simp [X,phase30Interior,digits_length]
    intro hz
    rw [hz] at hlen
    simp only [List.length_nil] at hlen
    omega
  have hcX : exitCarry X 0=c := by
    have hd : (Q 31).dropLast=X := by
      rw [hform31,List.dropLast_concat]
    change exitCarry X 0=exitCarry (Q 31).dropLast 0
    rw [hd]
  have hrX : exitCarry X.reverse 0=0 := by
    simpa only [hform31,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,Nat.add_zero,hzq] using hr31
  have hPne : P≠[] := by
    intro hnil
    have hRnil : R=[] := by
      simp [R,hnil,N152CarrySeparation.NeutralRunInverse.aligned,digits]
    have hb1 : b=1 := by simp only [b,hnil,exitCarry]
    rcases hs with ⟨_,_,hu,hz,_⟩|⟨_,_,hu,hz,_⟩|
      ⟨_,hb,_,_,_⟩|⟨_,hb,_,_,_⟩
    · have hsmall : Q 31=[2,4] := by
        simpa [X,phase30Interior,hRnil,hu,hz,digits,exitCarry] using hform31
      have hh := hheads
      simp [hsmall,PhaseThirtyOneHeadState,exitCarry] at hh
    · have hsmall : Q 31=[6,8] := by
        simpa [X,phase30Interior,hRnil,hu,hz,digits,exitCarry] using hform31
      have hh := hheads
      simp [hsmall,PhaseThirtyOneHeadState,exitCarry] at hh
    · omega
    · omega
  let Y := N152CarrySeparation.NeutralRunInverse.aligned X 0 0
  have hzreverse : exitCarry [z].reverse 0=0 := by
    simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,
      exitCarry,Nat.add_zero] using hzq
  have hlast32 : N152CarrySeparation.NeutralRunInverse.aligned [z] c 0=
      [8+9*c] := by
    rcases hs with ⟨_,_,_,hz,hc⟩|⟨_,_,_,hz,hc⟩|
      ⟨_,_,_,hz,hc⟩|⟨_,_,_,hz,hc⟩ <;>
      simp [hz,hc,N152CarrySeparation.NeutralRunInverse.aligned,digits]
  have hform32 : Q 32=Y++[8+9*c] := by
    rw [hform31,aligned_append,hzreverse,hcX,hlast32] at hrow32
    exact hrow32
  have hY : bounded Y := by
    intro x hx
    apply h32 x
    rw [hform32]
    exact List.mem_append_left [8+9*c] hx
  have hform33 : Q 33=phase32Interior Y c := by
    have hf := phase32_eight_seventeen_terminal_factor Y c hY hcb
    rw [hform32] at hm32
    exact (List.append_cancel_right (hf.symm.trans hm32)).symm
  have hcInterior : exitCarry (phase32Interior Y c) 0=1 := by
    simpa only [hform33] using hc33
  have hrInterior : exitCarry (phase32Interior Y c).reverse 1=1 := by
    simpa only [hform33] using hr33
  exact ⟨P,R,X,Y,a,b,u,z,c,hP,hPne,hrow29,rfl,hrP,rfl,hR,hform30,
    rfl,hX,hXne,hform31,hcX,hrX,rfl,hY,hform32,hform33,hcInterior,
    hrInterior,hs⟩

theorem returning_phase29_ten_head_terminal_interior
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hhead29 : (Q 29).headD 0=10) :
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtyOneHeadState ((Q 31).headD 0)
        (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0) ∧
      PhaseTwentyNineTenInteriorTrace Q := by
  have h27 := returning_phase27_thirty_one_prefix Q h (Q 27) rfl
  have h31 := returning_phase31_thirty_eight_trace Q h
  have h33 := (phase31_thirty_eight_head_states Q h31).1
  have hheads := (phase31_thirty_eight_first_head_states Q h31 h33).2
  exact ⟨h27,h31,hheads,
    phase29_ten_head_terminal_interior Q h27 h31 hheads hhead29⟩

#print axioms phase29_ten_head_terminal_interior
#print axioms returning_phase29_ten_head_terminal_interior
end UniformCapLeftTailDynamics
