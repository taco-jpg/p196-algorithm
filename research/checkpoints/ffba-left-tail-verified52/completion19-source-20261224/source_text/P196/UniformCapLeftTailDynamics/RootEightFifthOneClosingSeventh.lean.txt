import P196.UniformCapLeftTailDynamics.RootEightClosingOnePrefix
import P196.UniformCapLeftTailDynamics.RootEightFifthOneSeventh

namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge N76UniformLeftTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev ClosingOneSeventhState (t a p : Nat) : Prop :=
  (t,a,p)∈([(0,1,1),(1,0,2),(2,0,4),(2,1,5),(3,0,6),
    (5,0,10),(5,1,11),(6,1,13),(7,0,14),(7,1,15)] : List (Nat × Nat × Nat))

private theorem closing_seventh_numeric (t a p : Nat)
    (ha : a≤1) (he : p=2*t+a)
    (hp : p∈[1,2,4,5,6,10,11,13,14,15]) : ClosingOneSeventhState t a p := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [ClosingOneSeventhState,Prod.mk.injEq] <;> omega

/-- The same actual closing sixth and preceding carry encode the root
seventh. The low phase4 arm retains its two correlated possibilities. -/
theorem returning_left_root_eight_fifth_one_closing_seventh
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (p : Nat)
    (hroot : Q 0=P++[p,17,1,0,8,6,2]) :
    ∃ D t, Q 227=(6::(D++[t]))++[8,10,9,13,12] ∧
      bounded D ∧ exitCarry D.reverse 0=0 ∧
      ClosingOneSeventhState t (exitCarry D 0) p ∧
      (tail3 (Q 4)=5 →
        (t=1 ∧ exitCarry D 0=0) ∨ (t=5 ∧ exitCarry D 0=1)) := by
  have hroot6 : Q 0=(P++[p])++[17,1,0,8,6,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨S,hrow,hS,hSL,hSH,himage⟩ :=
    returning_left_root_eight_fifth_one_seventeen_prefix Q h (P++[p]) hroot6
  have hSne : S≠[] := by
    intro he
    rw [he] at himage
    have hempty : NeutralRunInverse.aligned ([] : List Nat) 0 0=[] := rfl
    rw [hempty] at himage
    have hlen := congrArg List.length himage
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen
    omega
  let D := S.dropLast
  let t := S.getLastD 0
  have hsplit : S=D++[t] := opening_split_last S hSne
  have hD : bounded D := by
    intro x hx
    apply hS x
    rw [hsplit]
    exact List.mem_append_left _ hx
  have ha : exitCarry D 0≤1 := exit_bound D 0 (by decide) hD
  have hquot : (t+exitCarry D 0)/10=0 := by
    rw [hsplit,exit_append] at hSL
    simpa only [exitCarry] using hSL
  have ht10 : t<10 := by omega
  have hsum : t+exitCarry D 0<10 := by omega
  have hhigh : exitCarry D.reverse 0=0 := by
    rw [hsplit,List.reverse_append,exit_append] at hSH
    change exitCarry D.reverse (t/10)=0 at hSH
    rw [Nat.div_eq_of_lt ht10] at hSH
    exact hSH
  have hcell : NeutralRunInverse.aligned [t] (exitCarry D 0) 0=
      [2*t+exitCarry D 0] := by
    change [(t+exitCarry D 0)%10+t%10]=[2*t+exitCarry D 0]
    rw [Nat.mod_eq_of_lt hsum,Nat.mod_eq_of_lt ht10]
    congr 1
    omega
  rw [hsplit,aligned_append,hcell] at himage
  have hlast := congrArg (fun A : List Nat => A.reverse.headD 0) himage
  have he : p=2*t+exitCarry D 0 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.headD_cons] using hlast
  have hop := returning_left_root_eight_fifth_one_seventh Q h P p hroot
  have hstate := closing_seventh_numeric t (exitCarry D 0) p ha he hop.1
  rw [hsplit] at hrow
  refine ⟨D,t,hrow,hD,hhigh,hstate,?_⟩
  intro hv4
  have hp := hop.2.2 hv4
  rcases hp with hp2|hp11
  · left
    constructor <;> omega
  · right
    constructor <;> omega

#print axioms returning_left_root_eight_fifth_one_closing_seventh
end UniformCapLeftTailDynamics
