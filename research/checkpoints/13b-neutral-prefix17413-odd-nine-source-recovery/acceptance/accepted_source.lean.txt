import P196.NeutralNineLeftOpening.Prefix17413OddStrict
import Lean

/-!
A necessary incoming-word refinement for actual neutral lap roots with
fifth coefficient9. The same physical phase74/75 pair supplies both
forward carries and the reverse suffix exit. No cap sufficiency is claimed.
-/
namespace NeutralNineLeftOpening
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false

private theorem odd_nine_cut :
    ∀ (Z T : List Nat) (C : Nat), C≤1 →
      Accept (leftFrameAt 75 C) Z (17::4::13::T) →
      ∃ D, Z=6::8::12::6::D ∧ bounded D ∧
        exitCarry D.reverse (1-C)=0 ∧
        T=NeutralRunInverse.aligned D 0 (1-C)++[9] := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral75_prefix17413_cut
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem odd_nine_upper :
    ∀ (P T : List Nat) (C v s : Nat), 2≤v → v≤9 →
      Accept (leftFrameAt 74 C) P (6::8::12::6::v::s::T) →
      s≤v+9 := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral74_next_upper
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem odd_nine_maximal_impossible :
    ∀ (P T : List Nat) (C0 C1 v : Nat),
      C0≤1 → C1≤1 → 2≤v → v≤9 →
      exitCarry P 0=C0 →
      exitCarry (6::8::12::6::v::(v+9)::T) 1=C1 →
      exitCarry T.reverse (1-C1)=1 →
      Accept (leftFrameAt 74 C0) P (6::8::12::6::v::(v+9)::T) → False := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix17413OddStrict
      `NeutralNineLeftOpening.neutral74_maximal_actual_general
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

/-- The incoming phase75 word has prefix6,8,12,6,v, followed by9,
or by14 when v≥6. Its remaining reverse exit is1. The explicit sixth
returned coefficient prevents the final appended9 from being mistaken
for the emitted fifth coefficient. -/
theorem neutral_closing17413_odd_nine_source (P Z T : List Nat)
    (C0 C1 v u : Nat) (hC0 : C0≤1) (hC1 : C1≤1)
    (hv : 2≤v) (hv8 : v≤8)
    (hactual0 : exitCarry P 0=C0) (hactual1 : exitCarry Z 1=C1)
    (h74 : Accept (leftFrameAt 74 C0) P Z)
    (h75 : Accept (leftFrameAt 75 C1) Z (17::4::13::(2*v+1)::9::u::T)) :
    ∃ (f : Nat) (F : List Nat),
      Z=6::8::12::6::v::f::F ∧ bounded F ∧
      exitCarry F.reverse (1-C1)=1 ∧
      (f=9 ∨ (f=14 ∧ 6≤v)) := by
  obtain ⟨D,rfl,bD,gD,wD⟩ :=
    odd_nine_cut Z ((2*v+1)::9::u::T) C1 hC1 h75
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits] at wD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse (1-C1) (by omega) (by simpa [bounded] using bE)
    rw [high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=v := by omega
    have hgE : exitCarry E.reverse (1-C1)=1 := by omega
    subst e
    have hvdiv : v/10=0 := by omega
    have wE : 9::u::T=NeutralRunInverse.aligned E 0 (1-C1)++[9] := by
      simpa only [Nat.add_zero,hvdiv] using wD.2
    cases E with
    | nil => simp [NeutralRunInverse.aligned,digits] at wE
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse (1-C1) (by omega) (by simpa [bounded] using bF)
      have hupper := odd_nine_upper P F C0 v f hv (by omega) h74
      rw [high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      have hgF : exitCarry F.reverse (1-C1)=1 := by omega
      have hf : f=9 ∨ f=14 := by omega
      refine ⟨f,F,rfl,bF,hgF,?_⟩
      rcases hf with hf9|hf14
      · exact Or.inl hf9
      · refine Or.inr ⟨hf14,?_⟩
        apply Classical.byContradiction
        intro hn
        have hv5 : v=5 := by omega
        have hmax : f=v+9 := by omega
        rw [hmax] at h74 hactual1
        exact odd_nine_maximal_impossible P F C0 C1 v
          hC0 hC1 hv (by omega) hactual0 hactual1 hgF h74

/-- Each independent actual lap root gives the incoming padded word
and its true suffix carry. Target padding supplies a following coefficient
even when the free tail is empty. The actual226->227->0 wrap is retained,
with no fixed carry or width premise. -/
theorem leftCaps228_prefix17413_odd_nine_source (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (v : Nat) (T : List Nat)
    (hv : 2≤v) (hv8 : v≤8)
    (hroot : P (76*k.val)=[17,4,13,2*v+1,9]++T) :
    let s : Nat := (76*k.val+226)%228
    ∃ (f : Nat) (F : List Nat),
      P (s+1)++[9,9]=[6,8,12,6,v,f]++F ∧ bounded F ∧
      exitCarry F.reverse (1-leftCarry (P (s+1)) (s+1))=1 ∧
      (f=9 ∨ (f=14 ∧ 6≤v)) := by
  let s : Nat := (76*k.val+226)%228
  change ∃ (f : Nat) (F : List Nat),
    P (s+1)++[9,9]=[6,8,12,6,v,f]++F ∧ bounded F ∧
    exitCarry F.reverse (1-leftCarry (P (s+1)) (s+1))=1 ∧
    (f=9 ∨ (f=14 ∧ 6≤v))
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hL s hs
  have he1 := hL (s+1) hs1
  have hC0 : leftCarry (P s) s≤1 :=
    exit_bound _ _ (low_in_bound s) he0.1
  have hC1 : leftCarry (P (s+1)) (s+1)≤1 :=
    exit_bound _ _ (low_in_bound (s+1)) he1.1
  have hactual0 : exitCarry (P s++[9,9]) 0=leftCarry (P s) s := by
    simp only [leftCarry,hm,table74,closingEven]
  have hactual1 : exitCarry (P (s+1)++[9,9]) 1=
      leftCarry (P (s+1)) (s+1) := by
    simp only [leftCarry,hm1,table75,closingOdd]
  have h74 : Accept (leftFrameAt 74 (leftCarry (P s) s))
      (P s++[9,9]) (P (s+1)++[9,9]) := by
    simpa only [leftFrameAt,hm,Nat.reduceMod,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept (leftFrameAt 75 (leftCarry (P (s+1)) (s+1)))
      (P (s+1)++[9,9]) (P (76*k.val)++[9,9]) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [leftFrameAt,hm1,Nat.reduceMod,ha,hz] using he1
  rw [hroot] at h75
  obtain ⟨u,U,htu⟩ : ∃ (u : Nat) (U : List Nat), T++[9,9]=u::U := by
    cases T with
    | nil => exact ⟨9,[9],rfl⟩
    | cons a A => exact ⟨a,A++[9,9],rfl⟩
  have h75' : Accept (leftFrameAt 75 (leftCarry (P (s+1)) (s+1)))
      (P (s+1)++[9,9]) (17::4::13::(2*v+1)::9::u::U) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append,htu] using h75
  exact neutral_closing17413_odd_nine_source (P s++[9,9])
    (P (s+1)++[9,9]) U (leftCarry (P s) s)
    (leftCarry (P (s+1)) (s+1)) v u hC0 hC1 hv hv8 hactual0 hactual1 h74 h75'

#print axioms neutral_closing17413_odd_nine_source
#print axioms leftCaps228_prefix17413_odd_nine_source
end NeutralNineLeftOpening
