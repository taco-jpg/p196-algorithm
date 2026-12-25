import P196.NeutralNineLeftOpening.Prefix17413EvenStrict
import P196.N228ClosingPrefix.Core
import Lean

/-!
Actual neutral head-eight constraint. The original three-column prefix
certificate supplies a lower bound, while its equality case retains the
same incoming suffix and both genuine carry equations. The complementary
zero latch then makes the bound strict. No old closing-border premise or
fixed reverse inlet is transferred.
-/
namespace NeutralNineLeftOpening
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false

private theorem head8_geometry :
    ∀ C : Nat, Geometry (leftFrameAt 74 C) := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral_even_geometry
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem head8_prefix :
    ∀ (A B Z : List Nat) (C : Nat),
      Accept (leftFrameAt 74 C) (A++B) Z →
      prefixFrame closingEven A (exitCarry B.reverse (1-C)) =
        (Z++[9]).take A.length := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral_even_prefix
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem head8_cut :
    ∀ (Q Z : List Nat) (C : Nat), C≤1 →
      Accept (leftFrameAt 75 C) Q Z →
      ∃ A, Q=6::A ∧ bounded A ∧ exitCarry A.reverse (1-C)=0 ∧
        Z=NeutralRunInverse.aligned A 0 (1-C)++[9] := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral75_cut
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem head8_head_preimage :
    ∀ (a k : Nat), a≤18 → k≤1 →
      prefixFrame closingEven [a] k=[6] → a=1 ∨ a=10 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix174.Core
      `N228ClosingPrefix174.head_preimage
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

-- These two aliases reuse the accepted original arithmetic certificate
-- and prefix identity; no finite table is evaluated again.
private theorem head8_first_two :
    ∀ (a b e : Nat), a≤18 → b≤18 → e≤1 →
      a%10+(5+(a+(b+e)/10)/10)=6 →
      (b+a/10)%10+(a+(b+e)/10)%10=4 →
      2≤(b+e)%10 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix.Core
      `N228ClosingPrefix.first_two_arithmetic
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem head8_formula :
    ∀ (a b c k : Nat), a≤18 → b≤18 → c≤18 → k≤1 →
      prefixFrame closingEven [a,b,c] k =
        [a%10+(5+(a+(b+(c+k)/10)/10)/10),
         (b+a/10)%10+(a+(b+(c+k)/10)/10)%10,
         (c+(b+a/10)/10)%10+(b+(c+k)/10)%10] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix.Core
      `N228ClosingPrefix.prefix74_formula
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem neutral74_prefix64_lower (P T : List Nat) (C c : Nat)
    (h : Accept (leftFrameAt 74 C) P (6::4::c::T)) : 2≤c := by
  have hlen := accepted_length (leftFrameAt 74 C) P (6::4::c::T)
    (head8_geometry C) h
  cases P with
  | nil => simp at hlen
  | cons a P =>
    cases P with
    | nil => simp at hlen
    | cons b P =>
      cases P with
      | nil => simp at hlen
      | cons d A =>
        have ha := h.1 a (by simp)
        have hb := h.1 b (by simp)
        have hd := h.1 d (by simp)
        have hk : exitCarry A.reverse (1-C)≤1 :=
          exit_bound _ (1-C) (by omega)
            (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
        have hp : prefixFrame closingEven [a,b,d]
            (exitCarry A.reverse (1-C))=[6,4,c] := by
          simpa using head8_prefix [a,b,d] A (6::4::c::T) C h
        rw [head8_formula a b d _ ha hb hd hk] at hp
        simp only [List.cons.injEq] at hp
        have he : (d+exitCarry A.reverse (1-C))/10≤1 := by omega
        have hn := head8_first_two a b _ ha hb he hp.1 hp.2.1
        omega

private theorem head8_minimal_source (a b d k : Nat)
    (ha : a=1 ∨ a=10) (hb : b≤18) (hd : d≤18) (hk : k≤1)
    (h1 : (b+a/10)%10+(a+(b+(d+k)/10)/10)%10=4)
    (h2 : (d+(b+a/10)/10)%10+(b+(d+k)/10)%10=2) :
    b=12 ∧ d=9 ∧ k=0 := by
  have ha10 : a≤10 := by rcases ha with ha|ha <;> omega
  have he : (d+k)/10≤1 := by omega
  have hq : (b+(d+k)/10)/10≤1 := by omega
  have hbcase : b=3 ∨ b=12 := by
    clear h2
    rcases ha with rfl|rfl
    · simp only [Nat.reduceDiv,Nat.add_zero] at h1
      have hr : (1+(b+(d+k)/10)/10)%10=1+(b+(d+k)/10)/10 := by omega
      rw [hr] at h1
      by_cases hb10 : b<10
      · have hrb : b%10=b := Nat.mod_eq_of_lt hb10
        rw [hrb] at h1
        have hb3 : b≤3 := by omega
        have hq0 : (b+(d+k)/10)/10=0 := by omega
        rw [hq0] at h1
        exact Or.inl (by omega)
      · have hq1 : (b+(d+k)/10)/10=1 := by omega
        have hrb : b%10=b-10 := by omega
        rw [hq1,hrb] at h1
        exact Or.inr (by omega)
    · simp only [Nat.reduceDiv] at h1
      have hr : (10+(b+(d+k)/10)/10)%10=(b+(d+k)/10)/10 := by omega
      rw [hr] at h1
      by_cases hb9 : b<9
      · have hrb : (b+1)%10=b+1 := by omega
        rw [hrb] at h1
        have hb3 : b≤3 := by omega
        have hq0 : (b+(d+k)/10)/10=0 := by omega
        rw [hq0] at h1
        exact Or.inl (by omega)
      · by_cases hb_eq : b=9
        · subst b
          simp only [Nat.reduceAdd,Nat.reduceMod] at h1
          omega
        · have hq1 : (b+(d+k)/10)/10=1 := by omega
          have hrb : (b+1)%10=b-9 := by omega
          rw [hq1,hrb] at h1
          exact Or.inr (by omega)
  rcases hbcase with rfl|rfl
  · have hl : (3+a/10)/10=0 := by omega
    have hr : (3+(d+k)/10)%10=3+(d+k)/10 := by omega
    rw [hl,hr] at h2
    omega
  · have hl : (12+a/10)/10=1 := by omega
    have hr : (12+(d+k)/10)%10=2+(d+k)/10 := by omega
    rw [hl,hr] at h2
    have he0 : (d+k)/10=0 := by omega
    have hd9 : d=9 := by omega
    exact ⟨rfl,hd9,by omega⟩

private theorem head8_drop_three (a b d h L B : Nat) (A : List Nat) :
    (window (a::b::d::A) 0 h [L] [B] []).drop 3 =
      window A ((d+(b+a/10)/10)/10) h [L]
        [(d+exitCarry A.reverse h)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

private theorem neutral74_prefix642_actual_impossible (P T : List Nat)
    (C0 C1 : Nat) (hC0 : C0≤1) (hC1 : C1≤1)
    (hactual0 : exitCarry P 0=C0)
    (hactual1 : exitCarry (6::4::2::T) 1=C1)
    (hT : exitCarry T.reverse (1-C1)=0)
    (h74 : Accept (leftFrameAt 74 C0) P (6::4::2::T)) : False := by
  have hlen := accepted_length (leftFrameAt 74 C0) P (6::4::2::T)
    (head8_geometry C0) h74
  cases P with
  | nil => simp at hlen
  | cons a P =>
    cases P with
    | nil => simp at hlen
    | cons b P =>
      cases P with
      | nil => simp at hlen
      | cons d A =>
        have ha : a≤18 := h74.1 a (by simp)
        have hb : b≤18 := h74.1 b (by simp)
        have hd : d≤18 := h74.1 d (by simp)
        have hA : bounded A := fun x hx => h74.1 x (by simp [hx])
        have hk : exitCarry A.reverse (1-C0)≤1 :=
          exit_bound _ (1-C0) (by omega) (by simpa [bounded] using hA)
        have hk1 : exitCarry (b::d::A).reverse (1-C0)≤1 :=
          exit_bound _ (1-C0) (by omega)
            (fun x hx => h74.1 x (by simp [List.mem_reverse.mp hx]))
        have hp1 : prefixFrame closingEven [a]
            (exitCarry (b::d::A).reverse (1-C0))=[6] := by
          simpa using head8_prefix [a] (b::d::A) (6::4::2::T) C0 h74
        have hacase := head8_head_preimage a _ ha hk1 hp1
        have hp : prefixFrame closingEven [a,b,d]
            (exitCarry A.reverse (1-C0))=[6,4,2] := by
          simpa using head8_prefix [a,b,d] A (6::4::2::T) C0 h74
        rw [head8_formula a b d _ ha hb hd hk] at hp
        simp only [List.cons.injEq] at hp
        obtain ⟨hb12,hd9,hk0⟩ := head8_minimal_source a b d
          (exitCarry A.reverse (1-C0)) hacase hb hd hk hp.2.1 hp.2.2.1
        have hbc : (b+a/10)/10=1 := by omega
        let B : Nat := if exitCarry (a::b::d::A).reverse (1-C0)=0
          then 5 else 6
        have hsingleton (n : Nat) :
            (if n=0 then ([5] : List Nat) else [6]) =
              [if n=0 then 5 else 6] := by
          by_cases hn : n=0 <;> simp [hn]
        have hwin : window (a::b::d::A) 0 (1-C0)
            [9*(1-C0)] [B] [] = (6::4::2::T)++[9] := by
          have hw := h74.2.2.1
          by_cases hg : exitCarry (a::b::d::A).reverse (1-C0)=0
          all_goals simpa [leftFrameAt,table74,frameWindow,
            PeriodicCapGluing.leftFrame,closingEven,B,hg,hsingleton] using hw
        have hdrop := congrArg (fun W : List Nat => W.drop 3) hwin
        change (window (a::b::d::A) 0 (1-C0)
          [9*(1-C0)] [B] []).drop 3 = ((6::4::2::T)++[9]).drop 3 at hdrop
        rw [head8_drop_three] at hdrop
        simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
        rw [hbc,hd9,hk0] at hdrop
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hdrop
        have hsource : exitCarry A 1=C0 := by
          simpa only [exitCarry,Nat.add_zero,hbc,hd9,
            Nat.reduceAdd,Nat.reduceDiv] using hactual0
        have htarget : exitCarry T 0=C1 := by
          simpa only [exitCarry,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using hactual1
        apply neutral_actual_zero_latch_impossible A C0 C1 hC0 hC1 hA hsource
        · rw [hdrop,exit_append,htarget]
          simp only [exitCarry]
          omega
        · exact hk0
        · rw [hdrop,List.reverse_append,exit_append]
          have hnine : (9+(1-C1))/10=1-C1 := by omega
          simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,
            exitCarry,hnine] using hT

/-- The same actual incoming pair rules out the equality case in the
original head-eight second-cell bound. Both real forward exits are kept. -/
theorem neutral_closing_head8_second_strict (P Z T : List Nat)
    (C0 C1 y : Nat) (hC0 : C0≤1) (hC1 : C1≤1)
    (hactual0 : exitCarry P 0=C0) (hactual1 : exitCarry Z 1=C1)
    (h74 : Accept (leftFrameAt 74 C0) P Z)
    (h75 : Accept (leftFrameAt 75 C1) Z (8::y::T)) : 5≤y := by
  obtain ⟨A,rfl,b,g,w⟩ := head8_cut Z (8::y::T) C1 hC1 h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun z hz => b z (by simp [hz])
    have hA := exit_bound A.reverse (1-C1) (by omega) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=4 := by omega
    have hg : exitCarry A.reverse (1-C1)=0 := by omega
    subst a
    have wt : y::T=NeutralRunInverse.aligned A 0 (1-C1)++[9] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil =>
      simp [NeutralRunInverse.aligned,digits] at wt
      omega
    | cons c C =>
      have hc := neutral74_prefix64_lower P C C0 c h74
      have bc := bA c (by simp)
      have bC : bounded C := fun z hz => bA z (by simp [hz])
      have hC := exit_bound C.reverse (1-C1) (by omega) (by simpa [bounded] using bC)
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      by_cases hgood : 5≤y
      · exact hgood
      apply False.elim
      have hc2 : c=2 := by omega
      have hgC : exitCarry C.reverse (1-C1)=0 := by omega
      subst c
      exact neutral74_prefix642_actual_impossible P C C0 C1 hC0 hC1
        hactual0 hactual1 hgC h74

/-- At each independent actual lap root, head8 forces second>=5.
The free width and remaining tail are arbitrary, including a nil tail. -/
theorem leftCaps228_head8_second_strict (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (y : Nat) (T : List Nat)
    (hroot : P (76*k.val)=8::y::T) : 5≤y := by
  let s : Nat := (76*k.val+226)%228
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
  have h75' : Accept (leftFrameAt 75 (leftCarry (P (s+1)) (s+1)))
      (P (s+1)++[9,9]) (8::y::(T++[9,9])) := by
    simpa only [List.cons_append] using h75
  exact neutral_closing_head8_second_strict (P s++[9,9])
    (P (s+1)++[9,9]) (T++[9,9]) (leftCarry (P s) s)
    (leftCarry (P (s+1)) (s+1)) y hC0 hC1 hactual0 hactual1 h74 h75'

#print axioms neutral_closing_head8_second_strict
#print axioms leftCaps228_head8_second_strict
end NeutralNineLeftOpening
