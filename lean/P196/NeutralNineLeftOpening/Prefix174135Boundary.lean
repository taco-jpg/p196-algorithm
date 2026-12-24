import P196.NeutralNineLeftOpening.Prefix174135Low
import P196.NeutralNineLeftOpening.Prefix1741359
import Lean

/-!
A physical closing-prefix consequence for the actual neutral LEFT caps.
Only prefix algebra from the accepted original closing modules is reused:
their original RIGHT border and First228 closing assumptions are not used.
The same two actual incoming edges give w = 9 or w <= 3. The independently
accepted neutral opening exclusions then leave exactly w = 3.
-/
namespace NeutralNineLeftOpening
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false

-- These aliases reuse the accepted declarations, including the old finite
-- three-column certificate. No scalar table or original query is repeated.
private theorem reused_head_preimage :
    ∀ (a k : Nat), a≤18 → k≤1 →
      prefixFrame closingEven [a] k=[6] → a=1 ∨ a=10 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix174.Core
      `N228ClosingPrefix174.head_preimage
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem reused_source_three :
    ∀ a : Fin 2, ∀ b c : Fin 19, ∀ k : Fin 2,
      prefixFrame closingEven
        [if a.val=0 then 1 else 10,b.val,c.val] k.val=[6,8,12] →
      (b.val=7 ∨ b.val=16) ∧ (c.val=5 ∨ c.val=14) := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix174.Core
      `N228ClosingPrefix174.source_three_checked
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem reused_next_upper :
    ∀ (c d e f k v : Nat),
      (c=5 ∨ c=14) → d≤18 → e≤18 → f≤18 → k≤1 → 2≤v →
      (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=6 →
      (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=v →
      (f+(e+(d+c/10)/10)/10)%10+(e+(f+k)/10)%10≤v+9 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix174.OddNext
      `N228ClosingPrefix174.odd_next_upper
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem reused_six_formula :
    ∀ (a b c d e f k : Nat),
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix174.OddNext
      `N228ClosingPrefix174.odd_six_formula
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem neutral_even_geometry (C : Nat) :
    Geometry (leftFrameAt 74 C) := by
  change Geometry (PeriodicCapGluing.leftFrame closingEven
    (1-C) (9*(1-C)) (9*C) 9)
  simp [Geometry,PeriodicCapGluing.leftFrame,closingEven]

/-- Synthetic padding changes the right boundary and actual reverse inlet,
but leaves this original prefix operator unchanged. -/
private theorem neutral_even_prefix (A B Z : List Nat) (C : Nat)
    (h : Accept (leftFrameAt 74 C) (A++B) Z) :
    prefixFrame closingEven A (exitCarry B.reverse (1-C)) =
      (Z++[9]).take A.length := by
  have hp := take_window_prefix (leftFrameAt 74 C) A B
  have hw := h.2.2.1
  change frameWindow (leftFrameAt 74 C) (A++B)=Z++[9] at hw
  rw [hw] at hp
  exact hp.symm

private theorem neutral74_source_three (P T : List Nat) (C : Nat)
    (h : Accept (leftFrameAt 74 C) P (6::8::12::T)) :
    ∃ a b c A, P=a::b::c::A ∧
      (a=1 ∨ a=10) ∧ (b=7 ∨ b=16) ∧ (c=5 ∨ c=14) := by
  have hlen := accepted_length (leftFrameAt 74 C) P (6::8::12::T)
    (neutral_even_geometry C) h
  cases P with
  | nil => simp at hlen
  | cons a P =>
    cases P with
    | nil => simp at hlen
    | cons b P =>
      cases P with
      | nil => simp at hlen
      | cons c A =>
        have ha := h.1 a (by simp)
        have hb := h.1 b (by simp)
        have hc := h.1 c (by simp)
        have hk : exitCarry (b::c::A).reverse (1-C)≤1 :=
          exit_bound _ (1-C) (by omega)
            (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
        have hp1 : prefixFrame closingEven [a]
            (exitCarry (b::c::A).reverse (1-C))=[6] := by
          simpa using neutral_even_prefix [a] (b::c::A) (6::8::12::T) C h
        have ah := reused_head_preimage a _ ha hk hp1
        have hr : exitCarry A.reverse (1-C)≤1 :=
          exit_bound _ (1-C) (by omega)
            (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
        have hp : prefixFrame closingEven [a,b,c]
            (exitCarry A.reverse (1-C))=[6,8,12] := by
          simpa using neutral_even_prefix [a,b,c] A (6::8::12::T) C h
        refine ⟨a,b,c,A,rfl,ah,?_⟩
        rcases ah with rfl|rfl
        · exact reused_source_three ⟨0,by decide⟩ ⟨b,by omega⟩
            ⟨c,by omega⟩ ⟨exitCarry A.reverse (1-C),by omega⟩ hp
        · exact reused_source_three ⟨1,by decide⟩ ⟨b,by omega⟩
            ⟨c,by omega⟩ ⟨exitCarry A.reverse (1-C),by omega⟩ hp

private theorem neutral74_next_upper (P T : List Nat) (C v s : Nat)
    (hv : 2≤v) (hv9 : v≤9)
    (h : Accept (leftFrameAt 74 C) P (6::8::12::6::v::s::T)) :
    s≤v+9 := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := neutral74_source_three P (6::v::s::T) C h
  have hlen := accepted_length (leftFrameAt 74 C) (a::b::c::A)
    (6::8::12::6::v::s::T) (neutral_even_geometry C) h
  cases A with
  | nil => simp at hlen
  | cons d D =>
    cases D with
    | nil => simp at hlen
    | cons e E =>
      cases E with
      | nil => simp at hlen
      | cons f F =>
        have ha : a≤18 := h.1 a (by simp)
        have hb : b≤18 := h.1 b (by simp)
        have hd : d≤18 := h.1 d (by simp)
        have he : e≤18 := h.1 e (by simp)
        have hf : f≤18 := h.1 f (by simp)
        have hk : exitCarry F.reverse (1-C)≤1 :=
          exit_bound _ (1-C) (by omega)
            (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
        have hab : (b+a/10)/10≤1 := by omega
        have hlow : (c+(b+a/10)/10)/10=c/10 := by
          rcases hc with hc|hc <;> omega
        have hp : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse (1-C))=[6,8,12,6,v,s] := by
          simpa using neutral_even_prefix [a,b,c,d,e,f] F
            (6::8::12::6::v::s::T) C h
        have hform := reused_six_formula a b c d e f (exitCarry F.reverse (1-C))
        rw [hp,hlow] at hform
        change [6,v,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse (1-C))/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse (1-C))/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse (1-C))/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        have hn := reused_next_upper c d e f (exitCarry F.reverse (1-C)) v
          hc hd he hf hk hv hform.1.symm hform.2.1.symm
        rw [←hform.2.2.1] at hn
        exact hn

/-- The two synthetic right columns sum to9. The prefix guard still fixes
the true reverse exit to0; the reverse inlet is the actual1-C. -/
private theorem neutral75_raw (Q Z : List Nat) (C : Nat) (hC : C≤1) :
    Accept (leftFrameAt 75 C) Q Z ↔
      bounded Q ∧ exitCarry Q.reverse (1-C)=0 ∧
      NeutralRunInverse.aligned Q 1 (1-C)++[9]=13::Z := by
  change Accept (PeriodicCapGluing.leftFrame closingOdd
    (1-C) (9*(1-C)) (9*C) 9) Q Z ↔ _
  have hc : C=0 ∨ C=1 := by omega
  rcases hc with rfl|rfl
  · by_cases hh : exitCarry Q.reverse 1=0 <;>
      simp [Accept,frameWindow,PeriodicCapGluing.leftFrame,closingOdd,
        odd_window,hh]
  · by_cases hh : exitCarry Q.reverse 0=0 <;>
      simp [Accept,frameWindow,PeriodicCapGluing.leftFrame,closingOdd,
        odd_window,hh]

private theorem neutral75_cut (Q Z : List Nat) (C : Nat) (hC : C≤1)
    (h : Accept (leftFrameAt 75 C) Q Z) :
    ∃ A, Q=6::A ∧ bounded A ∧ exitCarry A.reverse (1-C)=0 ∧
      Z=NeutralRunInverse.aligned A 0 (1-C)++[9] := by
  obtain ⟨b,h,w⟩ := (neutral75_raw Q Z C hC).mp h
  cases Q with
  | nil => simp [NeutralRunInverse.aligned,digits] at w
  | cons x A =>
    have bx := b x (by simp)
    have ba : bounded A := fun z hz => b z (by simp [hz])
    have g := exit_bound A.reverse (1-C) (by omega) (by simpa [bounded] using ba)
    rw [high_cons] at h
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have hx : x=6 := by omega
    have hg : exitCarry A.reverse (1-C)=0 := by omega
    subst x
    refine ⟨A,rfl,ba,hg,?_⟩
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using w.2.symm

private theorem neutral75_prefix17413_cut (Z T : List Nat) (C : Nat) (hC : C≤1)
    (h75 : Accept (leftFrameAt 75 C) Z (17::4::13::T)) :
    ∃ D, Z=6::8::12::6::D ∧ bounded D ∧ exitCarry D.reverse (1-C)=0 ∧
      T=NeutralRunInverse.aligned D 0 (1-C)++[9] := by
  obtain ⟨A,rfl,b,g,w⟩ := neutral75_cut Z (17::4::13::T) C hC h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun x hx => b x (by simp [hx])
    have hA := exit_bound A.reverse (1-C) (by omega) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=8 := by omega
    have hg : exitCarry A.reverse (1-C)=1 := by omega
    subst a
    have wt : 4::13::T=NeutralRunInverse.aligned A 0 (1-C)++[9] := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil => simp [NeutralRunInverse.aligned,digits] at wt
    | cons c B =>
      have bc := bA c (by simp)
      have bB : bounded B := fun x hx => bA x (by simp [hx])
      have hB := exit_bound B.reverse (1-C) (by omega) (by simpa [bounded] using bB)
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=12 := by omega
      have hgB : exitCarry B.reverse (1-C)=0 := by omega
      subst c
      have wB : 13::T=NeutralRunInverse.aligned B 1 (1-C)++[9] := by
        simpa only [Nat.reduceAdd,Nat.reduceDiv] using wt.2
      cases B with
      | nil => simp [NeutralRunInverse.aligned,digits] at wB
      | cons d D =>
        have bd := bB d (by simp)
        have bD : bounded D := fun x hx => bB x (by simp [hx])
        have hD := exit_bound D.reverse (1-C) (by omega) (by simpa [bounded] using bD)
        rw [high_cons] at hgB
        rw [aligned_cons] at wB
        simp only [List.cons_append,List.cons.injEq] at wB
        have hd : d=6 := by omega
        have hgD : exitCarry D.reverse (1-C)=0 := by omega
        subst d
        refine ⟨D,rfl,bD,hgD,?_⟩
        simpa only [Nat.reduceAdd,Nat.reduceDiv] using wB.2

private theorem neutral_closing174135_bound (P Z T : List Nat)
    (C0 C1 w : Nat) (hC1 : C1≤1)
    (h74 : Accept (leftFrameAt 74 C0) P Z)
    (h75 : Accept (leftFrameAt 75 C1) Z (17::4::13::5::w::T)) :
    w=9 ∨ w≤3 := by
  obtain ⟨D,rfl,bD,gD,wD⟩ :=
    neutral75_prefix17413_cut Z (5::w::T) C1 hC1 h75
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits] at wD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse (1-C1) (by omega) (by simpa [bounded] using bE)
    rw [high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=2 := by omega
    have hgE : exitCarry E.reverse (1-C1)=1 := by omega
    subst e
    have wE : w::T=NeutralRunInverse.aligned E 0 (1-C1)++[9] := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using wD.2
    cases E with
    | nil =>
      simp [NeutralRunInverse.aligned,digits] at wE
      exact Or.inl wE.1
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse (1-C1) (by omega) (by simpa [bounded] using bF)
      have hn := neutral74_next_upper P F C0 2 f (by decide) (by decide) h74
      rw [high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      by_cases hf : f=9
      · left
        omega
      · right
        omega

/-- The original74/75 incoming edges at each independent lap root force
this candidate set. The source and target words need no width assumption. -/
theorem leftCaps228_prefix174135_fifth_candidates (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (w : Nat) (T : List Nat)
    (hroot : P (76*k.val)=[17,4,13,5,w]++T) :
    w=9 ∨ w≤3 := by
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hL s hs
  have he1 := hL (s+1) hs1
  have hC1 : leftCarry (P (s+1)) (s+1)≤1 :=
    exit_bound _ _ (low_in_bound (s+1)) he1.1
  have h74 : Accept (leftFrameAt 74 (leftCarry (P s) s))
      (P s++[9,9]) (P (s+1)++[9,9]) := by
    simpa only [leftFrameAt,hm,Nat.reduceMod,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept (leftFrameAt 75 (leftCarry (P (s+1)) (s+1)))
      (P (s+1)++[9,9]) (P (76*k.val)++[9,9]) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [leftFrameAt,hm1,Nat.reduceMod,ha,hz] using he1
  rw [hroot] at h75
  have h75' : Accept (leftFrameAt 75 (leftCarry (P (s+1)) (s+1)))
      (P (s+1)++[9,9]) (17::4::13::5::w::(T++[9,9])) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h75
  exact neutral_closing174135_bound (P s++[9,9]) (P (s+1)++[9,9])
    (T++[9,9]) (leftCarry (P s) s) (leftCarry (P (s+1)) (s+1)) w hC1 h74 h75'

/-- Accepted neutral opening certificates eliminate the low and nine
alternatives. This is a necessary fifth coefficient, not an exclusion of3. -/
theorem leftCaps228_prefix174135_fifth_eq_three (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (w : Nat) (T : List Nat)
    (hroot : P (76*k.val)=[17,4,13,5,w]++T) :
    w=3 := by
  rcases leftCaps228_prefix174135_fifth_candidates P hL k w T hroot with h9|h3
  · subst w
    exact False.elim (leftCaps228_no_prefix1741359 P hL k T hroot)
  · have hnot : ¬w≤2 := by
      intro h2
      exact leftCaps228_no_prefix174135_low P hL k w T h2 hroot
    omega

#print axioms leftCaps228_prefix174135_fifth_candidates
#print axioms leftCaps228_prefix174135_fifth_eq_three
end NeutralNineLeftOpening
