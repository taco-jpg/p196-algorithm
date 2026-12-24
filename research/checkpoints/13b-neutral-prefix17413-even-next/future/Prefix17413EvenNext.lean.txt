import P196.NeutralNineLeftOpening.Prefix174135Boundary
import P196.N228ClosingPrefix174.FifthEven
import Lean

/-!
A necessary even-fourth bound for the actual neutral LEFT caps.
Only already checked scalar prefix implications are reused. The physical
source and its true reverse suffix inlet are shared across both columns.
The final two synthetic nines supply a sixth target cell even when the
free suffix is empty; no free-width lower bound is introduced.
-/
namespace NeutralNineLeftOpening
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false

private theorem even_next_geometry :
    ∀ C : Nat, Geometry (leftFrameAt 74 C) := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral_even_geometry
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem even_next_prefix :
    ∀ (A B Z : List Nat) (C : Nat),
      Accept (leftFrameAt 74 C) (A++B) Z →
      prefixFrame closingEven A (exitCarry B.reverse (1-C)) =
        (Z++[9]).take A.length := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral_even_prefix
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem even_next_source :
    ∀ (P T : List Nat) (C : Nat),
      Accept (leftFrameAt 74 C) P (6::8::12::T) →
      ∃ a b c A, P=a::b::c::A ∧
        (a=1 ∨ a=10) ∧ (b=7 ∨ b=16) ∧ (c=5 ∨ c=14) := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral74_source_three
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem even_next_odd_cut :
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

private theorem even_next_preimages :
    ∀ (c d e p : Nat),
      (c=5 ∨ c=14) → d≤18 → e≤18 → p≤1 →
      (d+c/10)%10+(c+(d+(e+p)/10)/10)%10=6 →
      let v := (e+(d+c/10)/10)%10+(d+(e+p)/10)%10
      2≤v → v≤9 → e+1=v ∨ e=v+8 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix174.FifthEven
      `N228ClosingPrefix174.even_preimages
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem even_next_lower :
    ∀ (e f l k v : Nat),
      e≤18 → f≤18 → l≤1 → k≤1 → 2≤v → v≤9 →
      (e+1=v ∨ e=v+8) →
      v≤(f+(e+l)/10)%10+(e+(f+k)/10)%10+2 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix174.FifthEven
      `N228ClosingPrefix174.next_lower
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem even_next_six_formula :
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

private theorem neutral74_next_lower (P T : List Nat) (C v s : Nat)
    (hv : 2≤v) (hv9 : v≤9)
    (h : Accept (leftFrameAt 74 C) P (6::8::12::6::v::s::T)) :
    v≤s+2 := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := even_next_source P (6::v::s::T) C h
  have hlen := accepted_length (leftFrameAt 74 C) (a::b::c::A)
    (6::8::12::6::v::s::T) (even_next_geometry C) h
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
        have hld : (d+c/10)/10≤1 := by
          rcases hc with hc|hc <;> omega
        have hp : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse (1-C))=[6,8,12,6,v,s] := by
          simpa using even_next_prefix [a,b,c,d,e,f] F
            (6::8::12::6::v::s::T) C h
        have hform := even_next_six_formula a b c d e f (exitCarry F.reverse (1-C))
        rw [hp,hlow] at hform
        change [6,v,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse (1-C))/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse (1-C))/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse (1-C))/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        have hpre := even_next_preimages c d e ((f+exitCarry F.reverse (1-C))/10)
          hc hd he (by omega) hform.1.symm
        dsimp only at hpre
        rw [←hform.2.1] at hpre
        have hn := even_next_lower e f ((d+c/10)/10)
          (exitCarry F.reverse (1-C)) v he hf hld hk hv hv9 (hpre hv hv9)
        rw [←hform.2.2.1] at hn
        exact hn

/-- The adjacent even fourth and fifth coefficients use the same actual
middle word and reverse inlet. A sixth padded target cell is explicit. -/
theorem neutral_closing17413_even_next (P Z T : List Nat)
    (C0 C1 v w u : Nat) (hC1 : C1≤1) (hv : 2≤v) (hv9 : v≤9)
    (h74 : Accept (leftFrameAt 74 C0) P Z)
    (h75 : Accept (leftFrameAt 75 C1) Z (17::4::13::(2*v)::w::u::T)) :
    2*v≤w+4 := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := even_next_odd_cut Z ((2*v)::w::u::T) C1 hC1 h75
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
    have hgE : exitCarry E.reverse (1-C1)=0 := by omega
    subst e
    have hvdiv : v/10=0 := by omega
    have wE : w::u::T=NeutralRunInverse.aligned E 0 (1-C1)++[9] := by
      simpa only [exitCarry,Nat.add_zero,hvdiv] using wD.2
    cases E with
    | nil => simp [NeutralRunInverse.aligned,digits] at wE
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse (1-C1) (by omega) (by simpa [bounded] using bF)
      have hnext := neutral74_next_lower P F C0 v f hv hv9 h74
      rw [high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      omega

/-- The original two synthetic nines retain this bound for every free
tail, including an empty tail, at each independent root0/76/152. -/
theorem leftCaps228_prefix17413_even_next (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (v w : Nat) (T : List Nat)
    (hv : 2≤v) (hv9 : v≤9)
    (hroot : P (76*k.val)=[17,4,13,2*v,w]++T) : 2*v≤w+4 := by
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
      (P (s+1)++[9,9]) (17::4::13::(2*v)::w::(T++[9,9])) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h75
  obtain ⟨u,U,hTail⟩ : ∃ (u : Nat) (U : List Nat), T++[9,9]=u::U := by
    cases T with
    | nil => exact ⟨9,[9],rfl⟩
    | cons u U => exact ⟨u,U++[9,9],rfl⟩
  rw [hTail] at h75'
  exact neutral_closing17413_even_next (P s++[9,9])
    (P (s+1)++[9,9]) U (leftCarry (P s) s)
    (leftCarry (P (s+1)) (s+1)) v w u hC1 hv hv9 h74 h75'

#print axioms neutral_closing17413_even_next
#print axioms leftCaps228_prefix17413_even_next
end NeutralNineLeftOpening
