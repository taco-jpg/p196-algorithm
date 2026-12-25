import P196.NeutralNineLeftOpening.Prefix17413OddNineSource
import Lean

/-!
An incoming odd-nine word retains a constraint on the sixth coefficient
of the SAME preceding even word. Both suffixes and their true forward
exits remain attached to the original two rows. This is a necessary
two-row relation, not a fifth-nine exclusion or a cap construction.
-/
namespace NeutralNineLeftOpening
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false

private theorem nine_predecessor_geometry :
    ∀ C : Nat, Geometry (leftFrameAt 74 C) := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral_even_geometry
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem nine_predecessor_prefix :
    ∀ (A B Z : List Nat) (C : Nat),
      Accept (leftFrameAt 74 C) (A++B) Z →
      prefixFrame closingEven A (exitCarry B.reverse (1-C)) =
        (Z++[9]).take A.length := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral_even_prefix
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem nine_predecessor_source_three :
    ∀ (P T : List Nat) (C : Nat),
      Accept (leftFrameAt 74 C) P (6::8::12::T) →
      ∃ a b c A, P=a::b::c::A ∧
        (a=1 ∨ a=10) ∧ (b=7 ∨ b=16) ∧ (c=5 ∨ c=14) := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral74_source_three
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem nine_predecessor_even_preimages :
    ∀ (c d e p : Nat),
      (c=5 ∨ c=14) → d≤18 → e≤18 → p≤1 →
      (d+c/10)%10+(c+(d+(e+p)/10)/10)%10=6 →
      let v := (e+(d+c/10)/10)%10+(d+(e+p)/10)%10
      2≤v → v≤9 → e+1=v ∨ e=v+8 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix174.FifthEven
      `N228ClosingPrefix174.even_preimages
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem nine_predecessor_six_formula :
    ∀ (a b c d e g k : Nat),
      (prefixFrame closingEven [a,b,c,d,e,g] k).drop 3 =
        [(d+(c+(b+a/10)/10)/10)%10+
            (c+(d+(e+(g+k)/10)/10)/10)%10,
         (e+(d+(c+(b+a/10)/10)/10)/10)%10+
            (d+(e+(g+k)/10)/10)%10,
         (g+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
            (e+(g+k)/10)%10] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix174.OddNext
      `N228ClosingPrefix174.odd_six_formula
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

/-- Away from the two endpoint outputs, the same sixth coefficient
satisfies one of two sum equations. No finite table is introduced. -/
private theorem nine_interior_predecessor_sum (e g l k v f : Nat)
    (he : e≤18) (hg : g≤18) (hl : l≤1) (hk : k≤1)
    (hv : 2≤v) (hv8 : v≤8)
    (hp : e+1=v ∨ e=v+8)
    (hout : (g+(e+l)/10)%10+(e+(g+k)/10)%10=f)
    (hmin : v<f+2) (hmax : f<v+9) :
    g+v=f+1 ∨ g+v=f+10 := by
  have hq : (g+k)/10≤1 := by omega
  rcases hp with hp|hp
  · have hlow : (e+l)/10=0 := by omega
    have hhigh : (e+(g+k)/10)%10=e+(g+k)/10 := by omega
    rw [hlow,Nat.add_zero,hhigh] at hout
    by_cases hsmall : g<10
    · have hmod : g%10=g := Nat.mod_eq_of_lt hsmall
      rw [hmod] at hout
      have hq0 : (g+k)/10=0 := by omega
      exact Or.inl (by omega)
    · have hq1 : (g+k)/10=1 := by omega
      have hmod : g%10+10=g := by omega
      exact Or.inr (by omega)
  · have hlow : (e+l)/10=1 := by omega
    have hhigh : (e+(g+k)/10)%10+2=v+(g+k)/10 := by omega
    rw [hlow] at hout
    by_cases hsmall : g≤8
    · have hq0 : (g+k)/10=0 := by omega
      have hmod : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hout
      exact Or.inl (by omega)
    · by_cases hnine : g=9
      · subst g
        have hqk : (9+k)/10=k := by omega
        simp only [Nat.reduceAdd,Nat.reduceMod,hqk] at hout hhigh
        exact Or.inr (by omega)
      · have hq1 : (g+k)/10=1 := by omega
        have hmod : (g+1)%10+9=g := by omega
        exact Or.inr (by omega)

/-- The same incoming neutral even row has a coupled fifth/sixth
preimage. Its untouched suffix retains the actual forward exit. -/
theorem neutral74_odd_nine_predecessor (P F : List Nat) (C v f : Nat)
    (hC : C≤1) (hv : 2≤v) (hv8 : v≤8)
    (hf : f=9 ∨ (f=14 ∧ 6≤v))
    (hactual : exitCarry P 0=C)
    (h74 : Accept (leftFrameAt 74 C) P (6::8::12::6::v::f::F)) :
    ∃ (a b c d e g : Nat) (A : List Nat),
      P=[a,b,c,d,e,g]++A ∧ bounded A ∧
      (a=1 ∨ a=10) ∧ (b=7 ∨ b=16) ∧ (c=5 ∨ c=14) ∧
      (e+1=v ∨ e=v+8) ∧ (g+v=f+1 ∨ g+v=f+10) ∧
      exitCarry A (exitCarry [a,b,c,d,e,g] 0)=C := by
  obtain ⟨a,b,c,B,rfl,haCase,hbCase,hc⟩ :=
    nine_predecessor_source_three P (6::v::f::F) C h74
  have hlen := accepted_length (leftFrameAt 74 C) (a::b::c::B)
    (6::8::12::6::v::f::F) (nine_predecessor_geometry C) h74
  cases B with
  | nil => simp at hlen
  | cons d D =>
    cases D with
    | nil => simp at hlen
    | cons e E =>
      cases E with
      | nil => simp at hlen
      | cons g A =>
        have ha : a≤18 := h74.1 a (by simp)
        have hb : b≤18 := h74.1 b (by simp)
        have hd : d≤18 := h74.1 d (by simp)
        have he : e≤18 := h74.1 e (by simp)
        have hg : g≤18 := h74.1 g (by simp)
        have hA : bounded A := fun x hx => h74.1 x (by simp [hx])
        have hk : exitCarry A.reverse (1-C)≤1 :=
          exit_bound _ (1-C) (by omega) (by simpa [bounded] using hA)
        have hab : (b+a/10)/10≤1 := by omega
        have hlow : (c+(b+a/10)/10)/10=c/10 := by
          rcases hc with hc|hc <;> omega
        have hld : (d+c/10)/10≤1 := by
          rcases hc with hc|hc <;> omega
        have hp : prefixFrame closingEven [a,b,c,d,e,g]
            (exitCarry A.reverse (1-C))=[6,8,12,6,v,f] := by
          simpa using nine_predecessor_prefix [a,b,c,d,e,g] A
            (6::8::12::6::v::f::F) C h74
        have hform := nine_predecessor_six_formula a b c d e g
          (exitCarry A.reverse (1-C))
        rw [hp,hlow] at hform
        change [6,v,f] =
          [(d+c/10)%10+(c+(d+(e+(g+exitCarry A.reverse (1-C))/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(g+exitCarry A.reverse (1-C))/10)/10)%10,
           (g+(e+(d+c/10)/10)/10)%10+(e+(g+exitCarry A.reverse (1-C))/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        have hq : (g+exitCarry A.reverse (1-C))/10≤1 := by omega
        have hpre0 := nine_predecessor_even_preimages c d e
          ((g+exitCarry A.reverse (1-C))/10) hc hd he hq hform.1.symm
        dsimp only at hpre0
        rw [←hform.2.1] at hpre0
        have hpre : e+1=v ∨ e=v+8 := hpre0 hv (by omega)
        have hmin : v<f+2 := by rcases hf with hf|⟨hf,hv6⟩ <;> omega
        have hmax : f<v+9 := by rcases hf with hf|⟨hf,hv6⟩ <;> omega
        have hsum := nine_interior_predecessor_sum e g ((d+c/10)/10)
          (exitCarry A.reverse (1-C)) v f he hg hld hk hv hv8 hpre
          hform.2.2.1.symm hmin hmax
        refine ⟨a,b,c,d,e,g,A,rfl,hA,haCase,hbCase,hc,hpre,hsum,?_⟩
        have hx : exitCarry ([a,b,c,d,e,g]++A) 0=C := hactual
        rw [exit_append] at hx
        exact hx

/-- At each actual independent root, an odd-nine opening retains
the same preceding two words and both physical suffix forward exits. -/
theorem leftCaps228_prefix17413_odd_nine_predecessor
    (P : Nat → List Nat) (hL : LeftCaps228 P)
    (k : Fin 3) (v : Nat) (T : List Nat)
    (hv : 2≤v) (hv8 : v≤8)
    (hroot : P (76*k.val)=[17,4,13,2*v+1,9]++T) :
    let s : Nat := (76*k.val+226)%228
    ∃ (a b c d e g f : Nat) (A F : List Nat),
      P s++[9,9]=[a,b,c,d,e,g]++A ∧
      P (s+1)++[9,9]=[6,8,12,6,v,f]++F ∧
      bounded A ∧ bounded F ∧
      (a=1 ∨ a=10) ∧ (b=7 ∨ b=16) ∧ (c=5 ∨ c=14) ∧
      (e+1=v ∨ e=v+8) ∧ (g+v=f+1 ∨ g+v=f+10) ∧
      exitCarry A (exitCarry [a,b,c,d,e,g] 0)=leftCarry (P s) s ∧
      exitCarry F (f/10)=leftCarry (P (s+1)) (s+1) ∧
      exitCarry F.reverse (1-leftCarry (P (s+1)) (s+1))=1 ∧
      (f=9 ∨ (f=14 ∧ 6≤v)) := by
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have he0 := hL s hs
  have he1 := hL (s+1) hs1
  have hC0 : leftCarry (P s) s≤1 :=
    exit_bound _ _ (low_in_bound s) he0.1
  have hactual0 : exitCarry (P s++[9,9]) 0=leftCarry (P s) s := by
    simp only [leftCarry,hm,table74,closingEven]
  have hactual1 : exitCarry (P (s+1)++[9,9]) 1=
      leftCarry (P (s+1)) (s+1) := by
    simp only [leftCarry,hm1,table75,closingOdd]
  have h74 : Accept (leftFrameAt 74 (leftCarry (P s) s))
      (P s++[9,9]) (P (s+1)++[9,9]) := by
    simpa only [leftFrameAt,hm,Nat.reduceMod,Nat.mod_eq_of_lt hs1] using he0
  have hin := leftCaps228_prefix17413_odd_nine_source P hL k v T hv hv8 hroot
  change ∃ (f : Nat) (F : List Nat),
    P (s+1)++[9,9]=[6,8,12,6,v,f]++F ∧ bounded F ∧
    exitCarry F.reverse (1-leftCarry (P (s+1)) (s+1))=1 ∧
    (f=9 ∨ (f=14 ∧ 6≤v)) at hin
  obtain ⟨f,F,hZ,hF,hreverse,hf⟩ := hin
  have h74' : Accept (leftFrameAt 74 (leftCarry (P s) s))
      (P s++[9,9]) (6::8::12::6::v::f::F) := by
    simpa only [hZ,List.cons_append,List.nil_append] using h74
  obtain ⟨a,b,c,d,e,g,A,hP,hA,ha,hb,hc,hpre,hsum,hcarry⟩ :=
    neutral74_odd_nine_predecessor (P s++[9,9]) F (leftCarry (P s) s)
      v f hC0 hv hv8 hf hactual0 h74'
  have hforward : exitCarry F (f/10)=leftCarry (P (s+1)) (s+1) := by
    have hh := hactual1
    rw [hZ] at hh
    have hv0 : v/10=0 := Nat.div_eq_of_lt (by omega)
    simpa only [List.cons_append,List.nil_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,hv0] using hh
  exact ⟨a,b,c,d,e,g,f,A,F,hP,hZ,hA,hF,ha,hb,hc,hpre,hsum,
    hcarry,hforward,hreverse,hf⟩

#print axioms neutral74_odd_nine_predecessor
#print axioms leftCaps228_prefix17413_odd_nine_predecessor
end NeutralNineLeftOpening
