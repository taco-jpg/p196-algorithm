import P196.NeutralNineLeftOpening.Prefix174135Boundary
import P196.N228ClosingPrefix174.FifthEven
import P196.NeutralNineLeftOpening.Prefix17413EvenNext
import Lean

/-!
Strict even-fourth constraint for the actual neutral LEFT caps.
Equality in the accepted adjacent lower bound forces a complementary
zero latch across the same finite suffix. Both actual forward exits are
retained. No fixed carry schedule, RIGHT cap, or width bound is assumed.
-/
namespace NeutralNineLeftOpening
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge NeutralNineLeftCharge

set_option autoImplicit false
set_option Elab.async false

private theorem even_strict_geometry :
    ∀ C : Nat, Geometry (leftFrameAt 74 C) := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral_even_geometry
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem even_strict_prefix :
    ∀ (A B Z : List Nat) (C : Nat),
      Accept (leftFrameAt 74 C) (A++B) Z →
      prefixFrame closingEven A (exitCarry B.reverse (1-C)) =
        (Z++[9]).take A.length := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral_even_prefix
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem even_strict_source :
    ∀ (P T : List Nat) (C : Nat),
      Accept (leftFrameAt 74 C) P (6::8::12::T) →
      ∃ a b c A, P=a::b::c::A ∧
        (a=1 ∨ a=10) ∧ (b=7 ∨ b=16) ∧ (c=5 ∨ c=14) := by
  run_tac
    let n := Lean.mkPrivateNameCore
      `P196.NeutralNineLeftOpening.Prefix174135Boundary
      `NeutralNineLeftOpening.neutral74_source_three
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem even_strict_odd_cut :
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

private theorem even_strict_preimages :
    ∀ (c d e p : Nat),
      (c=5 ∨ c=14) → d≤18 → e≤18 → p≤1 →
      (d+c/10)%10+(c+(d+(e+p)/10)/10)%10=6 →
      let v := (e+(d+c/10)/10)%10+(d+(e+p)/10)%10
      2≤v → v≤9 → e+1=v ∨ e=v+8 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix174.FifthEven
      `N228ClosingPrefix174.even_preimages
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem even_strict_six_formula :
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

private theorem even_strict_middle_lower :
    ∀ (P T : List Nat) (C v s : Nat), 2≤v → v≤9 →
      Accept (leftFrameAt 74 C) P (6::8::12::6::v::s::T) →
      v≤s+2 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineLeftOpening.Prefix17413EvenNext
      `NeutralNineLeftOpening.neutral74_next_lower
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem even_strict_drop_six (a b c d e f h L B : Nat) (F : List Nat) :
    (window (a::b::c::d::e::f::F) 0 h [L] [B] []).drop 6 =
      window F ((f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10) h [L]
        [(f+exitCarry F.reverse h)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

/-- The complementary reverse-zero latch also has no finite terminus.
The source low inlet is1 and the target low inlet is0; neither actual
forward exit is replaced by a guessed carry. -/
theorem neutral_actual_zero_latch_impossible (A : List Nat) :
    ∀ C0 C1 : Nat, C0≤1 → C1≤1 → bounded A →
      exitCarry A 1=C0 →
      exitCarry (window A 1 (1-C0) [9*(1-C0)] [9] []) 0=C1 →
      exitCarry A.reverse (1-C0)=0 →
      exitCarry (window A 1 (1-C0) [9*(1-C0)] [9] []).reverse (1-C1)=0 →
      False := by
  induction A with
  | nil =>
    intro C0 C1 hC0 hC1 hA hlo hzo hhi hzi
    have hc0 : C0=1 := by simpa only [exitCarry] using hlo.symm
    subst C0
    have hc1 : C1=0 := by simpa [window,digits,exitCarry] using hzo.symm
    subst C1
    simp [window,digits,exitCarry] at hzi
  | cons q A ih =>
    intro C0 C1 hC0 hC1 hA hlo hzo hhi hzi
    have hAbound : bounded A := fun a ha => hA a (by simp [ha])
    have hkbound : exitCarry A.reverse (1-C0)≤1 :=
      exit_bound _ (1-C0) (by omega) (by simpa [bounded] using hAbound)
    rw [high_cons] at hhi
    rw [N152CarrySeparation.NeutralEvenBarrier.window_cons,high_cons] at hzi
    have hq : q=9 := by omega
    have hk : exitCarry A.reverse (1-C0)=0 := by omega
    subst q
    have hresthi :
        exitCarry (window A 1 (1-C0) [9*(1-C0)] [9] []).reverse (1-C1)=0 := by
      simp only [hk,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hzi
      omega
    have hrestlo : exitCarry A 1=C0 := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hlo
    have hrestout :
        exitCarry (window A 1 (1-C0) [9*(1-C0)] [9] []) 0=C1 := by
      rw [N152CarrySeparation.NeutralEvenBarrier.window_cons] at hzo
      simpa only [hk,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,exitCarry] using hzo
    exact ih C0 C1 hC0 hC1 hAbound hrestlo hrestout hk hresthi

private theorem even_strict_minimal_source (e f l k v s : Nat)
    (he : e≤18) (hf : f≤18) (hl : l≤1) (hk : k≤1)
    (hv : 2≤v) (hv9 : v≤9) (hp : e+1=v ∨ e=v+8)
    (hs : (f+(e+l)/10)%10+(e+(f+k)/10)%10=s)
    (hmin : s+2=v) : e=v+8 ∧ f=9 ∧ k=0 := by
  have hq : (f+k)/10≤1 := by omega
  rcases hp with hp|hp
  · have hr : (e+(f+k)/10)%10=e+(f+k)/10 := by omega
    rw [hr] at hs
    omega
  · have hl1 : (e+l)/10=1 := by omega
    have hr : (e+(f+k)/10)%10+2=v+(f+k)/10 := by omega
    rw [hl1] at hs
    have hq0 : (f+k)/10=0 := by omega
    have hrem0 : (f+1)%10=0 := by omega
    have hf9 : f=9 := by omega
    exact ⟨hp,hf9,by omega⟩

private theorem neutral74_minimal_actual_impossible (P T : List Nat)
    (C0 C1 v s : Nat) (hC0 : C0≤1) (hC1 : C1≤1)
    (hv : 2≤v) (hv9 : v≤9) (hmin : s+2=v)
    (hactual0 : exitCarry P 0=C0)
    (hactual1 : exitCarry (6::8::12::6::v::s::T) 1=C1)
    (hT : exitCarry T.reverse (1-C1)=0)
    (h74 : Accept (leftFrameAt 74 C0) P (6::8::12::6::v::s::T)) :
    False := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ :=
    even_strict_source P (6::v::s::T) C0 h74
  have hlen := accepted_length (leftFrameAt 74 C0) (a::b::c::A)
    (6::8::12::6::v::s::T) (even_strict_geometry C0) h74
  cases A with
  | nil => simp at hlen
  | cons d D =>
    cases D with
    | nil => simp at hlen
    | cons e E =>
      cases E with
      | nil => simp at hlen
      | cons f F =>
        have ha : a≤18 := h74.1 a (by simp)
        have hb : b≤18 := h74.1 b (by simp)
        have hd : d≤18 := h74.1 d (by simp)
        have he : e≤18 := h74.1 e (by simp)
        have hf : f≤18 := h74.1 f (by simp)
        have hF : bounded F := fun x hx => h74.1 x (by simp [hx])
        have hk : exitCarry F.reverse (1-C0)≤1 :=
          exit_bound _ (1-C0) (by omega) (by simpa [bounded] using hF)
        have hab : (b+a/10)/10≤1 := by omega
        have hlow : (c+(b+a/10)/10)/10=c/10 := by
          rcases hc with hc|hc <;> omega
        have hld : (d+c/10)/10≤1 := by
          rcases hc with hc|hc <;> omega
        have hp : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse (1-C0))=[6,8,12,6,v,s] := by
          simpa using even_strict_prefix [a,b,c,d,e,f] F
            (6::8::12::6::v::s::T) C0 h74
        have hform := even_strict_six_formula a b c d e f
          (exitCarry F.reverse (1-C0))
        rw [hp,hlow] at hform
        change [6,v,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse (1-C0))/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse (1-C0))/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse (1-C0))/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        have hpre := even_strict_preimages c d e
          ((f+exitCarry F.reverse (1-C0))/10)
          hc hd he (by omega) hform.1.symm
        dsimp only at hpre
        rw [←hform.2.1] at hpre
        obtain ⟨hev,hf9,hk0⟩ := even_strict_minimal_source e f ((d+c/10)/10)
          (exitCarry F.reverse (1-C0)) v s he hf hld hk hv hv9
          (hpre hv hv9) hform.2.2.1.symm hmin
        have hecarry : (e+(d+c/10)/10)/10=1 := by omega
        let B : Nat := if exitCarry (a::b::c::d::e::f::F).reverse (1-C0)=0
          then 5 else 6
        have hsingleton (n : Nat) :
            (if n=0 then ([5] : List Nat) else [6]) =
              [if n=0 then 5 else 6] := by
          by_cases hn : n=0 <;> simp [hn]
        have hwin : window (a::b::c::d::e::f::F) 0 (1-C0)
            [9*(1-C0)] [B] [] = (6::8::12::6::v::s::T)++[9] := by
          have hw := h74.2.2.1
          by_cases hg : exitCarry (a::b::c::d::e::f::F).reverse (1-C0)=0
          all_goals simpa [leftFrameAt,table74,frameWindow,
            PeriodicCapGluing.leftFrame,closingEven,B,hg,hsingleton] using hw
        have hdrop := congrArg (fun W : List Nat => W.drop 6) hwin
        change (window (a::b::c::d::e::f::F) 0 (1-C0)
          [9*(1-C0)] [B] []).drop 6 = ((6::8::12::6::v::s::T)++[9]).drop 6 at hdrop
        rw [even_strict_drop_six] at hdrop
        simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
        rw [hlow,hecarry,hf9,hk0] at hdrop
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hdrop
        have hsource : exitCarry F 1=C0 := by
          simpa only [exitCarry,Nat.add_zero,hlow,hecarry,hf9,
            Nat.reduceAdd,Nat.reduceDiv] using hactual0
        have hvdiv : v/10=0 := by omega
        have hvnext : s/10=0 := by omega
        have htarget : exitCarry T 0=C1 := by
          simpa only [exitCarry,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,
            hvdiv,hvnext] using hactual1
        apply neutral_actual_zero_latch_impossible F C0 C1 hC0 hC1 hF hsource
        · rw [hdrop,exit_append,htarget]
          simp only [exitCarry]
          omega
        · exact hk0
        · rw [hdrop,List.reverse_append,exit_append]
          have hnine : (9+(1-C1))/10=1-C1 := by omega
          simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,
            exitCarry,hnine] using hT

/-- Equality in the weak even-fourth bound forces the same zero latch
across the true incoming source and intermediate suffix. -/
theorem neutral_closing17413_even_strict (P Z T : List Nat)
    (C0 C1 v w u : Nat) (hC0 : C0≤1) (hC1 : C1≤1) (hv : 2≤v) (hv9 : v≤9)
    (hactual0 : exitCarry P 0=C0) (hactual1 : exitCarry Z 1=C1)
    (h74 : Accept (leftFrameAt 74 C0) P Z)
    (h75 : Accept (leftFrameAt 75 C1) Z (17::4::13::(2*v)::w::u::T)) :
    2*v<w+4 := by
  have hweak := neutral_closing17413_even_next P Z T C0 C1 v w u hC1 hv hv9 h74 h75
  by_cases hnot : 2*v<w+4
  · exact hnot
  apply False.elim
  have heq : w+4=2*v := by omega
  obtain ⟨D,rfl,bD,gD,wD⟩ := even_strict_odd_cut Z ((2*v)::w::u::T) C1 hC1 h75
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
      have hnext := even_strict_middle_lower P F C0 v f hv hv9 h74
      rw [high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      have hmin : f+2=v := by omega
      have hgF : exitCarry F.reverse (1-C1)=0 := by omega
      exact neutral74_minimal_actual_impossible P F C0 C1 v f hC0 hC1 hv hv9
        hmin hactual0 hactual1 hgF h74

/-- Strict even-fourth bound at independent roots0/76/152, with the
actual closing edge and an arbitrary free tail, including an empty one. -/
theorem leftCaps228_prefix17413_even_strict (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (v w : Nat) (T : List Nat)
    (hv : 2≤v) (hv9 : v≤9)
    (hroot : P (76*k.val)=[17,4,13,2*v,w]++T) : 2*v<w+4 := by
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
      (P (s+1)++[9,9]) (17::4::13::(2*v)::w::(T++[9,9])) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h75
  obtain ⟨u,U,hTail⟩ : ∃ (u : Nat) (U : List Nat), T++[9,9]=u::U := by
    cases T with
    | nil => exact ⟨9,[9],rfl⟩
    | cons u U => exact ⟨u,U++[9,9],rfl⟩
  rw [hTail] at h75'
  exact neutral_closing17413_even_strict (P s++[9,9])
    (P (s+1)++[9,9]) U (leftCarry (P s) s)
    (leftCarry (P (s+1)) (s+1)) v w u hC0 hC1 hv hv9 hactual0 hactual1 h74 h75'

#print axioms neutral_actual_zero_latch_impossible
#print axioms neutral_closing17413_even_strict
#print axioms leftCaps228_prefix17413_even_strict
end NeutralNineLeftOpening
