import P196.N228ClosingTail.RootSuffix
import Lean

/-!
A necessary head18 condition for the original First228 goal. The actual
incoming phase74/75 pair keeps the same words and both true suffix carries.
The local two-edge statement explicitly retains its short-word alternative;
the accepted original root-suffix theorem removes that alternative globally.
-/
namespace N228ClosingHead18
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false

private theorem original_prefix74_formula :
    ∀ (a b c k : Nat), a≤18 → b≤18 → c≤18 → k≤1 →
      prefixFrame closingEven [a,b,c] k =
        [a%10+(5+(a+(b+(c+k)/10)/10)/10),
         (b+a/10)%10+(a+(b+(c+k)/10)/10)%10,
         (c+(b+a/10)/10)%10+(b+(c+k)/10)%10] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.N228ClosingPrefix.Core
      `N228ClosingPrefix.prefix74_formula
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem prefix69_arithmetic (a b d k : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (hk : k≤1)
    (h0 : a%10+(5+(a+(b+(d+k)/10)/10)/10)=6)
    (h1 : (b+a/10)%10+(a+(b+(d+k)/10)/10)%10=9) :
    7≤(d+(b+a/10)/10)%10+(b+(d+k)/10)%10 := by
  generalize hq_def : (d+k)/10=q at *
  have hq : q≤1 := by omega
  generalize he_def : (b+q)/10=e at *
  have he : e≤1 := by omega
  generalize hr_def : (a+e)/10=r at *
  have hr : r≤1 := by omega
  generalize hi_def : a/10=i at *
  have hi : i≤1 := by omega
  generalize hj_def : (b+i)/10=j at *
  have hj : j≤1 := by omega
  have ha' : a=1 ∨ a=10 := by omega
  have hq' : q=0 ∨ q=1 := by omega
  rcases ha' with rfl|rfl
  · simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero] at *
    have hb' : b=8 ∨ b=17 := by
      have he_cases : e=0 ∨ e=1 := by omega
      have hj_cases : j=0 ∨ j=1 := by omega
      rcases he_cases with he0|he1 <;>
        rcases hj_cases with hj0|hj1 <;> omega
    rcases hb' with rfl|rfl <;> rcases hq' with rfl|rfl <;>
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero] at * <;> omega
  · simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero] at *
    have hb' : b=8 ∨ b=17 := by
      have he_cases : e=0 ∨ e=1 := by omega
      have hj_cases : j=0 ∨ j=1 := by omega
      rcases he_cases with he0|he1 <;>
        rcases hj_cases with hj0|hj1 <;> omega
    rcases hb' with rfl|rfl <;> rcases hq' with rfl|rfl <;>
      simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero] at * <;> omega

/-- The actual phase74 prefix6,9 forces the third returned cell to be at least7. -/
theorem phase74_prefix69_third_lower (P T : List Nat) (c : Nat)
    (h : Accept closingEven P (6::9::c::T)) : 7≤c := by
  have hlen := accepted_length closingEven P (6::9::c::T) (by decide) h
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
        have hk : exitCarry A.reverse 1≤1 :=
          exit_bound A.reverse 1 (by decide)
            (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
        have hp := take_window_prefix closingEven [a,b,d] A
        have hw := h.2.2.1
        change frameWindow closingEven ([a,b,d]++A) =
          []++(6::9::c::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,d] (exitCarry A.reverse 1) =
            [6,9,c] := by simpa [closingEven] using hp.symm
        rw [original_prefix74_formula a b d _ ha hb hd hk] at hp'
        simp only [List.cons.injEq] at hp'
        have hc := prefix69_arithmetic a b d _ ha hb hd hk hp'.1 hp'.2.1
        omega

/-- The two actual closing edges give either the explicit short word18,4 or
a second coefficient at least14. No independent suffix inlet is selected. -/
theorem literal_closing_head18_shape (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (18::T)) :
    T=[4] ∨ ∃ y U, T=y::U ∧ 14≤y := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (18::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun x hx => b x (by simp [hx])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=9 := by omega
    have hg : exitCarry A.reverse 0=0 := by omega
    subst a
    have wt : T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil =>
      exact Or.inl (by simpa [NeutralRunInverse.aligned,digits,exitCarry] using wt)
    | cons c C =>
      have hc := phase74_prefix69_third_lower P C c h74
      have bc := bA c (by simp)
      have bC : bounded C := fun x hx => bA x (by simp [hx])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append] at wt
      cases T with
      | nil => simp at wt
      | cons y U =>
        simp only [List.cons.injEq] at wt
        exact Or.inr ⟨y,U,rfl,by omega⟩

/-- Original opening edges remove the short local alternative through the
already accepted terminal-pair necessity; arbitrary other finite tails remain. -/
theorem first228_head18_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=18::T) :
    ∃ y U, T=y::U ∧ 14≤y := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept closingOdd (Q (s+1)) (Q (76*k.val)) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz] using he1
  rw [hroot] at h75
  rcases literal_closing_head18_shape (Q s) (Q (s+1)) T h74 h75 with hshort|hlong
  · have htwo : Q (76*k.val)=[18,4] := by simpa only [hshort] using hroot
    have hlen : 2≤(Q (76*k.val)).length := by rw [htwo]; decide
    obtain ⟨U,u,hu,heq⟩ := N228ClosingTail.first228_root_suffix Q h k hlen
    have hsize := congrArg List.length heq
    rw [htwo] at hsize
    simp only [List.length_append,List.length_cons,List.length_nil] at hsize
    have hU : U=[] := List.length_eq_zero.mp (by omega)
    have hword : [18,4]=[u,4] := by
      simpa only [htwo,hU,List.nil_append] using heq
    have hh : (18:Nat)=u := (List.cons.inj hword).1
    rcases hu with hu|hu <;> omega
  · exact hlong

theorem first228_head18_second_ge_fourteen (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (y : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=18::y::T) : 14≤y := by
  obtain ⟨z,U,hT,hz⟩ := first228_head18_shape Q h k (y::T) hroot
  have hy : y=z := (List.cons.inj hT).1
  simpa only [hy] using hz

#print axioms phase74_prefix69_third_lower
#print axioms literal_closing_head18_shape
#print axioms first228_head18_shape
#print axioms first228_head18_second_ge_fourteen
end N228ClosingHead18
