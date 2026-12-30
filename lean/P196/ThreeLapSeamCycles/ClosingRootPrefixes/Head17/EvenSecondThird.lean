import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix17_4.First228
import Lean

/-!
Original First228 lower bounds for head17 with even second6,8,10,12.
Every intermediate word and suffix carry belongs to the same actual incoming
pair. The finite three-cell boundary uses the original target cell2; no width
or nonempty-tail premise is silently added.
-/
namespace N228ClosingHead17
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge

set_option autoImplicit false
set_option Elab.async false

private theorem even_second_prefix_formula :
    ∀ (a b c k : Nat), a≤18 → b≤18 → c≤18 → k≤1 →
      prefixFrame closingEven [a,b,c] k =
        [a%10+(5+(a+(b+(c+k)/10)/10)/10),
         (b+a/10)%10+(a+(b+(c+k)/10)/10)%10,
         (c+(b+a/10)/10)%10+(b+(c+k)/10)%10] := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootPrefixes.ClosingPair.Core
      `N228ClosingPrefix.prefix74_formula
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem even_second_fourth_formula :
    ∀ (a b c d k : Nat),
      (prefixFrame closingEven [a,b,c,d] k).getLastD 0 =
        (d+(c+(b+a/10)/10)/10)%10+(c+(d+k)/10)%10 := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix17_4.Core
      `N228ClosingPrefix174.fourth_formula
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem even_second_fourth_lower (a b d g k k3 v : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (hg : g≤18)
    (hk : k≤1) (hk3 : k3≤1) (hlink : k3=(g+k)/10)
    (hv3 : 3≤v) (hv6 : v≤6)
    (h0 : a%10+(5+(a+(b+(d+k3)/10)/10)/10)=6)
    (h1 : (b+a/10)%10+(a+(b+(d+k3)/10)/10)%10=8)
    (h2 : (d+(b+a/10)/10)%10+(b+(d+k3)/10)%10=v+10) :
    v+2≤(g+(d+(b+a/10)/10)/10)%10+(d+(g+k)/10)%10 := by
  -- Isolate the second remainder; keep all actual quotient equations.
  have hlower : v+2≤(d+k3)%10 := by
    generalize hq_def : (d+k3)/10=q at *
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
    have hq_cases : q=0 ∨ q=1 := by omega
    have he_cases : e=0 ∨ e=1 := by omega
    have hr_cases : r=0 ∨ r=1 := by omega
    have hi_cases : i=0 ∨ i=1 := by omega
    have hj_cases : j=0 ∨ j=1 := by omega
    rcases ha' with ha1|ha10 <;>
      rcases hq_cases with hq0|hq1 <;>
      rcases he_cases with he0|he1 <;>
      rcases hr_cases with hr0|hr1 <;>
      rcases hi_cases with hi0|hi1 <;>
      rcases hj_cases with hj0|hj1 <;> omega
  rw [← hlink]
  omega

/-- The fourth coefficient of this same intermediate word has a symbolic
lower bound. The suffix contributes its actual reverse exit. -/
theorem phase74_prefix68_middle_fourth_lower (P T : List Nat) (v f : Nat)
    (hv3 : 3≤v) (hv6 : v≤6)
    (h : Accept closingEven P (6::8::(v+10)::f::T)) : v+2≤f := by
  have hlen := accepted_length closingEven P (6::8::(v+10)::f::T) (by decide) h
  cases P with
  | nil => simp at hlen
  | cons a P =>
    cases P with
    | nil => simp at hlen
    | cons b P =>
      cases P with
      | nil => simp at hlen
      | cons d P =>
        cases P with
        | nil => simp at hlen
        | cons g A =>
          have ha := h.1 a (by simp)
          have hb := h.1 b (by simp)
          have hd := h.1 d (by simp)
          have hg := h.1 g (by simp)
          have hk3 : exitCarry (g::A).reverse 1≤1 :=
            exit_bound _ 1 (by decide)
              (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
          have hp3 := take_window_prefix closingEven [a,b,d] (g::A)
          have hw3 := h.2.2.1
          change frameWindow closingEven ([a,b,d]++(g::A)) =
            []++(6::8::(v+10)::f::T)++[2] at hw3
          rw [hw3] at hp3
          have hp3' : prefixFrame closingEven [a,b,d]
              (exitCarry (g::A).reverse 1) = [6,8,v+10] := by
            simpa [closingEven] using hp3.symm
          rw [even_second_prefix_formula a b d _ ha hb hd hk3] at hp3'
          have hparts0 := List.cons.inj hp3'
          have hparts1 := List.cons.inj hparts0.2
          have hparts2 := List.cons.inj hparts1.2
          have hk : exitCarry A.reverse 1≤1 :=
            exit_bound _ 1 (by decide)
              (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
          have hp4 := take_window_prefix closingEven [a,b,d,g] A
          have hw4 := h.2.2.1
          change frameWindow closingEven ([a,b,d,g]++A) =
            []++(6::8::(v+10)::f::T)++[2] at hw4
          rw [hw4] at hp4
          have hp4' : prefixFrame closingEven [a,b,d,g]
              (exitCarry A.reverse 1) = [6,8,v+10,f] := by
            simpa [closingEven] using hp4.symm
          have hf := even_second_fourth_formula a b d g (exitCarry A.reverse 1)
          rw [hp4'] at hf
          change f=(g+(d+(b+a/10)/10)/10)%10+
            (d+(g+exitCarry A.reverse 1)/10)%10 at hf
          have hlink : exitCarry (g::A).reverse 1=(g+exitCarry A.reverse 1)/10 := by
            rw [high_cons]
          have hlower := even_second_fourth_lower a b d g
            (exitCarry A.reverse 1) (exitCarry (g::A).reverse 1) v
            ha hb hd hg hk hk3 hlink hv3 hv6
            hparts0.1 hparts1.1 hparts2.1
          omega

private theorem even_second_terminal_preimages (a b d k v : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (hk : k≤1)
    (hv3 : 3≤v) (hv6 : v≤6)
    (h0 : a%10+(5+(a+(b+(d+k)/10)/10)/10)=6)
    (h1 : (b+a/10)%10+(a+(b+(d+k)/10)/10)%10=8)
    (h2 : (d+(b+a/10)/10)%10+(b+(d+k)/10)%10=v+10) :
    d=v+3 ∨ d=v+12 := by
  -- Keep each actual quotient equation while exposing only unnested arithmetic.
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
  -- Split only the already bounded actual quotients; retain every defining equation.
  have hq_cases : q=0 ∨ q=1 := by omega
  have he_cases : e=0 ∨ e=1 := by omega
  have hr_cases : r=0 ∨ r=1 := by omega
  have hi_cases : i=0 ∨ i=1 := by omega
  have hj_cases : j=0 ∨ j=1 := by omega
  rcases ha' with ha1|ha10 <;>
    rcases hq_cases with hq0|hq1 <;>
    rcases he_cases with he0|he1 <;>
    rcases hr_cases with hr0|hr1 <;>
    rcases hi_cases with hi0|hi1 <;>
    rcases hj_cases with hj0|hj1 <;> omega

private theorem even_second_drop_three (a b d L B : Nat) (A : List Nat) :
    (window (a::b::d::A) 0 1 [L] [B] []).drop 3 =
      window A ((d+(b+a/10)/10)/10) 1 [L]
        [(d+exitCarry A.reverse 1)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

private theorem even_second_no_terminal (P : List Nat) (v : Nat)
    (hv3 : 3≤v) (hv6 : v≤6)
    (h : Accept closingEven P [6,8,v+10]) : False := by
  have hlen := accepted_length closingEven P [6,8,v+10] (by decide) h
  cases P with
  | nil => simp at hlen
  | cons a P =>
    cases P with
    | nil => simp at hlen
    | cons b P =>
      cases P with
      | nil => simp at hlen
      | cons d A =>
        have hAlen : A.length=0 := by simp only [List.length_cons,List.length_nil] at hlen; omega
        have hA : A=[] := List.length_eq_zero.mp hAlen
        subst A
        have ha := h.1 a (by simp)
        have hb := h.1 b (by simp)
        have hd := h.1 d (by simp)
        have hp := take_window_prefix closingEven [a,b,d] []
        have hw := h.2.2.1
        change frameWindow closingEven ([a,b,d]++[]) =
          []++[6,8,v+10]++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,d] 1 = [6,8,v+10] := by
          simpa [closingEven,exitCarry] using hp.symm
        rw [even_second_prefix_formula a b d 1 ha hb hd (by decide)] at hp'
        have hparts0 := List.cons.inj hp'
        have hparts1 := List.cons.inj hparts0.2
        have hparts2 := List.cons.inj hparts1.2
        have hd' := even_second_terminal_preimages a b d 1 v
          ha hb hd (by decide) hv3 hv6 hparts0.1 hparts1.1 hparts2.1
        let L : Nat := if exitCarry [a,b,d] 0=0 then 0 else 1
        let B : Nat := if exitCarry [a,b,d].reverse 1=0 then 5 else 6
        have hL : L≤1 := by dsimp [L]; split <;> omega
        have hwin : window [a,b,d] 0 1 [L] [B] [] = [6,8,v+10]++[2] := by
          have hw := h.2.2.1
          by_cases hl : exitCarry [a,b,d] 0=0 <;>
            by_cases hg : exitCarry [a,b,d].reverse 1=0
          all_goals simpa only [L,B,frameWindow,closingEven,hl,hg,
            if_pos,if_neg,List.nil_append] using hw
        have hdrop := congrArg (fun W : List Nat => W.drop 3) hwin
        change (window (a::b::d::[]) 0 1 [L] [B] []).drop 3 =
          ([6,8,v+10]++[2]).drop 3 at hdrop
        rw [even_second_drop_three] at hdrop
        have hlast : L+(d+1)%10=2 := by
          simpa [window,digits,exitCarry] using hdrop
        rcases hd' with hd'|hd' <;> omega

/-- The same two original incoming edges bound the third root coefficient
when the second coefficient is six, eight, ten, or twelve. -/
theorem literal_closing_head17_even_second_third (P Z T : List Nat) (v w : Nat)
    (hv3 : 3≤v) (hv6 : v≤6)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::(2*v)::w::T)) : w=9 ∨ 2*v+5≤w := by
  obtain ⟨A,rfl,b,g,hroot⟩ := phase75_exact_cut Z (17::(2*v)::w::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at hroot
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun x hx => b x (by simp [hx])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at hroot
    simp only [List.cons_append,List.cons.injEq] at hroot
    have ha : a=8 := by omega
    have hg : exitCarry A.reverse 0=1 := by omega
    subst a
    have wt : (2*v)::w::T=
        NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hroot.2
    cases A with
    | nil => simp [exitCarry] at hg
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun x hx => bA x (by simp [hx])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=v+10 := by omega
      have hgC : exitCarry C.reverse 0=0 := by omega
      subst c
      have hc10 : (v+10)/10=1 := by omega
      have wT : w::T=NeutralRunInverse.aligned C 1 0++[4+exitCarry C 1] := by
        simpa only [exitCarry,Nat.add_zero,hc10] using wt.2
      cases C with
      | nil => exact False.elim (even_second_no_terminal P v hv3 hv6 h74)
      | cons f F =>
        have bf := bC f (by simp)
        have bF : bounded F := fun x hx => bC x (by simp [hx])
        have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
        have hf := phase74_prefix68_middle_fourth_lower P F v f hv3 hv6 h74
        rw [high_cons] at hgC
        rw [aligned_cons] at wT
        simp only [List.cons_append,List.cons.injEq] at wT
        by_cases hf9 : f=9
        · left
          omega
        · right
          omega

/-- Each independent original root retains its actual closing pair. -/
theorem first228_head17_even_second_third (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (v w : Nat) (T : List Nat)
    (hv3 : 3≤v) (hv6 : v≤6)
    (hroot : Q (76*k.val)=17::(2*v)::w::T) : w=9 ∨ 2*v+5≤w := by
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
  exact literal_closing_head17_even_second_third
    (Q s) (Q (s+1)) T v w hv3 hv6 h74 h75

#print axioms phase74_prefix68_middle_fourth_lower
#print axioms literal_closing_head17_even_second_third
#print axioms first228_head17_even_second_third
end N228ClosingHead17
