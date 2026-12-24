import P196.N228ClosingPrefix173.Quartets

namespace N228ClosingPrefix173
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem four_cell_scalar :
    ∀ i : Fin 2, ∀ d : Fin 19,
      let c := if i.val=0 then 4 else 13
      (d.val+c/10)/10+(d.val+1)%10=2 →
        (d.val+c/10)%10+(c+(d.val+1)/10)%10=5 := by
  decide +kernel

private theorem four_cell_border (a b c d : Nat)
    (hl : (d+(c+(b+a/10)/10)/10)/10≤1) :
    (frameWindow closingEven [a,b,c,d]).getLastD 0 =
      (d+(c+(b+a/10)/10)/10)/10+(d+1)%10 := by
  have hcases : (d+(c+(b+a/10)/10)/10)/10=0 ∨
      (d+(c+(b+a/10)/10)/10)/10=1 := by omega
  rcases hcases with hl0|hl1 <;>
    by_cases hg : (a+(b+(c+(d+1)/10)/10)/10)/10=0
  all_goals simp [frameWindow,window,closingEven,digits,exitCarry, *]

/-- A four-cell phase74 middle word with prefix6,8,11 must end in5.
The physical right border2 is used, together with the same source's carries. -/
theorem phase74_four_cell6811_last (P : List Nat) (u : Nat)
    (h : Accept closingEven P [6,8,11,u]) : u=5 := by
  obtain ⟨a,b,c,A,rfl,hc⟩ := phase74_prefix6811_source P [u] h
  have hlen := accepted_length closingEven (a::b::c::A) [6,8,11,u] (by decide) h
  cases A with
  | nil => simp at hlen
  | cons d D =>
    have hD : D=[] := by
      have hn : D.length=0 := by simpa using hlen.symm
      exact List.length_eq_zero.mp hn
    subst D
    have ha : a≤18 := h.1 a (by simp)
    have hb : b≤18 := h.1 b (by simp)
    have hd : d≤18 := h.1 d (by simp)
    have hab : (b+a/10)/10≤1 := by omega
    have hlow : (c+(b+a/10)/10)/10=c/10 := by
      rcases hc with hc|hc <;> omega
    have hlo := exit_bound [a,b,c,d] 0 (by decide) h.1
    change (d+(c+(b+a/10)/10)/10)/10≤1 at hlo
    have hw := h.2.2.1
    change frameWindow closingEven [a,b,c,d]=[6,8,11,u,2] at hw
    have hr := congrArg (fun L : List Nat => L.getLastD 0) hw
    dsimp only at hr
    rw [four_cell_border a b c d hlo,hlow] at hr
    change (d+c/10)/10+(d+1)%10=2 at hr
    have hp := take_window_prefix closingEven [a,b,c,d] []
    rw [List.append_nil,hw] at hp
    have hp' : prefixFrame closingEven [a,b,c,d] 1=[6,8,11,u] := by
      simpa [closingEven,exitCarry] using hp.symm
    have hf : (prefixFrame closingEven [a,b,c,d] 1).getLastD 0 =
        (d+(c+(b+a/10)/10)/10)%10+(c+(d+1)/10)%10 := by
      by_cases hg : (a+(b+(c+(d+1)/10)/10)/10)/10=0
      all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]
    rw [hp',hlow] at hf
    change u=(d+c/10)%10+(c+(d+1)/10)%10 at hf
    refine hf.trans ?_
    rcases hc with rfl|rfl
    · exact four_cell_scalar ⟨0,by decide⟩ ⟨d,by omega⟩ hr
    · exact four_cell_scalar ⟨1,by decide⟩ ⟨d,by omega⟩ hr

/-- Both actual incoming edges force at least five physical target cells.
The odd edge alone permits a four-cell target; the even right border rules
that case out. No assumption on the uninspected suffix is added. -/
theorem literal_closing_prefix173_minimum_width (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::3::T)) :
    5≤(17::3::T).length := by
  have hlen := accepted_length closingOdd Z (17::3::T) (by decide) h75
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (17::3::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun y hy => b y (by simp [hy])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=8 := by omega
    have hg : exitCarry A.reverse 0=1 := by omega
    subst a
    have wt : 3::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil => simp [exitCarry] at hg
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun y hy => bA y (by simp [hy])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=11 := by omega
      have hgC : exitCarry C.reverse 0=1 := by omega
      subst c
      cases C with
      | nil => simp [exitCarry] at hgC
      | cons d D =>
        cases D with
        | nil =>
          have hd := phase74_four_cell6811_last P d h74
          subst d
          simp [exitCarry] at hgC
        | cons e E =>
          simp only [List.length_cons] at hlen ⊢
          omega

/-- Each root keeps its own two incoming physical edges. -/
theorem first228_prefix173_minimum_width (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=17::3::T) :
    5≤(Q (76*k.val)).length := by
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
  have h75 : Accept closingOdd (Q (s+1)) (17::3::T) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz,hroot] using he1
  rw [hroot]
  exact literal_closing_prefix173_minimum_width (Q s) (Q (s+1)) T h74 h75

/-- The quartet restrictions hold without an extra width premise, because
the actual incoming closing pair supplies that premise. -/
theorem first228_prefix173_quartets (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (z w : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,z,w]++T) :
    (z=1 → w=9 ∨ 11≤w) ∧
    (z=5 → w=9 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18) ∧
    (z=7 → w=9 ∨ w=17 ∨ w=18) ∧ (z=10 → w=0) := by
  have hw := first228_prefix173_minimum_width Q h k (z::w::T) hroot
  exact first228_prefix173_quartets_width_five Q h k z w T hroot hw

#print axioms phase74_four_cell6811_last
#print axioms literal_closing_prefix173_minimum_width
#print axioms first228_prefix173_minimum_width
#print axioms first228_prefix173_quartets
end N228ClosingPrefix173
