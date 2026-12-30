import P196.ThreeLapSeamCycles.ClosingRootPrefixes.ClosingPair.Core

namespace N228ClosingPrefix174
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem head_preimage (a k : Nat) (ha : a≤18) (hk : k≤1)
    (hp : prefixFrame closingEven [a] k = [6]) : a=1 ∨ a=10 := by
  by_cases hz : (a+k)/10=0
  · simp [prefixFrame,closingEven,digits,exitCarry,hz] at hp
    omega
  · simp [prefixFrame,closingEven,digits,exitCarry,hz] at hp
    omega

private theorem source_three_checked :
    ∀ a : Fin 2, ∀ b c : Fin 19, ∀ k : Fin 2,
      prefixFrame closingEven [if a.val=0 then 1 else 10,b.val,c.val] k.val =
        [6,8,12] → (b.val=7 ∨ b.val=16) ∧ (c.val=5 ∨ c.val=14) := by
  decide +kernel

/-- This uses the actual suffix carry of the shared phase74 source. -/
theorem phase74_prefix6812_source (P T : List Nat)
    (h : Accept closingEven P (6::8::12::T)) :
    ∃ a b c A, P=a::b::c::A ∧ (a=1 ∨ a=10) ∧ (b=7 ∨ b=16) ∧ (c=5 ∨ c=14) := by
  have hlen := accepted_length closingEven P (6::8::12::T) (by decide) h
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
        have hk : exitCarry (b::c::A).reverse 1≤1 :=
          exit_bound _ 1 (by decide)
            (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
        have hp1 := take_window_prefix closingEven [a] (b::c::A)
        have hw1 := h.2.2.1
        change frameWindow closingEven ([a]++(b::c::A)) =
          []++(6::8::12::T)++[2] at hw1
        rw [hw1] at hp1
        have hp1' : prefixFrame closingEven [a]
            (exitCarry (b::c::A).reverse 1) = [6] := by
          simpa [closingEven] using hp1.symm
        have ah := head_preimage a (exitCarry (b::c::A).reverse 1) ha hk hp1'
        have hr : exitCarry A.reverse 1≤1 := exit_bound _ 1 (by decide)
          (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
        have hp := take_window_prefix closingEven [a,b,c] A
        have hw := h.2.2.1
        change frameWindow closingEven ([a,b,c]++A) =
          []++(6::8::12::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c] (exitCarry A.reverse 1) =
            [6,8,12] := by simpa [closingEven] using hp.symm
        refine ⟨a,b,c,A,rfl,ah,?_⟩
        rcases ah with rfl|rfl
        · exact source_three_checked ⟨0,by decide⟩ ⟨b,by omega⟩
            ⟨c,by omega⟩ ⟨exitCarry A.reverse 1,by omega⟩ hp'
        · exact source_three_checked ⟨1,by decide⟩ ⟨b,by omega⟩
            ⟨c,by omega⟩ ⟨exitCarry A.reverse 1,by omega⟩ hp'

/-- The genuine even right border rules out the three-cell intermediate word. -/
theorem phase74_no_exact6812 (P : List Nat)
    (h : Accept closingEven P [6,8,12]) : False := by
  obtain ⟨a,b,c,A,rfl,ha,hb,hc⟩ := phase74_prefix6812_source P [] h
  have hlen := accepted_length closingEven (a::b::c::A) [6,8,12] (by decide) h
  have hA : A=[] := by
    apply List.length_eq_zero.mp
    simp only [List.length_cons,List.length_nil] at hlen
    omega
  subst A
  have hw := h.2.2.1
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl <;>
    simp [frameWindow,closingEven,window,digits,exitCarry] at hw

private theorem fourth_formula (a b c d k : Nat) :
    (prefixFrame closingEven [a,b,c,d] k).getLastD 0 =
      (d+(c+(b+a/10)/10)/10)%10+(c+(d+k)/10)%10 := by
  by_cases hg : (a+(b+(c+(d+k)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

theorem phase74_prefix6812_fourth_lower (P T : List Nat) (d : Nat)
    (h : Accept closingEven P (6::8::12::d::T)) : 4≤d := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (d::T) h
  cases A with
  | nil =>
    have hlen := accepted_length closingEven [a,b,c] (6::8::12::d::T) (by decide) h
    simp at hlen
  | cons y Y =>
    have hy : y≤18 := h.1 y (by simp)
    have hk : exitCarry Y.reverse 1≤1 := exit_bound _ 1 (by decide)
      (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
    have hp := take_window_prefix closingEven [a,b,c,y] Y
    have hw := h.2.2.1
    change frameWindow closingEven ([a,b,c,y]++Y) =
      []++(6::8::12::d::T)++[2] at hw
    rw [hw] at hp
    have hp' : prefixFrame closingEven [a,b,c,y] (exitCarry Y.reverse 1) =
        [6,8,12,d] := by simpa [closingEven] using hp.symm
    have hv := fourth_formula a b c y (exitCarry Y.reverse 1)
    rw [hp'] at hv
    change d = (y+(c+(b+a/10)/10)/10)%10+
      (c+(y+exitCarry Y.reverse 1)/10)%10 at hv
    have he : (y+exitCarry Y.reverse 1)/10=0 ∨
        (y+exitCarry Y.reverse 1)/10=1 := by omega
    rcases hc with rfl|rfl <;> rcases he with he|he <;>
      simp only [he,Nat.reduceAdd,Nat.reduceMod] at hv <;> omega

/-- Two actual incoming edges force a physical third coefficient after17,4,
and its value is at least nine. No width premise is added. -/
theorem literal_closing_prefix174_next (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::T)) :
    ∃ z U, T=z::U ∧ 9≤z := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (17::4::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun x hx => b x (by simp [hx])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=8 := by omega
    have hg : exitCarry A.reverse 0=1 := by omega
    subst a
    have wt : 4::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil => simp [exitCarry] at hg
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun x hx => bA x (by simp [hx])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=12 := by omega
      have hgC : exitCarry C.reverse 0=0 := by omega
      subst c
      have wT : T=NeutralRunInverse.aligned C 1 0++[4+exitCarry C 1] := by
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2
      cases C with
      | nil => exact False.elim (phase74_no_exact6812 P h74)
      | cons d D =>
        have bd : 4≤d := phase74_prefix6812_fourth_lower P D d h74
        have bD : bounded D := fun x hx => bC x (by simp [hx])
        have hD := exit_bound D.reverse 0 (by decide) (by simpa [bounded] using bD)
        rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgC
        rw [aligned_cons] at wT
        simp only [List.cons_append] at wT
        cases T with
        | nil => simp at wT
        | cons z U =>
          simp only [List.cons.injEq] at wT
          exact ⟨z,U,rfl,by omega⟩

#print axioms phase74_prefix6812_source
#print axioms phase74_no_exact6812
#print axioms phase74_prefix6812_fourth_lower
#print axioms literal_closing_prefix174_next
end N228ClosingPrefix174
