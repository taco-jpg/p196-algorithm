import P196.N228ClosingPrefix.Core

namespace N228ClosingPrefix173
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

private theorem source_third_checked :
    ∀ a : Fin 2, ∀ b c : Fin 19, ∀ k : Fin 2,
      prefixFrame closingEven [if a.val=0 then 1 else 10,b.val,c.val] k.val =
        [6,8,11] → c.val=4 ∨ c.val=13 := by
  decide +kernel

/-- This uses the actual suffix carry of the shared phase74 source. -/
theorem phase74_prefix6811_source (P T : List Nat)
    (h : Accept closingEven P (6::8::11::T)) :
    ∃ a b c A, P=a::b::c::A ∧ (c=4 ∨ c=13) := by
  have hlen := accepted_length closingEven P (6::8::11::T) (by decide) h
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
          []++(6::8::11::T)++[2] at hw1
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
          []++(6::8::11::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c] (exitCarry A.reverse 1) =
            [6,8,11] := by simpa [closingEven] using hp.symm
        refine ⟨a,b,c,A,rfl,?_⟩
        rcases ah with rfl|rfl
        · exact source_third_checked ⟨0,by decide⟩ ⟨b,by omega⟩
            ⟨c,by omega⟩ ⟨exitCarry A.reverse 1,by omega⟩ hp'
        · exact source_third_checked ⟨1,by decide⟩ ⟨b,by omega⟩
            ⟨c,by omega⟩ ⟨exitCarry A.reverse 1,by omega⟩ hp'

private theorem fourth_formula (a b c d k : Nat) :
    (prefixFrame closingEven [a,b,c,d] k).getLastD 0 =
      (d+(c+(b+a/10)/10)/10)%10+(c+(d+k)/10)%10 := by
  by_cases hg : (a+(b+(c+(d+k)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

theorem phase74_prefix6811_fourth_bound (P T : List Nat) (d : Nat)
    (h : Accept closingEven P (6::8::11::d::T)) : d≤14 := by
  obtain ⟨a,b,c,A,rfl,hc⟩ := phase74_prefix6811_source P (d::T) h
  cases A with
  | nil =>
    have hlen := accepted_length closingEven [a,b,c] (6::8::11::d::T) (by decide) h
    simp at hlen
  | cons y Y =>
    have hy : y≤18 := h.1 y (by simp)
    have hk : exitCarry Y.reverse 1≤1 := exit_bound _ 1 (by decide)
      (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
    have hp := take_window_prefix closingEven [a,b,c,y] Y
    have hw := h.2.2.1
    change frameWindow closingEven ([a,b,c,y]++Y) =
      []++(6::8::11::d::T)++[2] at hw
    rw [hw] at hp
    have hp' : prefixFrame closingEven [a,b,c,y] (exitCarry Y.reverse 1) =
        [6,8,11,d] := by simpa [closingEven] using hp.symm
    have hv := fourth_formula a b c y (exitCarry Y.reverse 1)
    rw [hp'] at hv
    change d = (y+(c+(b+a/10)/10)/10)%10+
      (c+(y+exitCarry Y.reverse 1)/10)%10 at hv
    have he : (y+exitCarry Y.reverse 1)/10=0 ∨
        (y+exitCarry Y.reverse 1)/10=1 := by omega
    rcases hc with rfl|rfl <;> rcases he with he|he <;>
      simp only [he,Nat.reduceAdd,Nat.reduceMod] at hv <;> omega

/-- The exact two incoming closing edges force a third returned coefficient
after17,3, and that coefficient is at most ten. No width premise is added. -/
theorem literal_closing_prefix173_next (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::3::T)) :
    ∃ z U, T=z::U ∧ z≤10 := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (17::3::T) h75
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
    have wt : 3::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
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
      have hc : c=11 := by omega
      have hgC : exitCarry C.reverse 0=1 := by omega
      subst c
      have wT : T=NeutralRunInverse.aligned C 1 0++[4+exitCarry C 1] := by
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2
      cases C with
      | nil => simp [exitCarry] at hgC
      | cons d D =>
        have bd : d≤14 := phase74_prefix6811_fourth_bound P D d h74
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

#print axioms phase74_prefix6811_source
#print axioms phase74_prefix6811_fourth_bound
#print axioms literal_closing_prefix173_next
end N228ClosingPrefix173
