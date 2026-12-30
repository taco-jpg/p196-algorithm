import P196.ThreeLapSeamCycles.ClosingRootPrefixes.ClosingPair.Core

namespace N228ReturningRootPairs
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem first_head_checked : ∀ a : Fin 19, ∀ k : Fin 2,
    a.val%10+(5+(a.val+k.val)/10)=6 → a.val=1 ∨ a.val=10 := by decide +kernel

private def MiddleDigitBounds (a b e : Nat) : Prop :=
  let u := (b+a/10)%10+(a+(b+e)/10)%10
  1≤u → u≤10 → (b+e)%10≤u ∧ u≤(b+e)%10+2

private theorem middle_digit_checked : ∀ a : Fin 2, ∀ b : Fin 19, ∀ e : Fin 2,
    MiddleDigitBounds (if a.val=0 then 1 else 10) b.val e.val := by
  unfold MiddleDigitBounds
  decide +kernel

private theorem prefix74_formula (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame closingEven [a,b,c] k =
      [a%10+(5+(a+(b+(c+k)/10)/10)/10),
       (b+a/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+a/10)/10)%10+(b+(c+k)/10)%10] := by
  have h1 : (c+k)/10≤1 := by omega
  have h2 : (b+(c+k)/10)/10≤1 := by omega
  have h3 : (a+(b+(c+k)/10)/10)/10≤1 := by omega
  have h : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases h with hz|hz <;>
    simp [prefixFrame,closingEven,digits,exitCarry,hz]

/-- Actual closing-even prefix bounds, retaining the real untouched-tail carry. -/
theorem phase74_middle_bounds (P T : List Nat) (u v : Nat)
    (hu1 : 1≤u) (hu10 : u≤10)
    (h : Accept closingEven P (6::u::v::T)) : u≤v+2 ∧ v≤u+9 := by
  have hlen := accepted_length closingEven P (6::u::v::T) (by decide) h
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
          []++(6::u::v::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,d] (exitCarry A.reverse 1) =
            [6,u,v] := by simpa [closingEven] using hp.symm
        rw [prefix74_formula a b d _ ha hb hd hk] at hp'
        simp only [List.cons.injEq] at hp'
        have he : (d+exitCarry A.reverse 1)/10≤1 := by omega
        have hbe : (b+(d+exitCarry A.reverse 1)/10)/10≤1 := by omega
        have ah : a=1 ∨ a=10 :=
          first_head_checked ⟨a,by omega⟩
            ⟨(b+(d+exitCarry A.reverse 1)/10)/10,by omega⟩ hp'.1
        have hf : MiddleDigitBounds a b ((d+exitCarry A.reverse 1)/10) := by
          rcases ah with rfl|rfl
          · exact middle_digit_checked ⟨0,by decide⟩ ⟨b,by omega⟩
              ⟨(d+exitCarry A.reverse 1)/10,by omega⟩
          · exact middle_digit_checked ⟨1,by decide⟩ ⟨b,by omega⟩
              ⟨(d+exitCarry A.reverse 1)/10,by omega⟩
        unfold MiddleDigitBounds at hf
        rw [hp'.2.1] at hf
        have hh := hf hu1 hu10
        have hl : (d+(b+a/10)/10)%10<10 := Nat.mod_lt _ (by decide)
        have hv := hp'.2.2.1
        omega

theorem literal_closing_head17_second (P Z T : List Nat) (y z : Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::y::z::T)) : y≤15 := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (17::y::z::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun z hz => b z (by simp [hz])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=8 := by omega
    have hg : exitCarry A.reverse 0=1 := by omega
    subst a
    have wt : y::z::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry, Nat.reduceAdd, Nat.reduceDiv] using w.2
    cases A with
    | nil =>
      simp [NeutralRunInverse.aligned,digits,exitCarry] at wt
    | cons c C =>
      have hc := (phase74_middle_bounds P C 8 c (by decide) (by decide) h74).2
      have bc := bA c (by simp)
      have bC : bounded C := fun z hz => bA z (by simp [hz])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      omega

theorem literal_closing_head18_second (P Z T : List Nat) (y z : Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (18::y::z::T)) : 14≤y := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (18::y::z::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun z hz => b z (by simp [hz])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=9 := by omega
    have hg : exitCarry A.reverse 0=0 := by omega
    subst a
    have wt : y::z::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry, Nat.reduceAdd, Nat.reduceDiv] using w.2
    cases A with
    | nil =>
      simp [NeutralRunInverse.aligned,digits,exitCarry] at wt
    | cons c C =>
      have hc := (phase74_middle_bounds P C 9 c (by decide) (by decide) h74).1
      have bc := bA c (by simp)
      have bC : bounded C := fun z hz => bA z (by simp [hz])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      omega

#print axioms phase74_middle_bounds
#print axioms literal_closing_head17_second
#print axioms literal_closing_head18_second
end N228ReturningRootPairs
