import P196.Direct196Overflow.ANongrowthEntry
import P196.Direct196Overflow.AOddSourcePrefix
import P196.Direct196Overflow.ReflectedANineGuarded

/-! The complete-A ordinary predecessor has an overflowing entrance.
In the late guarded range its same source starts [16,9,13].
The two other source triples are removed only by the already proved FwdW3
guard. No full branch exclusion or actual first-hit occurrence is asserted. -/
namespace Direct196Overflow.ReflectedANineEntrance
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open RegularInverse RegularPrefixGuard ReflectedANine ReflectedANineGuarded
open P196.Agent9.InverseFibers (mirror)
set_option Elab.async false

private theorem first_three_run (a b c : Nat) (xs : List Nat)
    (z : Agent107.FoldedTransducer.State × TargetState)
    (h : Run (RegularFullOddOverflow.InvEdge TargetEdge)
      (Agent107.FoldedTransducer.initial 1, TargetState.start)
      (a :: b :: c :: xs) z) :
    [a,b,c] = [16,0,4] ∨ [a,b,c] = [16,0,13] ∨
      [a,b,c] = [16,9,13] := by
  obtain ⟨⟨p1,t1⟩,⟨hp0,he0⟩,⟨⟨p2,t2⟩,⟨hp1,he1⟩,
    ⟨⟨p3,t3⟩,⟨hp2,he2⟩,_⟩⟩⟩ := h
  cases t1 <;> simp only [TargetEdge] at he0
  cases t2 <;> simp only [TargetEdge] at he1
  cases t3 with
  | start => exact False.elim he2
  | second => exact False.elim he2
  | empty => exact False.elim he2
  | middle s =>
      have hleft : ZeroGapBFull.Edge ZeroGapBSecond.State.s00
          (Agent107.FoldedTransducer.emit p2 c p3.high) s.1 := he2.1
      have hout : Agent107.FoldedTransducer.emit p2 c p3.high = 4 := by
        simp only [ZeroGapBFull.Edge, ZeroGapBSecond.edges,
          List.mem_singleton, Prod.mk.injEq] at hleft
        exact hleft.1
      exact AOddSourcePrefix.three_transition_prefix a b c p1 p2 p3
        hp0 hp1 hp2 he0 he1 hout

private theorem input_three (q : Nat → Nat) (k : Nat) (hk : 3 ≤ k) :
    (List.ofFn (fun i : Fin k => q i.val)).take 3 = [q 0,q 1,q 2] := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_ofFn,List.length_cons,List.length_nil]
    omega
  · intro i hi hj
    have hi3 : i < 3 := by simpa using hj
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> simp

/-- The existing source guard removes exactly the two absent triples.
The still permitted [16,9,13] is a necessary condition, not an exclusion. -/
theorem guarded_product_prefix (k : Nat) (q : Nat → Nat)
    (hprod : GuardedProduct k q) :
    [q 0,q 1,q 2] = [16,9,13] := by
  let xs := List.ofFn (fun i : Fin k => q i.val)
  obtain ⟨hlen,hguard,z,hr,_⟩ :=
    (filtered_accepts_iff
      (RegularFullOddOverflow.InvEdge TargetEdge)
      (RegularFullOddOverflow.InvFinal TargetEdge TargetFinal (q k))
      SourceGuard (Agent107.FoldedTransducer.initial 1,TargetState.start) xs).mp hprod
  have hk : 3 ≤ k := by simpa only [xs,List.length_ofFn] using hlen
  have halt : xs.take 3 = [16,0,4] ∨ xs.take 3 = [16,0,13] ∨
      xs.take 3 = [16,9,13] := by
    cases hx : xs with
    | nil => simp only [hx,List.length_nil] at hlen; omega
    | cons a rest =>
      cases rest with
      | nil => simp only [hx,List.length_cons,List.length_nil] at hlen; omega
      | cons b rest =>
        cases rest with
        | nil => simp only [hx,List.length_cons,List.length_nil] at hlen; omega
        | cons c tail =>
          have hr' : Run (RegularFullOddOverflow.InvEdge TargetEdge)
              (Agent107.FoldedTransducer.initial 1,TargetState.start)
              (a :: b :: c :: tail) z := by simpa only [hx] using hr
          simpa [hx] using first_three_run a b c tail z hr'
  unfold SourceGuard Agent124.Forward.Mem at hguard
  rcases halt with hbad | hbad | hgood
  · rw [hbad,AOddSourcePrefix.excluded_1604] at hguard
    exact False.elim (Bool.false_ne_true hguard)
  · rw [hbad,AOddSourcePrefix.excluded_16013] at hguard
    exact False.elim (Bool.false_ne_true hguard)
  · exact (input_three q k hk).symm.trans hgood

private theorem same_source_overflow (t m K : Nat) (e f : Nat → Nat)
    (u : List Nat) (ht : 6 ≤ t)
    (he : Canonical (orbit 196 (t - 3)) e (m + 5))
    (hword : wordPrefix (columnSum e (m + 5)) (m + 5) =
      mirror (7 :: 7 :: u))
    (hf : Canonical (orbit 196 (t - 4)) f K) :
    DecimalDigits.carry (columnSum f K) K = 1 := by
  have hw := hword.trans (mirror_target u)
  have hzero : columnSum e (m + 5) 0 = 7 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum e (m + 5)) (m + 5)
      (7 :: 7 :: (mirror u ++ [7,7])) hw 0 (by omega)
  have hone : columnSum e (m + 5) 1 = 7 := by
    simpa using ZeroGapBWhole.prefix_value (columnSum e (m + 5)) (m + 5)
      (7 :: 7 :: (mirror u ++ [7,7])) hw 1 (by omega)
  have he' : Canonical (orbit 196 ((t - 4) + 1)) e (m + 5) := by
    simpa only [show (t - 4) + 1 = t - 3 by omega] using he
  exact ANongrowthEntry.canonical_sevens_incoming_overflow (t - 4) K (m + 5)
    f e (by omega) (by omega) hf he' hzero hone

/-- The earlier complete-A first-hit product has no nongrowth entrance
alternative: its same time-(t-4) source overflows and has width m+4. -/
theorem first_hit_full_A_overflow_incoming (t m : Nat) (d : Nat → Nat)
    (ht : 102 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d (m + 6))
    (hp : wordPrefix (columnSum d (m + 6)) (m + 5) = ZeroGapA.target m 0)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    m % 2 = 1 ∧ ∃ e : Nat → Nat, ∃ u : List Nat, ∃ f : Nat → Nat,
      Canonical (orbit 196 (t - 3)) e (m + 5) ∧
      DecimalDigits.carry (columnSum e (m + 5)) (m + 5) = 0 ∧
      2 * u.length = m + 1 ∧ 1 ≤ u.length ∧
      Accepts TargetEdge TargetFinal .start (7 :: 7 :: u) ∧
      wordPrefix (columnSum e (m + 5)) (m + 5) = mirror (7 :: 7 :: u) ∧
      Canonical (orbit 196 (t - 4)) f (m + 4) ∧
      nextWidth (columnSum f (m + 4)) (m + 4) = m + 5 ∧
      DecimalDigits.carry (columnSum f (m + 4)) (m + 4) = 1 ∧
      RegularFullOddOverflow.productAccept TargetEdge TargetFinal .start
        (u.length + 1)
        (fun i => ((wordPrefix (columnSum f (m + 4)) (m + 4))[i]?).getD 0) := by
  obtain ⟨hodd,e,u,f,K,he,hce,hu,hup,haccept,hword,hf,hW,hin⟩ :=
    ReflectedANineActual.first_hit_full_A_incoming_product t m d ht hm hcan hp hfirst
  have hg := same_source_overflow t m K e f u (by omega) he hword hf
  obtain ⟨hK,hprod⟩ := hin hg
  subst K
  exact ⟨hodd,e,u,f,he,hce,hu,hup,haccept,hword,hf,hW,hg,hprod⟩

/-- In the exact late guarded range, the complete-A first-hit case forces
the same incoming source prefix [16,9,13]. Its full physical product and
canonical ordinary source are retained along with the forced overflow. -/
theorem first_hit_full_A_guarded_prefix (t m : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d (m + 6))
    (hp : wordPrefix (columnSum d (m + 6)) (m + 5) = ZeroGapA.target m 0)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    m % 2 = 1 ∧ ∃ e : Nat → Nat, ∃ u : List Nat, ∃ f : Nat → Nat,
      Canonical (orbit 196 (t - 3)) e (m + 5) ∧
      DecimalDigits.carry (columnSum e (m + 5)) (m + 5) = 0 ∧
      2 * u.length = m + 1 ∧ 1 ≤ u.length ∧
      Accepts TargetEdge TargetFinal .start (7 :: 7 :: u) ∧
      wordPrefix (columnSum e (m + 5)) (m + 5) = mirror (7 :: 7 :: u) ∧
      Canonical (orbit 196 (t - 4)) f (m + 4) ∧
      nextWidth (columnSum f (m + 4)) (m + 4) = m + 5 ∧
      DecimalDigits.carry (columnSum f (m + 4)) (m + 4) = 1 ∧
      GuardedProduct (u.length + 1)
        (fun i => ((wordPrefix (columnSum f (m + 4)) (m + 4))[i]?).getD 0) ∧
      wordPrefix (columnSum f (m + 4)) 3 = [16,9,13] := by
  obtain ⟨hodd,e,u,f,K,he,hce,hu,hup,haccept,hword,hf,hW,hin⟩ :=
    first_hit_full_A_guarded_incoming t m d ht hm hcan hp hfirst
  have hg := same_source_overflow t m K e f u (by omega) he hword hf
  obtain ⟨hK,hprod⟩ := hin hg
  subst K
  have hthree := guarded_product_prefix (u.length + 1)
    (fun i => ((wordPrefix (columnSum f (m + 4)) (m + 4))[i]?).getD 0) hprod
  have hv0 := ZeroGapBWhole.prefix_value (columnSum f (m + 4)) (m + 4)
    (wordPrefix (columnSum f (m + 4)) (m + 4)) rfl 0 (by omega)
  have hv1 := ZeroGapBWhole.prefix_value (columnSum f (m + 4)) (m + 4)
    (wordPrefix (columnSum f (m + 4)) (m + 4)) rfl 1 (by omega)
  have hv2 := ZeroGapBWhole.prefix_value (columnSum f (m + 4)) (m + 4)
    (wordPrefix (columnSum f (m + 4)) (m + 4)) rfl 2 (by omega)
  simp only [List.getD_eq_getElem?_getD] at hv0 hv1 hv2
  have hprefix : wordPrefix (columnSum f (m + 4)) 3 = [16,9,13] := by
    calc
      wordPrefix (columnSum f (m + 4)) 3 =
          [columnSum f (m + 4) 0,columnSum f (m + 4) 1,
            columnSum f (m + 4) 2] := by
        rw [wordPrefix_eq_range_map]
        rfl
      _ = [16,9,13] := by simpa only [← hv0,← hv1,← hv2] using hthree
  exact ⟨hodd,e,u,f,he,hce,hu,hup,haccept,hword,hf,hW,hg,hprod,hprefix⟩

#print axioms guarded_product_prefix
#print axioms first_hit_full_A_overflow_incoming
#print axioms first_hit_full_A_guarded_prefix
end Direct196Overflow.ReflectedANineEntrance
