import P196.Direct196Overflow.ReflectedANineActual
import P196.Direct196Overflow.RegularPrefixGuard

/-!
Apply the existing first-three source filter to the exact physical product.
The guard reads the source, not its emitted target, and is supplied by the
same canonical ordinary196 row at time t-4. No intersection theorem or
finite membership computation is repeated here.
-/
namespace Direct196Overflow.ReflectedANineGuarded
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open RegularInverse RegularPrefixGuard ReflectedANine
open P196.Agent9.InverseFibers (mirror)

def SourceGuard (xs : List Nat) : Prop :=
  Agent124.Forward.Mem Agent124.FwdW3.fset xs

def GuardedProduct (k : Nat) (q : Nat → Nat) : Prop :=
  Accepts
    (productStep (RegularFullOddOverflow.InvEdge TargetEdge)
      (guardStep SourceGuard))
    (productFinal
      (RegularFullOddOverflow.InvFinal TargetEdge TargetFinal (q k)) guardFinal)
    ((Agent107.FoldedTransducer.initial 1, TargetState.start), GuardState.start)
    (List.ofFn (fun i : Fin k => q i.val))

private theorem half_first_three (q : Nat → Nat) (L k : Nat)
    (hk : 3 ≤ k) (hfit : k ≤ L) :
    (List.ofFn (fun i : Fin k => ((wordPrefix q L)[i.val]?).getD 0)).take 3 =
      wordPrefix q 3 := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_ofFn,prefix_length]
    omega
  · intro i hi hj
    have hi3 : i < 3 := by simpa only [prefix_length] using hj
    have hL := ZeroGapBWhole.prefix_value q L (wordPrefix q L) rfl i (by omega)
    have h3 := ZeroGapBWhole.prefix_value q 3 (wordPrefix q 3) rfl i hi3
    have he := hL.symm.trans h3
    simpa only [List.getElem_take,List.getElem_ofFn,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some] using he

private theorem actual_late_product (t L k : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L) (ht : 100 ≤ t)
    (hk : 3 ≤ k) (hfit : k ≤ L)
    (hp : RegularFullOddOverflow.productAccept TargetEdge TargetFinal .start k
      (fun i => ((wordPrefix (columnSum d L) L)[i]?).getD 0)) :
    GuardedProduct k
      (fun i => ((wordPrefix (columnSum d L) L)[i]?).getD 0) := by
  let q : Nat → Nat := fun i => ((wordPrefix (columnSum d L) L)[i]?).getD 0
  let s := List.ofFn (fun i : Fin k => q i.val)
  have hfirst : s.take 3 = wordPrefix (columnSum d L) 3 :=
    half_first_three (columnSum d L) L k hk hfit
  have hg := late_canonical_guard t L d s hcan ht
    (by simpa only [s,List.length_ofFn] using hk) hfirst
  exact (filtered_accepts_iff
    (RegularFullOddOverflow.InvEdge TargetEdge)
    (RegularFullOddOverflow.InvFinal TargetEdge TargetFinal (q k))
    SourceGuard (Agent107.FoldedTransducer.initial 1,TargetState.start) s).mpr
      ⟨hg.1,hg.2,hp⟩

/-- The original complete-A first-hit case supplies the late forward guard
on its SAME incoming time-(t-4) source. Only the actual overflowing branch
is strengthened; no finite guard exclusion or occurrence is assumed. -/
theorem first_hit_full_A_guarded_incoming (t m : Nat) (d : Nat → Nat)
    (ht : 104 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d (m + 6))
    (hp : wordPrefix (columnSum d (m + 6)) (m + 5) = ZeroGapA.target m 0)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    m % 2 = 1 ∧ ∃ e : Nat → Nat, ∃ u : List Nat, ∃ f : Nat → Nat, ∃ K : Nat,
      Canonical (orbit 196 (t - 3)) e (m + 5) ∧
      DecimalDigits.carry (columnSum e (m + 5)) (m + 5) = 0 ∧
      2 * u.length = m + 1 ∧ 1 ≤ u.length ∧
      Accepts TargetEdge TargetFinal .start (7 :: 7 :: u) ∧
      wordPrefix (columnSum e (m + 5)) (m + 5) = mirror (7 :: 7 :: u) ∧
      Canonical (orbit 196 (t - 4)) f K ∧
      nextWidth (columnSum f K) K = m + 5 ∧
      (DecimalDigits.carry (columnSum f K) K = 1 →
        K = m + 4 ∧
        GuardedProduct (u.length + 1)
          (fun i => ((wordPrefix (columnSum f K) K)[i]?).getD 0)) := by
  obtain ⟨hodd,e,u,f,K,he,hce,hu,hup,haccept,hword,hf,hW,hin⟩ :=
    ReflectedANineActual.first_hit_full_A_incoming_product t m d
      (by omega) (by omega) hcan hp hfirst
  refine ⟨hodd,e,u,f,K,he,hce,hu,hup,haccept,hword,hf,hW,?_⟩
  intro hg
  obtain ⟨hK,hprod⟩ := hin hg
  exact ⟨hK,actual_late_product (t - 4) K (u.length + 1) f hf
    (by omega) (by omega) (by omega) hprod⟩

#print axioms first_hit_full_A_guarded_incoming
end Direct196Overflow.ReflectedANineGuarded
