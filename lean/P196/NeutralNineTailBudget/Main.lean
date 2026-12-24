import P196.NeutralNineTailBudget.Physical

/-! Global neutral LEFT20 tail budget across the original228-cycle.
No period76 premise is imposed on the cap words. The offset84 comes from
114 exact even erosions and30 actual moves, after the checked phase26
charge obstruction removes the sole nonmoving all-nine stasis.
This source is pending actual compilation and official replay. -/
namespace NeutralNineTailBudget

open NeutralNineLeftCharge

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Direct constructor-facing projection, with the actual final227-to0
edge included. The even equality also certifies that its right-hand side
is positive before a finite-domain implementation subtracts one. -/
theorem left20_run_edges (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20)
    (hc : LeftCaps228 P) (t : Nat) (ht : t<228) :
    tailNines (P t)≤20 ∧
      (t%2=0 → tailNines (P ((t+1)%228))+1=tailNines (P t)+move t) ∧
      (t%2=1 → tailNines (P t)+move t≤tailNines (P ((t+1)%228))) := by
  refine ⟨?_,?_,?_⟩
  · have hb := tailNines_bound (P t)
    rw [hw t ht] at hb
    exact hb
  · intro he
    exact even_run (P t) (P ((t+1)%228)) t (hw t ht)
      (hw _ (Nat.mod_lt _ (by decide))) he
      (no_all_nine_at26 P hw hc t ht) (hc t ht)
  · intro ho
    exact odd_run (P t) (P ((t+1)%228)) t (hw t ht)
      (hw _ (Nat.mod_lt _ (by decide))) ho (hc t ht)

/-- Extra neutral-suffix growth on the odd source2k+1, in original cap order. -/
def oddGain (P : Nat → List Nat) (k : Nat) : Int :=
  (tailNines (P ((2*k+2)%228)):Int)-(tailNines (P (2*k+1)):Int)-
    (move (2*k+1):Int)

theorem even_row (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20)
    (hc : LeftCaps228 P) (k : Nat) (hk : k<114) :
    tailNines (P (2*k+1))+1=tailNines (P (2*k))+move (2*k) := by
  have hs : 2*k<228 := by omega
  have ht : 2*k+1<228 := by omega
  have h := even_run (P (2*k)) (P ((2*k+1)%228)) (2*k)
    (hw _ hs) (hw _ (Nat.mod_lt _ (by decide))) (by omega)
    (no_all_nine_at26 P hw hc (2*k) hs) (hc (2*k) hs)
  simpa only [Nat.mod_eq_of_lt ht] using h

theorem odd_gain_nonnegative (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20)
    (hc : LeftCaps228 P) (k : Nat) (hk : k<114) :
    0≤oddGain P k := by
  have hs : 2*k+1<228 := by omega
  have h := odd_run (P (2*k+1)) (P ((2*k+2)%228)) (2*k+1)
    (hw _ hs) (hw _ (Nat.mod_lt _ (by decide))) (by omega) (hc (2*k+1) hs)
  unfold oddGain
  omega

private theorem int_sum_append (A B : List Int) :
    (A++B).sum=A.sum+B.sum := by
  induction A with
  | nil => simp only [List.nil_append,List.sum_nil,Int.zero_add]
  | cons x A ih =>
      simp only [List.cons_append,List.sum_cons,ih]
      omega

private theorem prefix_balance (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20)
    (hc : LeftCaps228 P) : ∀ n, n≤114 →
      ((List.range n).map (oddGain P)).sum+
        ((List.range n).map pairMoves).sum-(n:Int)=
          (tailNines (P ((2*n)%228)):Int)-(tailNines (P 0):Int) := by
  intro n
  induction n with
  | zero =>
      intro _
      simp only [List.range_zero,List.map_nil,List.sum_nil,Nat.mul_zero,
        Nat.zero_mod,Int.ofNat_zero,Int.zero_add,Int.sub_zero,Int.sub_self]
  | succ n ih =>
      intro hn
      have hnlt : n<114 := by omega
      have he := even_row P hw hc n hnlt
      have hh := ih (by omega)
      have hni : 2*n<228 := by omega
      rw [Nat.mod_eq_of_lt hni] at hh
      have hidx : 2*(n+1)=2*n+2 := by omega
      rw [hidx]
      simp only [List.range_succ,List.map_append,int_sum_append,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
      unfold oddGain pairMoves at hh ⊢
      omega

/-- Necessary global growth budget for actual independent228 LEFT20 rows.
Every summand is nonnegative and their exact sum is84. -/
theorem left20_tail_budget (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20)
    (hc : LeftCaps228 P) :
    (∀ k, k<114 → 0≤oddGain P k) ∧
      ((List.range 114).map (oddGain P)).sum=84 := by
  refine ⟨odd_gain_nonnegative P hw hc,?_⟩
  have h := prefix_balance P hw hc 114 (by decide)
  change ((List.range 114).map (oddGain P)).sum+
    ((List.range 114).map pairMoves).sum-114=
      (tailNines (P 0):Int)-(tailNines (P 0):Int) at h
  rw [move_total228] at h
  omega

#print axioms left20_run_edges
#print axioms even_row
#print axioms odd_gain_nonnegative
#print axioms left20_tail_budget
end NeutralNineTailBudget
