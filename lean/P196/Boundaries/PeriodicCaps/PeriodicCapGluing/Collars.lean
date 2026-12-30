import P196.Boundaries.Seam228.SpatialFourBulk.Core
import P196.Boundaries.UniformCaps.UniformCapGluing.Core

/-! Exact directional ports of a complete period-four collar. Every carry
in these statements is produced by the original finite normalization. -/
namespace PeriodicCapGluing.SpatialFour
open N228SpatialFourBulk
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem cell_bound (t s : Nat) : cell t s ≤ 18 :=
  (actual_bulk_facts t s).1 _ (by simp [word])

theorem cell_nonneutral (t s : Nat) : cell t s ≠ 9 :=
  (actual_bulk_facts t s).2.1

theorem cell_four (t s : Nat) : cell t (s+4)=cell t s := by
  simp only [cell,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem carry_reset (x b : Nat) (hx : x≤18) (hn : x≠9) (hb : b≤1) :
    (x+b)/10=x/10 := by omega

private theorem bounded_append (A B : List Nat) (hA : bounded A) (hB : bounded B) :
    bounded (A++B) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hA x h
  · exact hB x h

private theorem bounded_reverse (A : List Nat) (hA : bounded A) : bounded A.reverse := by
  simpa only [bounded,List.mem_reverse] using hA

private theorem reset_snoc (A : List Nat) (x b : Nat)
    (hA : bounded A) (hx : x≤18) (hn : x≠9) (hb : b≤1) :
    exitCarry (A++[x]) b=x/10 := by
  rw [exit_append]
  simp only [exitCarry]
  exact carry_reset x _ hx hn (exit_bound A b hb hA)

private theorem first_three_bound (t s : Nat) :
    bounded [cell t s,cell t (s+1),cell t (s+2)] := by
  intro x hx
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact cell_bound t s
  · exact cell_bound t (s+1)
  · exact cell_bound t (s+2)

private theorem last_three_reverse_bound (t s : Nat) :
    bounded [cell t (s+3),cell t (s+2),cell t (s+1)] := by
  intro x hx
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl
  · exact cell_bound t (s+3)
  · exact cell_bound t (s+2)
  · exact cell_bound t (s+1)

private theorem last_two_reverse_bound (t s : Nat) :
    bounded [cell t (s+3),cell t (s+2)] := by
  intro x hx
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl
  · exact cell_bound t (s+3)
  · exact cell_bound t (s+2)

/-- A physical low carry becomes the cyclic bulk carry after one complete
tile, regardless of the arbitrary finite prefix. -/
theorem left_collar_exit (P : List Nat) (t s b : Nat)
    (hP : bounded P) (hb : b≤1) :
    exitCarry (P++word t s) b=N228SpatialFourBulk.lowIn t s := by
  change exitCarry (P++([cell t s,cell t (s+1),cell t (s+2)]++[cell t (s+3)])) b = _
  rw [← List.append_assoc]
  exact reset_snoc _ _ _ (bounded_append _ _ hP (first_three_bound t s))
    (cell_bound t (s+3)) (cell_nonneutral t (s+3)) hb

/-- The reverse scan through the right collar likewise forces its cyclic
high carry. No free internal carry bit is introduced. -/
theorem right_collar_exit (R : List Nat) (t s b : Nat)
    (hR : bounded R) (hb : b≤1) :
    exitCarry (word t s++R).reverse b=N228SpatialFourBulk.highIn t s := by
  have hr : (word t s++R).reverse =
      (R.reverse++[cell t (s+3),cell t (s+2),cell t (s+1)])++[cell t s] := by
    simp only [word,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,List.append_assoc]
  rw [hr]
  exact reset_snoc _ _ _
    (bounded_append _ _ (bounded_reverse R hR) (last_three_reverse_bound t s))
    (cell_bound t s) (cell_nonneutral t s) hb

theorem right_low_head (R : List Nat) (t s : Nat) :
    ∃ D, digits (word t s++R) (N228SpatialFourBulk.lowIn t s)=
      lowDigit t s::D := by
  refine ⟨_,rfl⟩

/-- The first high-normalized digit of the right collar is stabilized by
the next nonneutral cell, even with an arbitrary physical suffix. -/
theorem right_high_head (R : List Nat) (t s b : Nat)
    (hR : bounded R) (hb : b≤1) :
    ∃ D, (digits (word t s++R).reverse b).reverse=highDigit t s::D := by
  let T := [cell t (s+1),cell t (s+2),cell t (s+3)]++R
  have hT : T.reverse=(R.reverse++[cell t (s+3),cell t (s+2)])++[cell t (s+1)] := by
    simp only [T,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,List.append_assoc]
  have he : exitCarry T.reverse b=cell t (s+1)/10 := by
    rw [hT]
    exact reset_snoc _ _ _
      (bounded_append _ _ (bounded_reverse R hR) (last_two_reverse_bound t s))
      (cell_bound t (s+1)) (cell_nonneutral t (s+1)) hb
  have hQ : word t s++R=cell t s::T := rfl
  rw [hQ,List.reverse_cons,digits_append,he]
  refine ⟨(digits T.reverse b).reverse,?_⟩
  simp only [digits,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,List.cons_append,highDigit,
    N228SpatialFourBulk.highIn]

/-- The final high-normalized digit of the left collar is the periodic
predecessor digit used by the shifted synthetic right frame. -/
theorem left_high_last (P : List Nat) (t s : Nat) :
    ∃ D, (digits (P++word t s).reverse (N228SpatialFourBulk.highIn t s)).reverse=
      D++[highDigit t (s+3)] := by
  let A := P++[cell t s,cell t (s+1),cell t (s+2)]
  have hQ : P++word t s=A++[cell t (s+3)] := by
    simp only [A,word,List.append_assoc,List.cons_append,List.nil_append]
  have hc : N228SpatialFourBulk.highIn t (s+3+1)=
      N228SpatialFourBulk.highIn t s := by
    simp only [N228SpatialFourBulk.highIn,Nat.add_assoc,show 3+1=4 from rfl,cell_four]
  rw [hQ,List.reverse_append]
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
    digits,List.reverse_cons]
  refine ⟨(digits A.reverse ((cell t (s+3)+N228SpatialFourBulk.highIn t s)/10)).reverse,?_⟩
  simp only [highDigit,hc]

/-- All five interface conditions needed to glue the two complete physical
cap checks across a nonconstant tile. -/
theorem collar_interfaces (f : CapFrame) (P R : List Nat) (t s : Nat)
    (hf : Shape f) (hP : bounded P) (hR : bounded R) :
    exitCarry (P++word t s) f.lowIn=N228SpatialFourBulk.lowIn t s ∧
    exitCarry (word t s++R).reverse f.highIn=N228SpatialFourBulk.highIn t s ∧
    (∃ D, digits (word t s++R) (N228SpatialFourBulk.lowIn t s)=lowDigit t s::D) ∧
    (∃ D, (digits (word t s++R).reverse f.highIn).reverse=highDigit t s::D) ∧
    (∃ D, (digits (P++word t s).reverse (N228SpatialFourBulk.highIn t s)).reverse=
      D++[highDigit t (s+3)]) := by
  exact ⟨left_collar_exit P t s f.lowIn hP hf.lowIn,
    right_collar_exit R t s f.highIn hR hf.highIn,
    right_low_head R t s,right_high_head R t s f.highIn hR hf.highIn,
    left_high_last P t s⟩

#print axioms left_collar_exit
#print axioms right_collar_exit
#print axioms right_low_head
#print axioms right_high_head
#print axioms left_high_last
#print axioms collar_interfaces
end PeriodicCapGluing.SpatialFour
