import P196.NeutralNineCap.EightBulkOpeningHead
import P196.NeutralNineCap.EightBulkOpeningSecondNineArithmetic

/-! Actual opening edges exclude root second coefficients9 and18.
The exact same third coefficient and remaining tail determine each
reverse carry and coefficient update. The local theorem uses three edges
and the actual odd first-tail exits at rows1 and3. The global theorem
obtains those exits and all four first heads from checked OpeningHead.
-/
namespace NeutralNineCap.EightBulkOpeningSecondNine

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkOpeningSecondNineArithmetic

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private def headAtParity (p : Nat) : Nat := if p=0 then 0 else 10
private def secondAtParity (p u z d : Nat) : Nat :=
  if p=0 then evenSecond u z d else oddSecond u z d
private def thirdAtParity (p u z d : Nat) : Nat :=
  if p=0 then evenThird u z d else oddThird u z d

private theorem normalizer_columns :
    ∀ p : Fin 2, ∀ u z : Fin 19, ∀ d : Fin 2,
    (prefixFrame (rightFrameAt p.val)
      (word p.val++[headAtParity p.val,u.val,z.val]) d.val).getD 9 0 =
        secondAtParity p.val u.val z.val d.val ∧
    (prefixFrame (rightFrameAt p.val)
      (word p.val++[headAtParity p.val,u.val,z.val]) d.val).getD 10 0 =
        thirdAtParity p.val u.val z.val d.val := by
  decide +kernel

private theorem clock_fields : ∀ t : Fin 3,
    word t.val=word (t.val%2) ∧
    (rightFrameAt t.val).lowIn=(rightFrameAt (t.val%2)).lowIn ∧
    (rightFrameAt t.val).highLeft0=(rightFrameAt (t.val%2)).highLeft0 ∧
    (rightFrameAt t.val).highLeft1=(rightFrameAt (t.val%2)).highLeft1 ∧
    (rightFrameAt t.val).targetLeft=[] ∧
    (word t.val).length=8 ∧ (word (t.val+1)).length=8 := by
  decide +kernel

private theorem source_bounds (t a u z : Nat) (T Z : List Nat)
    (ha : Accept (rightFrameAt t) (word t++(a::u::z::T)) Z) :
    u≤18 ∧ z≤18 ∧ exitCarry T.reverse (rightFrameAt t).highIn≤1 := by
  have hu := ha.1 u (List.mem_append_right _
    (List.mem_cons_of_mem _ List.mem_cons_self))
  have hz := ha.1 z (List.mem_append_right _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hf := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hhi : (rightFrameAt t).highIn≤1 := hf.highIn
  have hb := exit_bound T.reverse (rightFrameAt t).highIn hhi
    (fun q hq => ha.1 q (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_reverse.mp hq))))))
  exact ⟨hu,hz,hb⟩

private theorem take_three (W : List Nat) (hW : W.length=8)
    (a u z : Nat) (T V : List Nat) :
    ((W++(a::u::z::T))++V).take 11=W++[a,u,z] := by
  have he : (W++(a::u::z::T))++V=(W++[a,u,z])++(T++V) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have hl : (W++[a,u,z]).length=11 := by simp [hW]
  rw [he,List.take_append_of_le_length (by omega)]
  exact List.take_of_length_le (by omega)

private theorem target_columns (t : Fin 3) (a u z : Nat) :
    (word (t.val+1)++[a,u,z]).getD 9 0=u ∧
    (word (t.val+1)++[a,u,z]).getD 10 0=z := by
  have ht : t.val=0 ∨ t.val=1 ∨ t.val=2 := by omega
  rcases ht with ht|ht|ht <;> simp only [ht] <;> constructor <;> rfl

private theorem actual_columns (t : Fin 3) (u z U Z : Nat) (T V : List Nat)
    (ha : Accept (rightFrameAt t.val)
      (word t.val++(headAtParity (t.val%2)::u::z::T))
      (word (t.val+1)++(headAtParity ((t.val+1)%2)::U::Z::V))) :
    U=secondAtParity (t.val%2) u z
      (exitCarry T.reverse (rightFrameAt t.val).highIn) ∧
    Z=thirdAtParity (t.val%2) u z
      (exitCarry T.reverse (rightFrameAt t.val).highIn) := by
  rcases clock_fields t with ⟨hw,hl,h0,h1,hleft,hlen,hnlen⟩
  let d := exitCarry T.reverse (rightFrameAt t.val).highIn
  have hi : (word t.val++[headAtParity (t.val%2),u,z])++T =
      word t.val++(headAtParity (t.val%2)::u::z::T) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have hp := take_window_prefix (rightFrameAt t.val)
    (word t.val++[headAtParity (t.val%2),u,z]) T
  rw [hi,ha.2.2.1] at hp
  simp only [List.length_append,List.length_cons,List.length_nil,
    hlen,hleft,List.nil_append] at hp
  rw [take_three _ hnlen] at hp
  have h9 := congrArg (fun W : List Nat => W.getD 9 0) hp
  have h10 := congrArg (fun W : List Nat => W.getD 10 0) hp
  dsimp only at h9 h10
  have htgt := target_columns t (headAtParity ((t.val+1)%2)) U Z
  rw [htgt.1] at h9
  rw [htgt.2] at h10
  have hnorm : prefixFrame (rightFrameAt t.val)
      (word t.val++[headAtParity (t.val%2),u,z]) d =
      prefixFrame (rightFrameAt (t.val%2))
        (word (t.val%2)++[headAtParity (t.val%2),u,z]) d := by
    simp only [prefixFrame,hw,hl,h0,h1]
  rw [hnorm] at h9 h10
  have hb := source_bounds t.val (headAtParity (t.val%2)) u z T _ ha
  have ht := normalizer_columns ⟨t.val%2,Nat.mod_lt _ (by decide)⟩
    ⟨u,by omega⟩ ⟨z,by omega⟩ ⟨d,by dsimp only [d]; omega⟩
  dsimp only at ht
  exact ⟨h9.trans ht.1,h10.trans ht.2⟩

/-- Three complete original edges and the actual odd first-tail carries
exclude both proposed root second values. Every coefficient and tail is
shared between its physical edge and its quotient condition. -/
theorem three_edges_root_second_not_nines
    (u0 z0 u1 z1 u2 z2 u3 z3 : Nat) (T0 T1 T2 T3 : List Nat)
    (h0 : Accept (rightFrameAt 0) (word 0++(0::u0::z0::T0))
      (word 1++(10::u1::z1::T1)))
    (h1 : Accept (rightFrameAt 1) (word 1++(10::u1::z1::T1))
      (word 2++(0::u2::z2::T2)))
    (h2 : Accept (rightFrameAt 2) (word 2++(0::u2::z2::T2))
      (word 3++(10::u3::z3::T3)))
    (hc1 : exitCarry (u1::z1::T1).reverse (rightFrameAt 1).highIn=0)
    (hc3 : exitCarry (u3::z3::T3).reverse (rightFrameAt 3).highIn=0) :
    u0≠9 ∧ u0≠18 := by
  let d0 := exitCarry T0.reverse (rightFrameAt 0).highIn
  let d1 := exitCarry T1.reverse (rightFrameAt 1).highIn
  let d2 := exitCarry T2.reverse (rightFrameAt 2).highIn
  let d3 := exitCarry T3.reverse (rightFrameAt 3).highIn
  have hk1 : firstTailCarry u1 z1 d1=0 := by
    simpa only [firstTailCarry,d1,List.reverse_cons,exit_append,exitCarry] using hc1
  have hk3 : firstTailCarry u3 z3 d3=0 := by
    simpa only [firstTailCarry,d3,List.reverse_cons,exit_append,exitCarry] using hc3
  have e0 := actual_columns (0 : Fin 3) u0 z0 u1 z1 T0 T1 h0
  have e1 := actual_columns (1 : Fin 3) u1 z1 u2 z2 T1 T2 h1
  have e2 := actual_columns (2 : Fin 3) u2 z2 u3 z3 T2 T3 h2
  change u1=evenSecond u0 z0 d0 ∧ z1=evenThird u0 z0 d0 at e0
  change u2=oddSecond u1 z1 d1 ∧ z2=oddThird u1 z1 d1 at e1
  change u3=evenSecond u2 z2 d2 ∧ z3=evenThird u2 z2 d2 at e2
  exact three_edges_second_not_nines e0.1 e0.2 e1.1 e1.2 e2.1 e2.2 hk1 hk3

private theorem split_three (W : List Nat) (hw : 3≤W.length) :
    W=W.headD 0::W.tail.headD 0::W.tail.tail.headD 0::W.tail.tail.tail := by
  cases W with
  | nil => simp only [List.length_nil] at hw; omega
  | cons a V =>
      cases V with
      | nil => simp only [List.length_cons,List.length_nil] at hw; omega
      | cons u U =>
          cases U with
          | nil => simp only [List.length_cons,List.length_nil] at hw; omega
          | cons z T => rfl

/-- Every complete eight-edge opening chain of free width at least3 has
root second coefficient different from9 and18. No selected deeper trace,
return, fixed cap width beyond the initial bound, or extra copy is assumed. -/
theorem opening_root_second_not_nines (R : Nat → List Nat)
    (h : ∀ t, t<8 → Accept (rightFrameAt t)
      (word t++R t) (word (t+1)++R (t+1)))
    (hwidth : 3≤(R 0).length) :
    (R 0).tail.headD 0≠9 ∧ (R 0).tail.headD 0≠18 := by
  have widths : ∀ t, t≤3 → (R t).length=(R 0).length := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        have hn : EightBulkRotation.next t=t+1 := by
          unfold EightBulkRotation.next
          omega
        have ha : Accept (rightFrameAt t) (word t++R t)
            (word (EightBulkRotation.next t)++R (t+1)) := by
          simpa only [hn] using h t (by omega)
        exact (EightBulkSmallCaps.accepted_cap_length_all t _ _ ha).trans
          (ih (by omega))
  have heads := EightBulkOpeningHead.opening_heads_and_odd_carries R h (by omega)
  have h01 := heads (0 : Fin 4)
  have h23 := heads (1 : Fin 4)
  change (R 0).headD 0=0 ∧ (R 1).headD 0=10 ∧
    exitCarry (R 1).tail.reverse (rightFrameAt 1).highIn=0 at h01
  change (R 2).headD 0=0 ∧ (R 3).headD 0=10 ∧
    exitCarry (R 3).tail.reverse (rightFrameAt 3).highIn=0 at h23
  let u : Nat → Nat := fun t => (R t).tail.headD 0
  let z : Nat → Nat := fun t => (R t).tail.tail.headD 0
  let T : Nat → List Nat := fun t => (R t).tail.tail.tail
  have row0 : R 0=0::u 0::z 0::T 0 := by
    have he := split_three (R 0) hwidth
    simpa only [u,z,T,h01.1] using he
  have row1 : R 1=10::u 1::z 1::T 1 := by
    have he := split_three (R 1) (by rw [widths 1 (by decide)]; exact hwidth)
    simpa only [u,z,T,h01.2.1] using he
  have row2 : R 2=0::u 2::z 2::T 2 := by
    have he := split_three (R 2) (by rw [widths 2 (by decide)]; exact hwidth)
    simpa only [u,z,T,h23.1] using he
  have row3 : R 3=10::u 3::z 3::T 3 := by
    have he := split_three (R 3) (by rw [widths 3 (by decide)]; exact hwidth)
    simpa only [u,z,T,h23.2.1] using he
  apply three_edges_root_second_not_nines
    (u 0) (z 0) (u 1) (z 1) (u 2) (z 2) (u 3) (z 3) (T 0) (T 1) (T 2) (T 3)
  · simpa only [row0,row1] using h 0 (by decide)
  · simpa only [row1,row2] using h 1 (by decide)
  · simpa only [row2,row3] using h 2 (by decide)
  · simpa only [row1,List.tail_cons] using h01.2.2
  · simpa only [row3,List.tail_cons] using h23.2.2

#print axioms three_edges_root_second_not_nines
#print axioms opening_root_second_not_nines

end NeutralNineCap.EightBulkOpeningSecondNine
