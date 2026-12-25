import P196.NeutralNineCap.EightBulkOpeningHead

/-! A width-independent attachment restriction at the first moving crop.
The opening theorem fixes the same source head and reverse tail carry.
The next output uses the actual second coefficient and the actual reverse
carry beyond it; these quantities are never chosen independently.
-/
namespace NeutralNineCap.EightBulkFirstCropPositive

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

private theorem second_prefix_table : ∀ y : Fin 19, ∀ b : Fin 2,
    (prefixFrame (rightFrameAt 7) (word 7++[10,y.val]) b.val).getD 9 0
      =(y.val+1)%10+(y.val+b.val)%10 := by
  decide +kernel

private theorem positive_next_digit (y b : Nat) (h : (y+b)/10=0) :
    0<(y+1)%10+(y+b)%10 := by
  omega

/-- An actual phase7 source with head10, a second coefficient, and zero
reverse carry from its same tail has a positive free target head after
the moving crop. The complete physical acceptance predicate is retained. -/
theorem phase_seven_crop_head_positive (y : Nat) (T Z : List Nat)
    (ha : Accept (rightFrameAt 7) (word 7++(10::y::T)) (word 8++Z))
    (hcarry : exitCarry (y::T).reverse (rightFrameAt 7).highIn=0) :
    0<Z.headD 0 := by
  let b := exitCarry T.reverse (rightFrameAt 7).highIn
  have hy0 := ha.1 y (List.mem_append_right _
    (List.mem_cons_of_mem _ List.mem_cons_self))
  have hy : y<19 := by omega
  have hb0 := exit_bound T.reverse (rightFrameAt 7).highIn (by decide)
    (fun z hz => ha.1 z (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_reverse.mp hz)))))
  have hb : b<2 := by dsimp only [b]; omega
  have hk : (y+b)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hcarry
  have hi : (word 7++[10,y])++T=word 7++(10::y::T) := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  have hp := take_window_prefix (rightFrameAt 7) (word 7++[10,y]) T
  rw [hi,ha.2.2.1] at hp
  have hlen : (word 7++[10,y]).length=10 := by rfl
  rw [hlen] at hp
  have hh := congrArg (fun L : List Nat => L.getD 9 0) hp
  have ht : (((rightFrameAt 7).targetLeft++(word 8++Z)++
      (rightFrameAt 7).targetRight).take 10).getD 9 0=Z.headD 0 := by
    cases Z <;> rfl
  dsimp only at hh
  rw [ht] at hh
  have hd := second_prefix_table ⟨y,hy⟩ ⟨b,hb⟩
  dsimp only at hd
  have hout : Z.headD 0=(y+1)%10+(y+b)%10 := hh.trans hd
  rw [hout]
  exact positive_next_digit y b hk

/-- Any full eight-edge opening chain whose initial free width is at
least2 has a positive free head at row8. In particular an independently
proposed next-block trace starting with head0 cannot attach to this
actual opening chain. No later edge or return condition is assumed. -/
theorem opening_first_crop_positive (R : Nat → List Nat)
    (h : ∀ t, t<8 → Accept (rightFrameAt t)
      (word t++R t) (word (t+1)++R (t+1)))
    (hwidth : 2≤(R 0).length) : 0<(R 8).headD 0 := by
  have widths : ∀ t, t≤7 → (R t).length=(R 0).length := by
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
        exact (EightBulkSmallCaps.accepted_cap_length_all t _ _ ha).trans (ih (by omega))
  have hlen : 2≤(R 7).length := by rw [widths 7 (by decide)]; exact hwidth
  have heads := EightBulkOpeningHead.opening_heads_and_odd_carries R h (by omega) (3 : Fin 4)
  have hhead : (R 7).headD 0=10 := heads.2.1
  have htail : exitCarry (R 7).tail.reverse (rightFrameAt 7).highIn=0 := heads.2.2
  cases he : R 7 with
  | nil => simp only [he,List.length_nil] at hlen; omega
  | cons a T =>
      cases T with
      | nil => simp only [he,List.length_cons,List.length_nil] at hlen; omega
      | cons y U =>
          have ha : a=10 := by simpa only [he,List.headD_cons] using hhead
          subst a
          apply phase_seven_crop_head_positive y U (R 8)
          · simpa only [he] using h 7 (by decide)
          · simpa only [he,List.tail_cons] using htail

#print axioms phase_seven_crop_head_positive
#print axioms opening_first_crop_positive

end NeutralNineCap.EightBulkFirstCropPositive
