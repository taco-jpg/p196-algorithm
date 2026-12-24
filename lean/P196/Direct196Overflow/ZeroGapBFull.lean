import P196.Direct196Overflow.ZeroGapBSecondActual
import P196.Direct196Overflow.RegularInverse

/-! Exact complete-word terminal contract for the existing B second-inverse
grammar. The actual source at t-2 retains the full width, zero carry, and
symmetric middle word. No inverse graph or fixed-width family is regenerated. -/
namespace Direct196Overflow.ZeroGapBFull
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open NormalizationBridge
open ZeroGapBSecond
open RegularInverse
set_option Elab.async false

def Edge (s : State) (a : Nat) (r : State) : Prop :=
  (a,r) ∈ edges s

private theorem language_run (m : Nat) (s : State) (w : List Nat)
    (hw : w ∈ language m s) :
    ∃ v z, v.length = m ∧ Run Edge s v z ∧ w = v ++ suffix z := by
  induction m generalizing s w with
  | zero =>
      change w ∈ [suffix s] at hw
      have he := List.mem_singleton.mp hw
      subst w
      exact ⟨[],s,rfl,rfl,rfl⟩
  | succ m ih =>
      change w ∈ (edges s).flatMap (fun e =>
        (language m e.2).map (fun v => e.1 :: v)) at hw
      obtain ⟨e,he,hw⟩ := List.mem_flatMap.mp hw
      rcases e with ⟨a,r⟩
      obtain ⟨w',hw',hww⟩ := List.mem_map.mp hw
      subst w
      obtain ⟨v,z,hlen,hrun,hword⟩ := ih r w' hw'
      refine ⟨a :: v,z,by simp [hlen],?_,?_⟩
      · exact ⟨r,he,hrun⟩
      · simp only [hword, List.cons_append]

private theorem terminal_state (q : Nat → Nat) (m : Nat)
    (v : List Nat) (z : State)
    (ha : Admissible (m + 4) q) (hlen : v.length = m)
    (hp : wordPrefix q (m + 4) = 2 :: 17 :: (v ++ suffix z)) :
    z = State.s11 := by
  have h0 : q 0 = 2 := by
    simpa using ZeroGapBWhole.prefix_value q (m + 4) _ hp 0 (by omega)
  have h1 : q 1 = 17 := by
    simpa using ZeroGapBWhole.prefix_value q (m + 4) _ hp 1 (by omega)
  have ha0 : (2 :: 17 :: (v ++ suffix z)).getD (m + 2) 0 =
      (suffix z).getD 0 0 := by
    change (v ++ suffix z).getD m 0 = (suffix z).getD 0 0
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hlen, Nat.sub_self] <;> rfl
  have ha1 : (2 :: 17 :: (v ++ suffix z)).getD (m + 3) 0 =
      (suffix z).getD 1 0 := by
    change (v ++ suffix z).getD (m + 1) 0 = (suffix z).getD 1 0
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hlen]
    rw [show m + 1 - m = 1 by omega] <;> rfl
  have ht0 := (ZeroGapBWhole.prefix_value q (m + 4) _ hp
    (m + 2) (by omega)).trans ha0
  have ht1 := (ZeroGapBWhole.prefix_value q (m + 4) _ hp
    (m + 3) (by omega)).trans ha1
  have hs0 := ha.2.2.2.1 0 (by omega)
  have hs1 := ha.2.2.2.1 1 (by omega)
  rw [h0, show m + 4 - 1 - 0 = m + 3 by omega, ht1] at hs0
  rw [h1, show m + 4 - 1 - 1 = m + 2 by omega, ht0] at hs1
  cases z with
  | s00 =>
      change 2 = 12 at hs0
      omega
  | s01 =>
      change 2 = 12 at hs0
      omega
  | s11 => rfl
  | s10 =>
      change 17 = 7 at hs1
      omega

private theorem middle_value (q : Nat → Nat) (m : Nat) (v : List Nat)
    (hlen : v.length = m)
    (hp : wordPrefix q (m + 4) = 2 :: 17 :: (v ++ [17,2]))
    (i : Nat) (hi : i < m) :
    q (i + 2) = v.getD i 0 := by
  have hv := ZeroGapBWhole.prefix_value q (m + 4) _ hp
    (i + 2) (by omega)
  have he : (2 :: 17 :: (v ++ [17,2])).getD (i + 2) 0 =
      v.getD i 0 := by
    change (v ++ [17,2]).getD i 0 = v.getD i 0
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)] <;> rfl
  exact hv.trans he

/-- A complete admissible second B predecessor must return the existing
nine-run grammar to state11. Its middle is symmetric at the actual centre. -/
theorem full_word_contract (q : Nat → Nat) (m : Nat) (w : List Nat)
    (ha : Admissible (m + 4) q)
    (hw : w ∈ language m State.s11)
    (hp : wordPrefix q (m + 4) = 2 :: 17 :: w) :
    ∃ v : List Nat,
      v.length = m ∧ Run Edge State.s11 v State.s11 ∧
      wordPrefix q (m + 4) = 2 :: 17 :: (v ++ [17,2]) ∧
      ∀ i, i < m → v.getD i 0 = v.getD (m - 1 - i) 0 := by
  obtain ⟨v,z,hlen,hrun,hword⟩ := language_run m State.s11 w hw
  rw [hword] at hp
  have hz := terminal_state q m v z ha hlen hp
  subst z
  change wordPrefix q (m + 4) = 2 :: 17 :: (v ++ [17,2]) at hp
  refine ⟨v,hlen,hrun,hp,?_⟩
  intro i hi
  have hj : m - 1 - i < m := by omega
  have hl := middle_value q m v hlen hp i hi
  have hr := middle_value q m v hlen hp (m - 1 - i) hj
  have hs := ha.2.2.2.1 (i + 2) (by omega)
  rw [hl, show m + 4 - 1 - (i + 2) = (m - 1 - i) + 2 by omega,
    hr] at hs
  exact hs

/-- The full B exception retains a canonical actual196 word at t-2,
the same complete width, zero carry, and a symmetric state11-to-state11
middle run. This does not treat an arbitrary accepted prefix as realizable. -/
theorem actual196_full_second_contract (t m : Nat) (d : Nat → Nat)
    (ht : 1 < t)
    (hcan : Canonical (orbit 196 t) d (m + 4))
    (hp : wordPrefix (columnSum d (m + 4)) (m + 4) = ZeroGapB.target m 11) :
    m % 2 = 0 ∧ ∃ f : Nat → Nat, ∃ v : List Nat,
      Canonical (orbit 196 (t - 2)) f (m + 4) ∧
      DecimalDigits.carry (columnSum f (m + 4)) (m + 4) = 0 ∧
      v.length = m ∧ Run Edge State.s11 v State.s11 ∧
      wordPrefix (columnSum f (m + 4)) (m + 4) =
        2 :: 17 :: (v ++ [17,2]) ∧
      ∀ i, i < m → v.getD i 0 = v.getD (m - 1 - i) 0 := by
  obtain ⟨_,e,f,_,hf,_,hcf,_,hlang,hwidth⟩ :=
    ZeroGapBSecondActual.previous_two_B_prefixes t (m + 4) m 11 d ht hcan
      (Or.inr rfl) (Nat.le_refl _) hp
  have heven : m % 2 = 0 := by
    rcases hwidth with h | h
    · exact h.2
    · omega
  obtain ⟨w,hw,hword⟩ := hlang
  obtain ⟨v,hlen,hrun,hprefix,hsym⟩ :=
    full_word_contract (columnSum f (m + 4)) m w
      (canonical_admissible _ _ _ hf) hw hword
  exact ⟨heven,f,v,hf,hcf,hlen,hrun,hprefix,hsym⟩

#print axioms full_word_contract
#print axioms actual196_full_second_contract

end Direct196Overflow.ZeroGapBFull
