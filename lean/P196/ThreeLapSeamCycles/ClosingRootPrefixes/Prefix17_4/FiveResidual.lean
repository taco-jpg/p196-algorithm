import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix17_4.OddStrict
import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_5_9.Basic

namespace N228ClosingPrefix174
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The odd fourth coefficient5 forces an actual nonempty remaining
middle suffix. Its final boundary supplies one additional output cell. -/
theorem literal_closing_prefix174135_short (Z T : List Nat)
    (hlen : T.length<2)
    (h75 : Accept closingOdd Z ([17,4,13,5]++T)) : False := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17413_cut Z (5::T) h75
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun y hy => bD y (by simp [hy])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=2 := by omega
    have hgE : exitCarry E.reverse 0=1 := by omega
    subst e
    have wE : T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wD.2
    cases E with
    | nil => simp [exitCarry] at hgE
    | cons f F =>
      have hn := congrArg List.length wE
      simp only [aligned_cons,List.length_append,List.length_cons,
        List.length_singleton] at hn
      omega

private theorem residual_actual_odd (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    ∃ Z, Accept closingOdd Z (Q (76*k.val)) := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+227)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hm : s%76=75 := by dsimp [s]; omega
  have hz : (s+1)%228=76*k.val := by dsimp [s]; omega
  have he := hl s hs
  refine ⟨Q s,?_⟩
  simpa only [hm,table75,Nat.mod_eq_of_lt hs,hz] using he

theorem first228_prefix174135_tail_length (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,13,5]++T) : 2≤T.length := by
  obtain ⟨Z,h75⟩ := residual_actual_odd Q h k
  rw [hroot] at h75
  have hnot : ¬ T.length<2 := fun ht => literal_closing_prefix174135_short Z T ht h75
  omega

/-- The already checked opening obstruction removes the exceptional9
branch of the strict closing bound. No forward calculation is repeated. -/
theorem first228_prefix174135_fifth_le_two (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (w : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,13,5,w]++T) : w≤2 := by
  cases T with
  | nil =>
    have hn := first228_prefix174135_tail_length Q h k [w]
      (by simpa using hroot)
    simp at hn
  | cons u U =>
    have hb := first228_prefix17413_odd_strict Q h k 2 w u U
      (by decide) (by decide) (by simpa using hroot)
    rcases hb with hw|hb
    · subst w
      exact (N228RootPrefix1741359.first228_no_prefix1741359 Q h k (u::U)
        hroot).elim
    · omega

theorem first228_prefix174135_residual_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,13,5]++T) :
    ∃ w u U, T=w::u::U ∧ w≤2 := by
  have hn := first228_prefix174135_tail_length Q h k T hroot
  cases T with
  | nil => simp at hn
  | cons w W =>
    cases W with
    | nil => simp at hn
    | cons u U =>
      refine ⟨w,u,U,rfl,?_⟩
      exact first228_prefix174135_fifth_le_two Q h k w (u::U)
        (by simpa using hroot)

#print axioms literal_closing_prefix174135_short
#print axioms first228_prefix174135_tail_length
#print axioms first228_prefix174135_fifth_le_two
#print axioms first228_prefix174135_residual_shape
end N228ClosingPrefix174
