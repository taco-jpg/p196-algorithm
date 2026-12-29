import Safety

/-! The digit computation between two rooted caps. The real carry
entering the high cap is the sole side condition in the step lemma. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump P8ReturnReachability

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def Aligned (t : Fin 8) (Y : List Nat) : Prop :=
  (norm 10 Y (lowCarry t)).2 = highCarry t

def inside (t : Fin 8) (Y : List Nat) : List Nat :=
  pairs ((norm 10 Y (lowCarry t)).1 ++ marker t)

def run (C : List Nat) : Nat → List Nat
  | 0 => frame 1 C
  | i + 1 => inside (phaseIter 0 i) (run C i)

/-- Matching high carry allows all q paired tiles, including the last one,
to remain outside the same computed residual. -/
theorem aligned_step (t : Fin 8) (Y : List Nat) (h : Aligned t Y) (q : Nat) :
    wordStep (template t q Y) = template (nextPhase t) q (inside t Y) := by
  obtain ⟨_,_,hg, hw, _,_,hy,hlast,htail,hm,hA,hU,hB,hW⟩ :=
    finite_phase_identities t
  let L := lowCap t ++ rp (lowTile t) q ++ (norm 10 Y (lowCarry t)).1
  let H := rp (highTile t) q
  have hl : norm 10 (rp (tile t) q) (lowCarry t) =
      (rp (lowTile t) q, lowCarry t) := norm_rp_fix hw q
  have hh : norm 10 (rp (tile t).reverse q) (highCarry t) =
      (rp (highTile t) q, highCarry t) := norm_rp_fix hy q
  have hb : norm 10 (cap t) 0 = (lowCap t,lowCarry t) := rfl
  have hz : norm 10 (cap t).reverse (highCarry t) =
      (highCap t,overflow t) := rfl
  unfold Aligned at h
  have hn : norm 10 (template t q Y) 0 = (L ++ H ++ highCap t,overflow t) := by
    simp only [template,norm_append,hb,hl,h,hh,hz,L,H]
  have he : overflow t = 0 → (L ++ H ++ highCap t).getLast? ≠ some 0 := by
    intro hg0
    cases hc : (highCap t).getLast? with
    | none =>
      have hlc : (highCap t).length = 39 := by
        simp only [highCap,norm_length,List.length_reverse,(phase_bounds t).1]
      rw [List.getLast?_eq_none_iff.mp hc] at hlc
      contradiction
    | some a =>
      simp only [List.getLast?_append,hc,Option.some_or]
      simpa only [hc] using hlast hg0
  have hd := digits_of_norm 10 (by decide) _ _ _ hn hg he
  have hd' : digits 10 (val 10 (template t q Y)) =
      L ++ H ++ (highCap t ++ overflowDigits t) := by
    rw [hd]
    unfold overflowDigits
    split <;> simp only [List.append_nil,List.append_assoc]
  have ht := rp_marker_transport _ _ _ hm q
  have hs : digits 10 (val 10 (template t q Y)) =
      lowCap t ++ rp (lowTile t) q ++ ((norm 10 Y (lowCarry t)).1 ++ marker t) ++
      rp (alignedHighTile t) q ++ alignedHighCap t := by
    rw [hd',htail]
    simp only [L,H,List.append_assoc]
    rw [← List.append_assoc (rp (highTile t) q),ht]
    simp only [List.append_assoc]
  rw [wordStep,hs,pairs_outer_repetitions _ _ _ _ _ q hA hU,hB,hW]
  simp only [template,inside,reverse_rp]

def partialTile (i : Nat) : List Nat :=
  (tile (phaseIter 0 i)).take (20 - 2 * i)

theorem partial_absorbs : ∀ i : Fin 9, ∀ h : Fin 2,
    (norm 10 (partialTile i.val).reverse h.val).2 = highCarry (phaseIter 0 i.val) := by
  decide +kernel

/-- Strip exactly one tile from the accepted two-tile guard. The
remaining prefix still forces the high inlet from either inner bit. -/
theorem partial_guard {C : List Nat} (h : Bounded C) (i : Nat) (hi : i ≤ 8) :
    ∃ Y, Aligned (phaseIter 0 i) Y ∧ Bounded Y ∧
      wordIter i (template 0 2 C) = template (phaseIter 0 i) 1 Y := by
  obtain ⟨E,hE,he⟩ := two_frames h i hi
  let t := phaseIter 0 i
  let p := partialTile i
  let Y := P8SharpShield.frame p E
  have hp : Bounded p := fun x hx => tile_bounded t x (List.mem_of_mem_take hx)
  have hy : Bounded Y := by
    intro x hx
    simp only [Y,P8SharpShield.frame,List.mem_append,List.mem_reverse] at hx
    rcases hx with (hx|hx)|hx
    · exact hp x hx
    · exact hE x hx
    · exact hp x hx
  have hb : Bounded (p ++ E) := by
    intro x hx
    exact hy x (List.mem_append_left _ hx)
  have hc : (norm 10 (p ++ E) (lowCarry t)).2 ≤ 1 :=
    norm_carry_le_one 10 (by decide) _ _ hb (finite_phase_identities t).1
  have hA : Aligned t Y := by
    unfold Aligned Y P8SharpShield.frame
    rw [norm_append]
    exact partial_absorbs ⟨i,by omega⟩ ⟨_,Nat.lt_succ_of_le hc⟩
  refine ⟨Y,hA,hy,he.trans ?_⟩
  simp only [Y,p,partialTile,front,P8SharpShield.frame,template,rp_succ,
    rp_zero,List.append_nil,List.reverse_append,List.append_assoc]

/-- Every residual is determined by a cap-free computation. Its actual
outgoing high carry at each step is a theorem, not a guessed port. -/
theorem run_aligned {C : List Nat} (h : Bounded C) (i : Nat) (hi : i ≤ 8) :
    Aligned (phaseIter 0 i) (run C i) ∧ Bounded (run C i) ∧
    ∀ q, wordIter i (template 0 (q+1) C) = template (phaseIter 0 i) q (run C i) := by
  induction i with
  | zero =>
    have hall : ∀ q, wordIter 0 (template 0 (q+1) C) =
        template (phaseIter 0 0) q (run C 0) :=
      fun q => template_add_core 0 q 1 C
    obtain ⟨Y,hA,hb,he⟩ := partial_guard h 0 (by decide)
    have heq := template_injective_core _ _ (he.symm.trans (hall 1))
    exact ⟨heq ▸ hA,heq ▸ hb,hall⟩
  | succ i ih =>
    obtain ⟨hA,_,hall⟩ := ih (by omega)
    have hall' : ∀ q, wordIter (i+1) (template 0 (q+1) C) =
        template (phaseIter 0 (i+1)) q (run C (i+1)) := by
      intro q
      rw [wordIter,hall q,aligned_step _ _ hA]
      rfl
    obtain ⟨Y,hY,hb,he⟩ := partial_guard h (i+1) hi
    have heq := template_injective_core _ _ (he.symm.trans (hall' 1))
    exact ⟨heq ▸ hY,heq ▸ hb,hall'⟩

end Rec0Rotation
