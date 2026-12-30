import CompactCheck

/-! Half-epoch transfer for the original compact computation.
The input core is arbitrary. Both compatibility flags are retained.
The only closed finite obligation concerns the original donor ports;
its kernel decision is source text and has not been executed here. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem donorPort_half_shift :
    ∀ t : Fin 40,
      donorPort 0 (40+t.val) = donorPort 10 t.val ∧
      donorPort 10 (40+t.val) = donorPort 0 t.val := by
  decide +kernel

private theorem compactStep_shift_forty
    (t : Nat) (p : W20Spatial.Port) (C : List Nat) :
    compactStep (40+t) p C = compactStep t p C := by
  simp only [compactStep,
    show (40+t)%4 = t%4 by omega,
    show (40+t)%2 = t%2 by omega]

private theorem compactOK_shift_forty
    (t : Nat) (p : W20Spatial.Port) (C : List Nat) :
    compactOK (40+t) p C = compactOK t p C := by
  simp only [compactOK, show (40+t)%4 = t%4 by omega]

private theorem compactRun_shift_forty
    (u v : Nat)
    (hp : ∀ t : Fin 40, donorPort u (40+t.val) = donorPort v t.val)
    (C : List Nat) (k : Nat) (hk : k ≤ 40) :
    compactRun u C (40+k) =
      let a := compactRun u C 40
      let b := compactRun v a.1 k
      (b.1, a.2 && b.2) := by
  generalize hstart : compactRun u C 40 = a
  change compactRun u C (40+k) =
    ((compactRun v a.1 k).1, a.2 && (compactRun v a.1 k).2)
  revert hk
  induction k with
  | zero =>
    intro _
    rw [Nat.add_zero, hstart]
    change a = (a.1, a.2 && true)
    apply Prod.ext
    · rfl
    · change a.2 = (a.2 && true)
      cases a.2 <;> rfl
  | succ k ih =>
    intro hk
    have hprior := ih (by omega)
    have hport := hp ⟨k, by omega⟩
    change donorPort u (40+k) = donorPort v k at hport
    let b := compactRun v a.1 k
    change
      (compactStep (40+k) (donorPort u (40+k))
          (compactRun u C (40+k)).1,
        (compactRun u C (40+k)).2 &&
          compactOK (40+k) (donorPort u (40+k))
            (compactRun u C (40+k)).1) =
      (compactStep k (donorPort v k) b.1,
        a.2 && (b.2 && compactOK k (donorPort v k) b.1))
    simp only [hprior]
    change
      (compactStep (40+k) (donorPort u (40+k)) b.1,
        (a.2 && b.2) && compactOK (40+k) (donorPort u (40+k)) b.1) =
      (compactStep k (donorPort v k) b.1,
        a.2 && (b.2 && compactOK k (donorPort v k) b.1))
    simp only [hport, compactStep_shift_forty, compactOK_shift_forty]
    apply Prod.ext
    · rfl
    · change
        ((a.2 && b.2) && compactOK k (donorPort v k) b.1) =
        (a.2 && (b.2 && compactOK k (donorPort v k) b.1))
      cases a.2 <;> cases b.2 <;> rfl

/-- The zero-cut eighty-step computation is its first forty steps
followed by the ten-cut forty-step computation, including both flags. -/
theorem compactRun_zero_eighty_split (C : List Nat) :
    compactRun 0 C 80 =
      let a := compactRun 0 C 40
      let b := compactRun 10 a.1 40
      (b.1, a.2 && b.2) := by
  exact compactRun_shift_forty 0 10
    (fun t => (donorPort_half_shift t).1) C 40 (Nat.le_refl 40)

/-- The ten-cut computation has the same split with the two cuts exchanged.
No fixed-return or compatibility hypothesis is imposed on the input core. -/
theorem compactRun_ten_eighty_split (C : List Nat) :
    compactRun 10 C 80 =
      let a := compactRun 10 C 40
      let b := compactRun 0 a.1 40
      (b.1, a.2 && b.2) := by
  exact compactRun_shift_forty 10 0
    (fun t => (donorPort_half_shift t).2) C 40 (Nat.le_refl 40)

#print axioms compactRun_zero_eighty_split
#print axioms compactRun_ten_eighty_split
end Rec0Rotation
