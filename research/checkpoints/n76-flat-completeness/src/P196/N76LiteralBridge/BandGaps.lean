import P196.N76LiteralBridge.BandLink

/-! Sightings at arbitrary rotations cannot recur densely along a
closed cut satisfying the explicit two-column overlap condition. -/
namespace N76LiteralBridge.FlatComplete
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.IntegerRows N76LiteralBridge.FrozenVector
open N76LiteralBridge.FlatValuation N228Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem rotation_transport (Q : Nat → List Nat) (h : First228 Q)
    (cut : Nat → Nat) (W D : Nat) (hc : Overlap cut W D) (hw : 11*D+23 < 7*W)
    (dense : ∀ t, ∃ d, 0 < d ∧ d ≤ D ∧ Observed Q cut W (t+d))
    (s n k : Nat) (hs : AtCut Q cut W s k) (hz : Observed Q cut W (s+n)) :
    AtCut Q cut W (s+n) k := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    by_cases hn : n ≤ D
    · exact visible_link Q h cut W D hc hw s n k hn hs hz
    obtain ⟨d,hd,hd',step⟩ := dense s
    have hstep := visible_link Q h cut W D hc hw s d k hd' hs step
    have endeq : s+d+(n-d) = s+n := by omega
    have e := ih (n-d) (by omega) (s+d) hstep (by rw [endeq]; exact hz)
    rw [endeq] at e
    exact e

theorem moving_cut_gap (Q : Nat → List Nat) (h : First228 Q)
    (cut : Nat → Nat) (W D : Nat) (hc : Overlap cut W D) (hw : 11*D+23 < 7*W)
    (closed : ∀ t, cut (t+228)=cut t) :
    ∃ t, ∀ d, 0 < d → d ≤ D → ¬ Observed Q cut W (t+d) := by
  apply Classical.byContradiction
  intro hg
  have dense : ∀ t, ∃ d, 0 < d ∧ d ≤ D ∧ Observed Q cut W (t+d) := by
    intro t
    apply Classical.byContradiction
    intro hn
    exact hg ⟨t,fun d hd hd' ho => hn ⟨d,hd,hd',ho⟩⟩
  obtain ⟨u,_,_,hu⟩ := dense 0
  rw [Nat.zero_add] at hu
  obtain ⟨k,hk⟩ := (observed_iff Q cut W u).mp hu
  have he : row Q (u+228) = row Q u := by unfold row; rw [show (u+228)%228=u%228 by omega]
  have hu' : Observed Q cut W (u+228) := by
    obtain ⟨r,len,words⟩ := hu
    unfold Observed
    rw [he,closed u]
    refine ⟨r,len,?_⟩
    intro i hi hi'
    exact (words i hi hi').trans (cell8_congr _ _ _ _ (by omega) rfl)
  have after := rotation_transport Q h cut W D hc hw dense u 228 k hk hu'
  unfold AtCut at after hk
  rw [he,closed u] at after
  have e := after.2 (cut u) (by omega) (by omega)
  rw [hk.2 (cut u) (by omega) (by omega)] at e
  have h30 : cropCount (u+228)=cropCount u+30 := by
    unfold cropCount
    rw [show 10*(u+228)=10*u+76*30 by omega, Nat.add_mul_div_left _ _ (by decide)]
  rw [show cut u+(cropCount (u+228)+k)=cut u+(cropCount u+k)+30 by omega] at e
  exact cell8_no_six u _ e.symm

theorem fixed_cut_gap (Q : Nat → List Nat) (h : First228 Q)
    (B W D : Nat) (hw : 11*D+23 < 7*W) :
    ∃ t, ∀ d, 0 < d → d ≤ D → ¬ Observed Q (fun _ => B) W (t+d) := by
  apply moving_cut_gap Q h _ W D _ hw (fun _ => rfl)
  intro s n hn
  dsimp only [cropCount]
  omega

theorem two_tile_gap (Q : Nat → List Nat) (h : First228 Q) (B : Nat) :
    ∃ t, ∀ d, 0 < d → d ≤ 8 → ¬ Observed Q (fun _ => B) 16 (t+d) := by
  exact fixed_cut_gap Q h B 16 8 (by decide)

theorem eight_tile_gap (Q : Nat → List Nat) (h : First228 Q) (B : Nat) :
    ∃ t, ∀ d, 0 < d → d ≤ 38 → ¬ Observed Q (fun _ => B) 64 (t+d) := by
  exact fixed_cut_gap Q h B 64 38 (by decide)

#print axioms rotation_transport
#print axioms moving_cut_gap
#print axioms fixed_cut_gap
#print axioms two_tile_gap
#print axioms eight_tile_gap
end N76LiteralBridge.FlatComplete
