import P196.UniformCapPrefixGraph.ExistingRankCertificateKinds
import P196.UniformCapPrefixGraph.Orbit
import P196.UniformCapGluing.RightPeriodSplit

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
Discharge the existing RankChecked premise using the full175-kind certificate.
The original prefix graph remains a relaxation. Rank zero supplies necessary
conditions only: no cap existence, actual196 entry, or P196 resolution.
-/
namespace N76UniformCapPrefixGraph
namespace ExistingRankCertificate
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

theorem rank_checked (r : Fin 2) :
    RankChecked 228 (by decide) Six.high Six.moving (Six.value r)
      (Six.rank r) (Six.incoming r) :=
  rank_checked_of_kind_checks all_kind_checked r

theorem prefix_orbit_rank_zero_verified
    (r : Fin 2) (A B : Fin 228 → Fin 19)
    (h : PrefixOrbit 228 (by decide) Six.high Six.moving (Six.value r) A B) :
    ∀ t, Six.rank r t (A t) (B t)=0 :=
  prefix_orbit_rank_zero 228 (by decide) Six.high Six.moving (Six.value r)
    (Six.rank r) (Six.incoming r) (rank_checked r) A B h

theorem right228_rank_zero
    (r : Fin 2) (R : Nat → List Nat) (h : Right228 R r.val)
    (hw : ∀ t : Fin 228,3≤(R t).length) :
    ∀ t : Fin 228, Six.rank r t ((R t).headD 0) ((R t).tail.headD 0)=0 := by
  have ret : ReturningRightCap r R := by
    intro t ht
    simpa only [rightCapStep,value_eq,carry_eq,digit_eq,
      Nat.mod_eq_of_lt ht,sixValue_mod228] using h t ht
  have ho := returning_right_prefix_orbit r R ret hw
  have zero := prefix_orbit_rank_zero_verified r (capA r R ret) (capB r R ret) ho
  intro t
  exact zero t

end ExistingRankCertificate
end N76UniformCapPrefixGraph
#print axioms N76UniformCapPrefixGraph.ExistingRankCertificate.rank_checked
#print axioms N76UniformCapPrefixGraph.ExistingRankCertificate.prefix_orbit_rank_zero_verified
#print axioms N76UniformCapPrefixGraph.ExistingRankCertificate.right228_rank_zero
