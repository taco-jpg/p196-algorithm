import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth6

/-! Exactly eight previously selected original rank/out fields.
The two Depth5 observations concern rawRank5, not an inferred zero of the
certified production rank. The six positive Depth6 raw ranks are transported
through the original certifiedRank definition. No sourceCheck predicate,
successor census, or unselected rank entry is evaluated by this source.
These statements are source-only until their original native gate succeeds. -/
namespace NeutralNineCap.EightBulkParent450RankDirection

open NeutralNineCap.EightBulkDepthChainProduction
open P196.FiniteRankCertificate P196.CertifiedKeptRank

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000

private theorem selected_data_fields :
    (RankDataRecovered.Depth5.rawRank (⟨3593,by decide⟩ : Fin RankDataRecovered.Depth5.n)=0 ∧
      RankDataRecovered.Depth5.rawOut (⟨3593,by decide⟩ : Fin RankDataRecovered.Depth5.n)=true) ∧
    (RankDataRecovered.Depth5.rawRank (⟨8012,by decide⟩ : Fin RankDataRecovered.Depth5.n)=0 ∧
      RankDataRecovered.Depth5.rawOut (⟨8012,by decide⟩ : Fin RankDataRecovered.Depth5.n)=true) ∧
    (RankDataRecovered.Depth6.rawRank (⟨5526,by decide⟩ : Fin RankDataRecovered.Depth6.n)=425838 ∧
      RankDataRecovered.Depth6.rawOut (⟨5526,by decide⟩ : Fin RankDataRecovered.Depth6.n)=false) ∧
    (RankDataRecovered.Depth6.rawRank (⟨5527,by decide⟩ : Fin RankDataRecovered.Depth6.n)=425839 ∧
      RankDataRecovered.Depth6.rawOut (⟨5527,by decide⟩ : Fin RankDataRecovered.Depth6.n)=false) ∧
    (RankDataRecovered.Depth6.rawRank (⟨5528,by decide⟩ : Fin RankDataRecovered.Depth6.n)=425840 ∧
      RankDataRecovered.Depth6.rawOut (⟨5528,by decide⟩ : Fin RankDataRecovered.Depth6.n)=false) ∧
    (RankDataRecovered.Depth6.rawRank (⟨8550,by decide⟩ : Fin RankDataRecovered.Depth6.n)=558499 ∧
      RankDataRecovered.Depth6.rawOut (⟨8550,by decide⟩ : Fin RankDataRecovered.Depth6.n)=true) ∧
    (RankDataRecovered.Depth6.rawRank (⟨8551,by decide⟩ : Fin RankDataRecovered.Depth6.n)=493212 ∧
      RankDataRecovered.Depth6.rawOut (⟨8551,by decide⟩ : Fin RankDataRecovered.Depth6.n)=true) ∧
    (RankDataRecovered.Depth6.rawRank (⟨8552,by decide⟩ : Fin RankDataRecovered.Depth6.n)=493214 ∧
      RankDataRecovered.Depth6.rawOut (⟨8552,by decide⟩ : Fin RankDataRecovered.Depth6.n)=true) := by
  decide +kernel

/-- Exact original wrappers, universally quantified over the original D2Inverse. -/
theorem selected_original_raw_fields (hI : D2Inverse) :
    (rawRank5 hI (⟨3593,by change 3593<382470; decide⟩ : Fin (domain5 hI).count)=0 ∧
      out5 hI (⟨3593,by change 3593<382470; decide⟩ : Fin (domain5 hI).count)=true) ∧
    (rawRank5 hI (⟨8012,by change 8012<382470; decide⟩ : Fin (domain5 hI).count)=0 ∧
      out5 hI (⟨8012,by change 8012<382470; decide⟩ : Fin (domain5 hI).count)=true) ∧
    (rawRank6 hI (⟨5526,by change 5526<701955; decide⟩ : Fin (domain6 hI).count)=425838 ∧
      out6 hI (⟨5526,by change 5526<701955; decide⟩ : Fin (domain6 hI).count)=false) ∧
    (rawRank6 hI (⟨5527,by change 5527<701955; decide⟩ : Fin (domain6 hI).count)=425839 ∧
      out6 hI (⟨5527,by change 5527<701955; decide⟩ : Fin (domain6 hI).count)=false) ∧
    (rawRank6 hI (⟨5528,by change 5528<701955; decide⟩ : Fin (domain6 hI).count)=425840 ∧
      out6 hI (⟨5528,by change 5528<701955; decide⟩ : Fin (domain6 hI).count)=false) ∧
    (rawRank6 hI (⟨8550,by change 8550<701955; decide⟩ : Fin (domain6 hI).count)=558499 ∧
      out6 hI (⟨8550,by change 8550<701955; decide⟩ : Fin (domain6 hI).count)=true) ∧
    (rawRank6 hI (⟨8551,by change 8551<701955; decide⟩ : Fin (domain6 hI).count)=493212 ∧
      out6 hI (⟨8551,by change 8551<701955; decide⟩ : Fin (domain6 hI).count)=true) ∧
    (rawRank6 hI (⟨8552,by change 8552<701955; decide⟩ : Fin (domain6 hI).count)=493214 ∧
      out6 hI (⟨8552,by change 8552<701955; decide⟩ : Fin (domain6 hI).count)=true) := by
  change (RankDataRecovered.Depth5.rawRank (⟨3593,by decide⟩ : Fin RankDataRecovered.Depth5.n)=0 ∧
      RankDataRecovered.Depth5.rawOut (⟨3593,by decide⟩ : Fin RankDataRecovered.Depth5.n)=true) ∧
    (RankDataRecovered.Depth5.rawRank (⟨8012,by decide⟩ : Fin RankDataRecovered.Depth5.n)=0 ∧
      RankDataRecovered.Depth5.rawOut (⟨8012,by decide⟩ : Fin RankDataRecovered.Depth5.n)=true) ∧
    (RankDataRecovered.Depth6.rawRank (⟨5526,by decide⟩ : Fin RankDataRecovered.Depth6.n)=425838 ∧
      RankDataRecovered.Depth6.rawOut (⟨5526,by decide⟩ : Fin RankDataRecovered.Depth6.n)=false) ∧
    (RankDataRecovered.Depth6.rawRank (⟨5527,by decide⟩ : Fin RankDataRecovered.Depth6.n)=425839 ∧
      RankDataRecovered.Depth6.rawOut (⟨5527,by decide⟩ : Fin RankDataRecovered.Depth6.n)=false) ∧
    (RankDataRecovered.Depth6.rawRank (⟨5528,by decide⟩ : Fin RankDataRecovered.Depth6.n)=425840 ∧
      RankDataRecovered.Depth6.rawOut (⟨5528,by decide⟩ : Fin RankDataRecovered.Depth6.n)=false) ∧
    (RankDataRecovered.Depth6.rawRank (⟨8550,by decide⟩ : Fin RankDataRecovered.Depth6.n)=558499 ∧
      RankDataRecovered.Depth6.rawOut (⟨8550,by decide⟩ : Fin RankDataRecovered.Depth6.n)=true) ∧
    (RankDataRecovered.Depth6.rawRank (⟨8551,by decide⟩ : Fin RankDataRecovered.Depth6.n)=493212 ∧
      RankDataRecovered.Depth6.rawOut (⟨8551,by decide⟩ : Fin RankDataRecovered.Depth6.n)=true) ∧
    (RankDataRecovered.Depth6.rawRank (⟨8552,by decide⟩ : Fin RankDataRecovered.Depth6.n)=493214 ∧
      RankDataRecovered.Depth6.rawOut (⟨8552,by decide⟩ : Fin RankDataRecovered.Depth6.n)=true)
  exact selected_data_fields

private theorem rank6_of_positive_raw (hI : D2Inverse)
    (i : Fin (domain6 hI).count) (n : Nat)
    (hn : 0<n) (hraw : rawRank6 hI i=n) : rank6 hI i=n := by
  have hne : rawRank6 hI i ≠ 0 := by omega
  unfold rank6
  rw [certifiedRank,if_neg hne]
  exact hraw

/-- Positive raw values are unchanged by the SAME original production rank.
No certified-zero claim is inferred for either parent from raw rank zero. -/
theorem selected_original_positive_fields (hI : D2Inverse) :
    (rank6 hI (⟨5526,by change 5526<701955; decide⟩ : Fin (domain6 hI).count)=425838 ∧
      out6 hI (⟨5526,by change 5526<701955; decide⟩ : Fin (domain6 hI).count)=false) ∧
    (rank6 hI (⟨5527,by change 5527<701955; decide⟩ : Fin (domain6 hI).count)=425839 ∧
      out6 hI (⟨5527,by change 5527<701955; decide⟩ : Fin (domain6 hI).count)=false) ∧
    (rank6 hI (⟨5528,by change 5528<701955; decide⟩ : Fin (domain6 hI).count)=425840 ∧
      out6 hI (⟨5528,by change 5528<701955; decide⟩ : Fin (domain6 hI).count)=false) ∧
    (rank6 hI (⟨8550,by change 8550<701955; decide⟩ : Fin (domain6 hI).count)=558499 ∧
      out6 hI (⟨8550,by change 8550<701955; decide⟩ : Fin (domain6 hI).count)=true) ∧
    (rank6 hI (⟨8551,by change 8551<701955; decide⟩ : Fin (domain6 hI).count)=493212 ∧
      out6 hI (⟨8551,by change 8551<701955; decide⟩ : Fin (domain6 hI).count)=true) ∧
    (rank6 hI (⟨8552,by change 8552<701955; decide⟩ : Fin (domain6 hI).count)=493214 ∧
      out6 hI (⟨8552,by change 8552<701955; decide⟩ : Fin (domain6 hI).count)=true) := by
  rcases selected_original_raw_fields hI with
    ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  exact ⟨⟨rank6_of_positive_raw hI (⟨5526,by change 5526<701955; decide⟩ : Fin (domain6 hI).count) 425838 (by decide) h2.1,h2.2⟩,
    ⟨rank6_of_positive_raw hI (⟨5527,by change 5527<701955; decide⟩ : Fin (domain6 hI).count) 425839 (by decide) h3.1,h3.2⟩,
    ⟨rank6_of_positive_raw hI (⟨5528,by change 5528<701955; decide⟩ : Fin (domain6 hI).count) 425840 (by decide) h4.1,h4.2⟩,
    ⟨rank6_of_positive_raw hI (⟨8550,by change 8550<701955; decide⟩ : Fin (domain6 hI).count) 558499 (by decide) h5.1,h5.2⟩,
    ⟨rank6_of_positive_raw hI (⟨8551,by change 8551<701955; decide⟩ : Fin (domain6 hI).count) 493212 (by decide) h6.1,h6.2⟩,
    ⟨rank6_of_positive_raw hI (⟨8552,by change 8552<701955; decide⟩ : Fin (domain6 hI).count) 493214 (by decide) h7.1,h7.2⟩⟩

/-- The original directional predicate imposes neither inequality across a
false-to-true pair. This does not assert that the pair is an actual edge. -/
theorem false_to_true_edgeCheck {n : Nat}
    (rank : Fin n → Nat) (out : Fin n → Bool) (i j : Fin n)
    (hi : out i=false) (hj : out j=true) : edgeCheck rank out i j=true := by
  simp [edgeCheck,hi,hj]

#print axioms selected_original_raw_fields
#print axioms selected_original_positive_fields
#print axioms false_to_true_edgeCheck

end NeutralNineCap.EightBulkParent450RankDirection
