import P196.Periodic.ReturnConstraints.Saturated612.Clock
import P196.Boundaries.TemporalStrips.WholeWordLift.ActualWordStrip

/-! The accepted certificate itself constructs the exact finite actual
strip of duration 2W. The existing carry-strip bound then contradicts it. -/

namespace PaperSaturated612

open Agent109 Agent109.Cert Agent110.Accounting PaperMultiBand
open DecimalDigits FoldedDecimal OverflowCarryNormalization

def CommonCut (cert : Certificate) (n : Nat) : Prop :=
  ∀ t,fixedCut cert<(pairWord (orbit n t)).length ∧
    column (pairWord (orbit n t)) (fixedCut cert-1)=(cert.st (t%cert.P)).c ∧
    column (pairWord (orbit n t)) (fixedCut cert)=(cert.st (t%cert.P)).c ∧
    carry (column (pairWord (orbit n t))) (pairWord (orbit n t)).length=
      gam (cert.st (t%cert.P))

theorem accepted_common_cut (cert : Certificate) (hc : check cert=true) :
    ∃ n,CommonCut cert n := common_fixed_cut_with_clock cert hc

theorem shifted_folded_cut (cert : Certificate) (n : Nat) (hn : CommonCut cert n) (k t : Nat) :
    let q:=column (pairWord (orbit n k))
    let L:=(pairWord (orbit n k)).length
    (iterPairs q L t).1=(pairWord (orbit n (k+t))).length ∧
      (iterPairs q L t).2 (fixedCut cert-1)=(cert.st ((k+t)%cert.P)).c ∧
      (iterPairs q L t).2 (fixedCut cert)=(cert.st ((k+t)%cert.P)).c ∧
      carry (iterPairs q L t).2 (iterPairs q L t).1=gam (cert.st ((k+t)%cert.P)) := by
  have hf:=ordinary_folded (orbit n k) t
  have hg:=ordinary_folded_clock (orbit n k) t
  rw [orbit_add] at hf hg
  have hh:=hn (k+t)
  exact ⟨hf.1,(hf.2 (fixedCut cert-1) (by omega)).trans hh.2.1,
    (hf.2 (fixedCut cert) hh.1).trans hh.2.2.1,hg.trans hh.2.2.2⟩

theorem saturated_612_impossible (cert : Certificate) (hc : check cert=true)
    (h0 : (cert.st 0).c=6 ∨ (cert.st 0).c=12)
    (hsat : 2*totalGam cert=(cert.P:Int)) : False := by
  have hv:=check_sound cert hc
  obtain ⟨n,hn⟩:=accepted_common_cut cert hc
  obtain ⟨_,k,_,hclock⟩:=saturated_shifted_clock cert hc hsat
  obtain ⟨d,hd,hph⟩:=certificate_phase_pairs cert hv h0 k
  let q:=column (pairWord (orbit n k))
  let L:=(pairWord (orbit n k)).length
  let W:=fixedCut cert
  have hW : 0<W := by dsimp [W,fixedCut]; omega
  have hWL : W<L := (hn k).1
  have ha : Admissible L q:=pairWord_admissible (orbit n k) (by omega)
  have hs:=fun t=>shifted_folded_cut cert n hn k t
  have hAlt : P196.Agent4.TemporalStrip.ActualWord.Alternates q L (2*W) := by
    intro j hj
    have he:=(hs (2*j)).2.2.2
    have ho:=(hs (2*j+1)).2.2.2
    have hce:=hclock (2*j)
    have hco:=hclock (2*j+1)
    change carry (iterPairs q L (2*j)).2 (iterPairs q L (2*j)).1=0 ∧
      carry (iterPairs q L (2*j+1)).2 (iterPairs q L (2*j+1)).1=1
    dsimp only [q,L] at he ho ⊢
    omega
  have hBand : P196.Agent4.TemporalStrip.ActualWord.Band q L W (2*W) 6 12 ∨
      P196.Agent4.TemporalStrip.ActualWord.Band q L W (2*W) 12 6 := by
    rcases hd with rfl|rfl
    · left
      intro j hj
      have he:=hs (2*j)
      have ho:=hs (2*j+1)
      have hp:=hph j
      exact ⟨he.2.1.trans hp.1,he.2.2.1.trans hp.1,
        ho.2.1.trans hp.2,ho.2.2.1.trans hp.2⟩
    · right
      intro j hj
      have he:=hs (2*j)
      have ho:=hs (2*j+1)
      have hp:=hph j
      exact ⟨he.2.1.trans hp.1,he.2.2.1.trans hp.1,
        ho.2.1.trans hp.2,ho.2.2.1.trans hp.2⟩
  have hb:=P196.Agent4.TemporalStrip.ActualWord.actual_band_duration_bound q L W (2*W)
    ha hW hWL hAlt hBand
  omega

end PaperSaturated612

#print axioms PaperSaturated612.accepted_common_cut
#print axioms PaperSaturated612.shifted_folded_cut
#print axioms PaperSaturated612.saturated_612_impossible
