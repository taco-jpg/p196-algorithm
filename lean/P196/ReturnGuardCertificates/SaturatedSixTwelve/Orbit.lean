import P196.ReturnGuardCertificates.SaturatedSixTwelve.Rebound

/-! The represented integer orbit supplies every original indexed column,
width and terminal carry used by the finite carry-strip theorem. -/

namespace PaperSaturated612

open Agent109 Agent109.Cert PaperMultiBand
open DecimalDigits FoldedDecimal OverflowCarryNormalization

theorem norm_terminal (W : Word) (e : Nat) : (norm W e).2=Agent8.terminalCarry W e := by
  induction W generalizing e with
  | nil => rfl
  | cons a W ih => exact ih ((a+e)/10)

theorem norm_column_carry (W : Word) : (norm W 0).2=carry (column W) W.length := by
  rw [norm_terminal,Agent1.RepeatedBlock.terminalCarry_eq_carryIn,
    IncomingCarry.carryIn_zero_eq_carry]
  rfl

theorem represented_clock (cert : Certificate) (hv : Valid cert) (i n : Nat)
    (hi : i<cert.P) (hr : TemplateAt cert i n) :
    carry (column (pairWord n)) (pairWord n).length=gam (cert.st i) := by
  obtain ⟨G,H,hn,hG,hH⟩:=hr
  obtain ⟨hc,hB,hA,hC,_,_,_,_,_,hg,hh,_,_⟩:=hv.2 i hi
  obtain ⟨g,rfl⟩ : ∃ g,G=g+1 := ⟨G-1,by omega⟩
  obtain ⟨h,rfl⟩ : ∃ h,H=h+1 := ⟨H-1,by omega⟩
  rw [←norm_column_carry,hn,norm_template _ _ _ _ g h hc hB hA hC]
  rfl

theorem ordinary_folded (n t : Nat) :
    (iterPairs (column (pairWord n)) (pairWord n).length t).1=(pairWord (orbit n t)).length ∧
      ∀ i,i<(pairWord (orbit n t)).length →
        (iterPairs (column (pairWord n)) (pairWord n).length t).2 i=column (pairWord (orbit n t)) i := by
  induction t with
  | zero => exact ⟨rfl,fun _ _=>rfl⟩
  | succ t ih =>
      have hs : pairWord (orbit n (t+1))=stepWord (pairWord (orbit n t)) := pairWord_step _
      have hw:=word_next_width (pairWord (orbit n t))
      rw [←hs] at hw
      simp only [iterPairs,ih.1]
      refine ⟨(next_width_congr _ _ _ ih.2).trans hw.symm,?_⟩
      intro i hi
      have he:=next_columns_congr _ _ _ ih.2 i (by
        rw [next_width_congr _ _ _ ih.2,←hw]
        exact hi)
      rw [he]
      rw [hs]
      exact (word_next_column _ i (by rwa [←hs])).symm

theorem ordinary_folded_clock (n t : Nat) :
    carry (iterPairs (column (pairWord n)) (pairWord n).length t).2
      (iterPairs (column (pairWord n)) (pairWord n).length t).1=
        carry (column (pairWord (orbit n t))) (pairWord (orbit n t)).length := by
  have hh:=ordinary_folded n t
  rw [hh.1]
  exact carry_congr_upto _ _ _ hh.2 _ (Nat.le_refl _)

theorem orbit_add (n k t : Nat) : orbit (orbit n k) t=orbit n (k+t) := by
  simpa only [Compat.orbit_eq] using (LychrelCertificates.orbit_add n k t).symm

theorem common_fixed_cut_with_clock (cert : Certificate) (hc : check cert=true) :
    ∃ n,∀ t,fixedCut cert<(pairWord (orbit n t)).length ∧
      column (pairWord (orbit n t)) (fixedCut cert-1)=(cert.st (t%cert.P)).c ∧
      column (pairWord (orbit n t)) (fixedCut cert)=(cert.st (t%cert.P)).c ∧
      carry (column (pairWord (orbit n t))) (pairWord (orbit n t)).length=
        gam (cert.st (t%cert.P)) := by
  have hv:=check_sound cert hc
  obtain ⟨n,hn⟩:=common_fixed_cut cert hc
  refine ⟨n,?_⟩
  intro t
  have hh:=hn t
  exact ⟨hh.1,hh.2.1,hh.2.2.1,
    represented_clock (rebound cert) (rebound_valid cert hv) _ _ (Nat.mod_lt _ hv.1) hh.2.2.2⟩

end PaperSaturated612

#print axioms PaperSaturated612.represented_clock
#print axioms PaperSaturated612.ordinary_folded
#print axioms PaperSaturated612.ordinary_folded_clock
#print axioms PaperSaturated612.common_fixed_cut_with_clock
