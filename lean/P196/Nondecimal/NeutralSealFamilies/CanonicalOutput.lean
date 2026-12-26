import P196.Nondecimal.NeutralSealFamilies.Insertion
import P196.Nondecimal.PowerOfTwo.NeutralBandCalibration.Template

namespace PaperSealFamilies

open Agent120.Neutral PaperRegularFamily

theorem printed_word (A B C : String) (x y n : Nat) :
    (word (ofMS A x B y C) n).reverse=
      decode A++List.replicate n x++decode B++List.replicate n y++decode C := by
  simp [word,ofMS,band,List.reverse_append,List.append_assoc]

theorem high_last_positive (b : Nat) (s : Phase) (h : Legal b s) :
    ∃ q,0<q ∧ (highCoeff s).getLast?=some q := by
  have hend:=h.2.2.2.2.2.2
  have hl:=h.2.1
  cases hr : s.R.getLast? with
  | none => simp [hr] at hend
  | some a =>
      have ha : a≠0 := by simpa only [hr,Option.getD_some] using hend
      obtain ⟨z,zs,hL⟩ : ∃ z zs,s.L=z::zs := by
        cases he : s.L with
        | nil =>
            have heR : s.R=[] := List.length_eq_zero_iff.mp (by simpa [he] using hl.symm)
            simp [heR] at hr
        | cons z zs => exact ⟨z,zs,rfl⟩
      refine ⟨a+z,by omega,?_⟩
      rw [highCoeff,←List.head?_reverse,List.reverse_zipWith (by simpa using hl.symm),
        List.reverse_reverse,List.head?_zipWith,List.head?_reverse,hr,hL]
      rfl

theorem output_canonical (b : Nat) (s : Phase) (n : Nat) (h : Legal b s) :
    Canonical b (word (outPhase b s) n) := by
  have hb:=h.1
  have hc:=phase_carries b s h
  have hx : (b-1)*(1-alpha b s)<b := by
    rcases (show alpha b s=0 ∨ alpha b s=1 by omega) with he | he <;> simp only [he] <;> omega
  have hy : (b-1)*(1-beta b s)<b := by
    rcases (show beta b s=0 ∨ beta b s=1 by omega) with he | he <;> simp only [he] <;> omega
  constructor
  · apply band_bounded
    · exact norm_digit_lt b (by omega) _ _
    · exact norm_digit_lt b (by omega) _ _
    · intro d hd
      change d∈(norm b (highCoeff s) (beta b s)).1++(if gamma b s=0 then [] else [gamma b s]) at hd
      rcases List.mem_append.mp hd with hd | hd
      · exact norm_digit_lt b (by omega) _ _ d hd
      · split at hd
        · simp at hd
        · simp only [List.mem_singleton] at hd
          subst d
          omega
    · exact hx
    · exact hy
  · rcases (show gamma b s=0 ∨ gamma b s=1 by omega) with hg | hg
    · obtain ⟨q,hq,hl⟩:=high_last_positive b s h
      obtain ⟨d,hd,hqd⟩:=norm_getLast?_ge b (by omega) (highCoeff s) (beta b s) q hl hg
      have hn : d≠0 := by omega
      simpa [word,outPhase,band,hg,hd] using hn
    · simp [word,outPhase,band,hg]

theorem ordinary_neutral_insertion (b : Nat) (s : Phase) (n : Nat) (h : Legal b s) :
    digits b (step b (val b (word s n)))=word (outPhase b s) n := by
  rw [ordinary_step b _ h.1 (word_canonical b s n h),neutral_insertion b s n h]
  exact digits_val b h.1 _ (output_canonical b s n h)

end PaperSealFamilies
