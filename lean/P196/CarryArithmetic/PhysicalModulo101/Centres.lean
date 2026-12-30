import P196.CarryArithmetic.PhysicalModulo101.Junction

/-! Complete residues of every even palindromic center, with no bound
on its width. The signed scalar interval is realized by literal halves. -/

namespace PaperPhysical101

open PaperBulkLinearCharges

def centerFactor (m : Nat) : Int := if m%2=0 then 9 else 11

def centerForm (m : Nat) (v : Moment) : Int := if m%2=0 then v.2-v.1 else v.1+v.2

def centreResidues (m : Nat) : List Int :=
  (scalarResidues m).map (fun z=>(centerFactor m*z)%101)

private theorem interval_sum (a b A B z : Int) (ha : a≤A) (hb : b≤B)
    (hz : a+b≤z ∧ z≤A+B) :
    ∃ e o,(a≤e ∧ e≤A) ∧ (b≤o ∧ o≤B) ∧ e+o=z := by
  by_cases h : z≤a+B
  · exact ⟨a,z-a,⟨Int.le_refl _,ha⟩,⟨by omega,by omega⟩,by omega⟩
  · exact ⟨z-B,B,⟨by omega,by omega⟩,⟨hb,Int.le_refl _⟩,by omega⟩

theorem centerForm_interval (m : Nat) (z : Int) :
    (∃ w,w.length=m ∧ Coefficients w ∧ centerForm m (moment w)=z) ↔
      lower m≤z ∧ z≤lower m+18*(m:Int) := by
  constructor
  · rintro ⟨w,hw,hc,hz⟩
    have hh:=(moment_integer_rectangle m (moment w).1 (moment w).2).mp ⟨w,hw,hc,rfl⟩
    unfold centerForm at hz
    unfold lower at hh ⊢
    split at hz <;> omega
  · intro hz
    by_cases hm : m%2=0
    · obtain ⟨e,o,he,ho,hs⟩:=interval_sum
        (-(lower ((m+1)/2)+18*(((m+1)/2:Nat):Int))) (lower (m/2))
        (-lower ((m+1)/2)) (lower (m/2)+18*((m/2:Nat):Int)) z
        (by omega) (by omega) (by unfold lower at hz ⊢; omega)
      obtain ⟨w,hw,hc,hwv⟩:=(moment_integer_rectangle m (-e) o).mpr
        ⟨⟨by omega,by omega⟩,ho⟩
      refine ⟨w,hw,hc,?_⟩
      simp only [centerForm,hm,if_true,hwv]
      omega
    · obtain ⟨e,o,he,ho,hs⟩:=interval_sum
        (lower ((m+1)/2)) (lower (m/2))
        (lower ((m+1)/2)+18*(((m+1)/2:Nat):Int)) (lower (m/2)+18*((m/2:Nat):Int)) z
        (by omega) (by omega) (by unfold lower at hz ⊢; omega)
      obtain ⟨w,hw,hc,hwv⟩:=(moment_integer_rectangle m e o).mpr ⟨he,ho⟩
      exact ⟨w,hw,hc,by simp only [centerForm,hm,if_false,hwv]; exact hs⟩

theorem centerForm_residues (m : Nat) (z : Int) :
    z∈scalarResidues m ↔
      ∃ w,w.length=m ∧ Coefficients w ∧ centerForm m (moment w)%101=z := by
  constructor
  · intro hz
    obtain ⟨v,hv,hc,hs⟩:=(mem_scalarResidues m z).mp hz
    have hb:=altSum_bounds v hc
    rw [hv] at hb
    obtain ⟨w,hw,hcw,hval⟩:=(centerForm_interval m (altSum v)).mpr hb
    exact ⟨w,hw,hcw,by rw [hval]; exact hs⟩
  · rintro ⟨w,hw,hc,hval⟩
    have hb:=(centerForm_interval m (centerForm m (moment w))).mp ⟨w,hw,hc,rfl⟩
    obtain ⟨v,hv,hcv,hs⟩:=realize_interval m _ hb
    exact (mem_scalarResidues m z).mpr ⟨v,hv,hcv,by rw [hs]; exact hval⟩

theorem folded_centerForm (w : List Nat) :
    Eq101 (value 10 (w++w.reverse)) (centerFactor w.length*centerForm w.length (moment w)) := by
  have h:=folded_even w
  by_cases hm : w.length%2=0 <;> simpa [centerFactor,centerForm,hm] using h

theorem centerFactor_unit (m : Nat) :
    Eq101 ((if m%2=0 then 45 else 46)*centerFactor m) 1 := by
  unfold centerFactor
  split <;> decide

theorem centreResidues_nodup (m : Nat) : (centreResidues m).Nodup := by
  unfold centreResidues
  apply List.pairwise_map.mpr
  apply (scalarResidues_nodup m).imp_of_mem
  intro x y hx hy hne heq
  have hh : Eq101 (centerFactor m*x) (centerFactor m*y) := (cong_iff_emod _ _ _).mpr heq
  have hc:=cancel_unit (centerFactor m) (if m%2=0 then 45 else 46) x y (centerFactor_unit m) hh
  exact hne (hc.eq_of_bounds (scalar_mem_bounds m x hx) (scalar_mem_bounds m y hy))

theorem centreResidues_length (m : Nat) : (centreResidues m).length=min 101 (18*m+1) := by
  rw [centreResidues,List.length_map,scalarResidues_length]

theorem mem_centreResidues (m : Nat) (z : Int) :
    z∈centreResidues m ↔ ∃ w,w.length=m ∧ Coefficients w ∧ value 10 (w++w.reverse)%101=z := by
  constructor
  · intro hz
    obtain ⟨v,hv,hvz⟩:=List.mem_map.mp hz
    obtain ⟨w,hw,hc,hs⟩:=(centerForm_residues m v).mp hv
    have h:=folded_centerForm w
    rw [hw] at h
    have hm:=((cong_mod 101 (centerForm m (moment w))).mul_left (centerFactor m)).symm
    rw [hs] at hm
    exact ⟨w,hw,hc,((cong_iff_emod _ _ _).mp (h.trans hm)).trans hvz⟩
  · rintro ⟨w,hw,hc,hz⟩
    apply List.mem_map.mpr
    refine ⟨centerForm m (moment w)%101,(centerForm_residues m _).mpr ⟨w,hw,hc,rfl⟩,?_⟩
    have h:=folded_centerForm w
    rw [hw] at h
    have hm:=(cong_mod 101 (centerForm m (moment w))).mul_left (centerFactor m)
    exact ((cong_iff_emod _ _ _).mp (hm.trans h.symm)).trans hz

theorem centreResidues_exact (m : Nat) :
    (centreResidues m).Nodup ∧ (centreResidues m).length=min 101 (18*m+1) ∧
    ∀ z,z∈centreResidues m ↔ ∃ w,w.length=m ∧ Coefficients w ∧ value 10 (w++w.reverse)%101=z :=
  ⟨centreResidues_nodup m,centreResidues_length m,mem_centreResidues m⟩

theorem all_centre_residues (m : Nat) (hm : 6≤m) (z : Int) (hz : 0≤z ∧ z<101) :
    ∃ w,w.length=m ∧ Coefficients w ∧ value 10 (w++w.reverse)%101=z := by
  let ai : Int := if m%2=0 then 45 else 46
  let v : Int := (ai*z)%101
  have hv : 0≤v ∧ v<101 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  apply (mem_centreResidues m z).mp
  apply List.mem_map.mpr
  refine ⟨v,(mem_scalarResidues m v).mpr (all_scalar_residues m hm v hv),?_⟩
  have h:=(cong_mod 101 (ai*z)).mul_left (centerFactor m)
  have hu:=(centerFactor_unit m).mul_right z
  have he : centerFactor m*(ai*z)=(ai*centerFactor m)*z := by ac_rfl
  rw [he] at h
  have hh:=h.trans (by simpa only [Int.one_mul] using hu)
  exact ((cong_iff_emod _ _ _).mp hh).trans (Int.emod_eq_of_lt hz.1 hz.2)

theorem even_palindrome_half (C : List Nat) (m : Nat) (hlen : C.length=2*m)
    (hs : C.reverse=C) : C=C.take m++(C.take m).reverse := by
  rw [List.reverse_take,hs,hlen,show 2*m-m=m by omega,List.take_append_drop]

theorem mem_centreResidues_full (m : Nat) (z : Int) :
    z∈centreResidues m ↔ ∃ C,C.length=2*m ∧ Coefficients C ∧ C.reverse=C ∧ value 10 C%101=z := by
  rw [mem_centreResidues]
  constructor
  · rintro ⟨w,hw,hc,hz⟩
    refine ⟨w++w.reverse,by simp only [List.length_append,List.length_reverse,hw]; omega,?_,by simp,hz⟩
    intro a ha
    rcases List.mem_append.mp ha with ha|ha
    · exact hc a ha
    · exact hc a (List.mem_reverse.mp ha)
  · rintro ⟨C,hlen,hc,hs,hz⟩
    refine ⟨C.take m,List.length_take_of_le (by omega),
      (fun a ha=>hc a (List.mem_of_mem_take ha)),?_⟩
    rwa [←even_palindrome_half C m hlen hs]

theorem even_centre_count (c : Nat) (hc : c%2=0) :
    (centreResidues (c/2)).length=min 101 (9*c+1) := by
  rw [centreResidues_length]
  have h : 18*(c/2)+1=9*c+1 := by omega
  rw [h]

theorem all_even_centre_residues (c : Nat) (hc : c%2=0) (hc12 : 12≤c)
    (z : Int) (hz : 0≤z ∧ z<101) :
    ∃ C,C.length=c ∧ Coefficients C ∧ C.reverse=C ∧ value 10 C%101=z := by
  have h:=all_centre_residues (c/2) (by omega) z hz
  have hm:=(mem_centreResidues (c/2) z).mpr h
  have hh:=(mem_centreResidues_full (c/2) z).mp hm
  simpa only [show 2*(c/2)=c by omega] using hh

end PaperPhysical101
