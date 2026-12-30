import P196.W20ScalarT240.Terminal73ElevenFiveSixth

/-! Outgoing two-column consequence of the remaining sixth10 profile. -/
namespace W20ScalarT240.Terminal73ElevenFiveTenOutgoing
open Terminal73WholeSuffix Terminal73ElevenFiveSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem high_one_small (a h : Nat) (hb : h≤1)
    (ab : a≤9) (eh : 1=(a+h)/10) : a=9 ∧ h=1 := by omega

private theorem ten_selection (a h b v j c w t : Nat)
    (fp : FiveSixthProfile a h b v j c w t) (ten : a=10) :
    h=1 ∧ b=1 ∧ c=3 ∧ t=7+w := by
  unfold FiveSixthProfile at fp
  rcases fp with p9 | p10 <;> omega

theorem run_five_ten_seventh_two
    (base width : Nat) (A B C D : List Nat) (s : Nat → State)
    (hr : Run base width A B C D s) (hw : 8≤width)
    (ten : A.getD 5 0=10)
    (fp : FiveSixthProfile (A.getD 5 0) (s 6).hiA (B.getD 5 0) (s 5).hiB
      (s 6).hiB (C.getD 5 0) (s 6).hiC (D.getD 5 0))
    (upper7 : A.getD 6 0≤9) (upper8 : A.getD 6 0=9 → A.getD 7 0≤9) :
    D.getD 5 0=7 ∧ D.getD 6 0=2 := by
  have selected := ten_selection _ _ _ _ _ _ _ _ fp ten
  have columns := hr.2.2.2.2.2.2.2.2.2.2
  have col5 : Column (s 5) (s 6)
      (A.getD 5 0) (B.getD 5 0) (C.getD 5 0) (D.getD 5 0) :=
    columns 5 (by omega)
  have col6 : Column (s 6) (s 7)
      (A.getD 6 0) (B.getD 6 0) (C.getD 6 0) (D.getD 6 0) :=
    columns 6 (by omega)
  have col7 : Column (s 7) (s 8)
      (A.getD 7 0) (B.getD 7 0) (C.getD 7 0) (D.getD 7 0) :=
    columns 7 (by omega)
  rcases col5 with ⟨bd5,bd6,_a5,_b5,_c5,_d5,
    la5,_ha5,_ab5,lb5,_hb5,_bc5,lc5,_hc5,_cd5,_ld5,_hd5,prev6⟩
  rcases col6 with ⟨_bd6,bd7,_a6,_b6,_c6,_d6,
    la6,ha6,ab6,lb6,hb6,bc6,_lc6,hc6,cd6,_ld6,_hd6,prev7⟩
  rcases col7 with ⟨_bd7,bd8,_a7,_b7,_c7,_d7,
    _la7,ha7,ab7,_lb7,hb7,bc7,_lc7,hc7,_cd7,_ld7,_hd7,_prev8⟩
  have high6eq : 1=(A.getD 6 0+(s 7).hiA)/10 := by
    simpa only [selected.1] using ha6
  have next7 := high_one_small (A.getD 6 0) (s 7).hiA bd7.2.1 upper7 high6eq
  have high7eq : 1=(A.getD 7 0+(s 8).hiA)/10 := by
    simpa only [next7.2] using ha7
  have next8 := high_one_small (A.getD 7 0) (s 8).hiA bd8.2.1 (upper8 next7.1) high7eq
  have lowA6 : (s 6).loA=1 := by
    have bb := bd5.1
    rw [ten] at la5
    omega
  have lowB6 : (s 6).loB=0 := by
    have bb := bd5.2.2.1
    rw [selected.2.1] at lb5
    omega
  have lowC6 : (s 6).loC=0 := by
    have bb := bd5.2.2.2.2.1
    rw [selected.2.2.1] at lc5
    omega
  have b7zero : B.getD 6 0=0 := by
    rw [next7.1,lowA6,next7.2] at ab6
    exact ab6
  have highB6 : (s 6).hiB=0 := by
    have bb := bd7.2.2.2.1
    rw [b7zero] at hb6
    omega
  have prev6one : (s 6).prevB=1 := by
    rw [selected.2.1,highB6] at prev6
    exact prev6
  have c7one : C.getD 6 0=1 := by
    rw [b7zero,lowB6,prev6one] at bc6
    exact bc6
  have highC6 : (s 6).hiC=0 := by
    have bb := bd7.2.2.2.2.2.1
    rw [c7one] at hc6
    omega
  have lowA7 : (s 7).loA=1 := by
    rw [next7.1,lowA6] at la6
    exact la6
  have b8zero : B.getD 7 0=0 := by
    rw [next8.1,lowA7,next8.2] at ab7
    exact ab7
  have highB7 : (s 7).hiB=0 := by
    have bb := bd8.2.2.2.1
    rw [b8zero] at hb7
    omega
  have lowB7 : (s 7).loB=0 := by
    rw [b7zero,lowB6] at lb6
    exact lb6
  have prev7zero : (s 7).prevB=0 := by
    rw [b7zero,highB7] at prev7
    exact prev7
  have c8zero : C.getD 7 0=0 := by
    rw [b8zero,lowB7,prev7zero] at bc7
    exact bc7
  have highC7 : (s 7).hiC=0 := by
    have bb := bd8.2.2.2.2.2.1
    rw [c8zero] at hc7
    omega
  constructor
  · have h := selected.2.2.2
    rw [highC6] at h
    exact h
  · rw [c7one,lowC6,highC7] at cd6
    exact cd6

#print axioms run_five_ten_seventh_two
end W20ScalarT240.Terminal73ElevenFiveTenOutgoing
