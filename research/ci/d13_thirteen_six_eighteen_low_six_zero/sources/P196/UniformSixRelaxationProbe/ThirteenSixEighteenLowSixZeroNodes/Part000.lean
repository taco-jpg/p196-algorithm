import P196.UniformSixRelaxationProbe.ThirteenSixEighteenRules
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part000
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part001
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part002
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part003
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part004
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part005
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part006
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenSupport.Part007
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part000
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part001
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part002
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part003
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part004
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part005
import P196.UniformSixRelaxationProbe.ThirteenSixEighteenLowSixZeroSupport.Part006

namespace UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem node_004 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h455 : A 4 3 ∈ ([2,3,12] : List Nat))
    (h495 : A 4 4 ∈ ([6,7,8,9,16,17,18] : List Nat))
    (h497 : A 5 3 ∈ ([11] : List Nat))
    (h553 : A 4 5 ∈ ([0,1,2,3,7,8,9,10,11,12,13,17,18] : List Nat))
    (h562 : A 5 4 ∈ ([3] : List Nat)) : False := by
  have h563 : A 4 4 ∈ ([9] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_209 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h495 h553 (by simpa only [he] using h562)
    exact hs
  have h564 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_210 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h495 h553 (by simpa only [he] using h562)
    exact hs
  have h573 : L 4 3 ∈ ([1] : List Nat) := by
    have he : L 4 3 = (((A 4 4)+(L 4 4))/10) := r.low 4 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_211 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ h563 h564
    simpa only [he] using hs
  have h574 : False := by
    have he : A 5 3 = (((A 4 3)+(L 4 3))%10+((A 4 4)+(H 4 3))%10) := r.even 4 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_212 ⟨A 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).1)⟩ ⟨L 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.1)⟩ ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨H 4 3,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 3).2.2)⟩ h455 h573 h563 (by simpa only [he] using h497)
    exact hs
  exact h574

theorem node_009 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h543 : A 10 2 ∈ ([2] : List Nat))
    (h544 : H 10 2 ∈ ([0] : List Nat))
    (h546 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h548 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h551 : L 9 2 ∈ ([0] : List Nat))
    (h626 : L 10 2 ∈ ([0] : List Nat))
    (h628 : A 10 3 ∈ ([0,4,5] : List Nat))
    (h630 : A 9 3 ∈ ([1,2,9] : List Nat))
    (h636 : L 11 2 ∈ ([0] : List Nat)) : False := by
  have h638 : A 11 2 ∈ ([2,7] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_140 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h546 h636 h378 (by simpa only [he] using h548)
    exact hs
  have h639 : A 12 2 ∈ ([4,14] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_141 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h546 h636 h378 (by simpa only [he] using h548)
    simpa only [he] using hs
  have h641 : L 12 1 ∈ ([0] : List Nat) := by
    have he : A 13 1 = (((A 12 1)+(L 12 1))%10+((A 12 2)+(H 12 1))%10) := r.even 12 (by decide) (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_142 ⟨A 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).1)⟩ ⟨L 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.1)⟩ ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨H 12 1,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 1).2.2)⟩ h240 h639 h381 (by simpa only [he] using h260)
    exact hs
  have h643 : A 10 3 ∈ ([0,5] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_143 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h543 h626 h628 h544 (by simpa only [he] using h638)
    exact hs
  have h644 : A 12 2 ∈ ([4] : List Nat) := by
    have he : L 12 1 = (((A 12 2)+(L 12 2))/10) := r.low 12 (by decide) 1 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_144 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ h639 (by simpa only [he] using h641)
    exact hs
  have h645 : A 9 3 ∈ ([2,9] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_145 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h630 h436 (by simpa only [he] using h643)
    exact hs
  have h646 : A 11 2 ∈ ([2] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_146 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h638 h636 h378 (by simpa only [he] using h644)
    exact hs
  have h648 : A 10 3 ∈ ([0] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_147 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h543 h626 h643 h544 (by simpa only [he] using h646)
    exact hs
  have h650 : A 9 3 ∈ ([9] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_148 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h645 h436 (by simpa only [he] using h648)
    exact hs
  have h651 : L 9 3 ∈ ([1] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_149 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h645 h436 (by simpa only [he] using h648)
    exact hs
  have h655 : False := by
    have he : L 9 2 = (((A 9 3)+(L 9 3))/10) := r.low 9 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_258 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ h650 h651 (by simpa only [he] using h551)
    exact hs
  exact h655

theorem node_010 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h543 : A 10 2 ∈ ([2] : List Nat))
    (h544 : H 10 2 ∈ ([0] : List Nat))
    (h546 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h547 : A 11 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat))
    (h548 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h555 : A 8 3 ∈ ([1] : List Nat))
    (h561 : H 7 4 ∈ ([1] : List Nat))
    (h579 : A 6 4 ∈ ([17] : List Nat))
    (h580 : H 6 4 ∈ ([1] : List Nat))
    (h626 : L 10 2 ∈ ([0] : List Nat))
    (h628 : A 10 3 ∈ ([0,4,5] : List Nat))
    (h629 : H 10 3 ∈ ([0] : List Nat))
    (h630 : A 9 3 ∈ ([1,2,9] : List Nat))
    (h631 : A 8 4 ∈ ([0,1,7,8,10,11] : List Nat))
    (h632 : A 7 4 ∈ ([9,10,13,14,15] : List Nat))
    (h633 : A 6 5 ∈ ([0,1,2,4,5,6,7,10,11,12,14,15,16,17] : List Nat))
    (h635 : A 7 5 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat))
    (h656 : L 11 2 ∈ ([1] : List Nat)) : False := by
  have h657 : A 11 3 ∈ ([9,10,11,12,14,15] : List Nat) := by
    have he : L 11 2 = (((A 11 3)+(L 11 3))/10) := r.low 11 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_150 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ h547 (by simpa only [he] using h656)
    exact hs
  have h658 : A 11 2 ∈ ([6] : List Nat) := by
    have he : A 12 2 = (((A 11 2)+(L 11 2))%10+((A 11 2)+(H 11 1))%10) := r.odd 11 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_151 ⟨A 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).1)⟩ ⟨L 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.1)⟩ ⟨H 11 1,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 1).2.2)⟩ h546 h656 h378 (by simpa only [he] using h548)
    exact hs
  have h668 : A 10 4 ∈ ([3,4,5,6,7,8,9,13,14,15,16,17,18] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_152 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h628 h629 (by simpa only [he] using h657)
    exact hs
  have h669 : A 10 3 ∈ ([4] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_153 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h543 h626 h628 h544 (by simpa only [he] using h658)
    exact hs
  have h671 : A 9 4 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
    have he : A 10 4 = (((A 9 4)+(L 9 4))%10+((A 9 4)+(H 9 3))%10) := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_154 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ (by simpa only [he] using h668)
    exact hs
  have h674 : A 9 3 ∈ ([1] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_155 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h630 h436 (by simpa only [he] using h669)
    exact hs
  have h675 : L 9 3 ∈ ([1] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_156 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h630 h436 (by simpa only [he] using h669)
    exact hs
  have h677 : A 9 4 ∈ ([9,11,12,13,14,16,17,18] : List Nat) := by
    have he : L 9 3 = (((A 9 4)+(L 9 4))/10) := r.low 9 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_110 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ h671 (by simpa only [he] using h675)
    exact hs
  have h678 : L 8 3 ∈ ([0] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_157 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h555 h631 h461 (by simpa only [he] using h674)
    exact hs
  have h679 : A 8 4 ∈ ([0,10] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_158 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h555 h631 h461 (by simpa only [he] using h674)
    exact hs
  have h681 : A 8 5 ∈ ([7,8,9,17,18] : List Nat) := by
    have he : A 9 4 = (((A 8 4)+(L 8 4))%10+((A 8 5)+(H 8 4))%10) := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_159 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h679 (by simpa only [he] using h677)
    exact hs
  have h682 : A 9 4 ∈ ([9] : List Nat) := by
    have he : A 9 4 = (((A 8 4)+(L 8 4))%10+((A 8 5)+(H 8 4))%10) := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_160 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h679 (by simpa only [he] using h677)
    simpa only [he] using hs
  have h684 : A 8 4 ∈ ([0] : List Nat) := by
    have he : L 8 3 = (((A 8 4)+(L 8 4))/10) := r.low 8 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_034 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ h679 (by simpa only [he] using h678)
    exact hs
  have h685 : A 7 4 ∈ ([9] : List Nat) := by
    have he : A 8 4 = (((A 7 4)+(L 7 4))%10+((A 7 4)+(H 7 3))%10) := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_161 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h632 h511 (by simpa only [he] using h684)
    exact hs
  have h686 : L 7 4 ∈ ([1] : List Nat) := by
    have he : A 8 4 = (((A 7 4)+(L 7 4))%10+((A 7 4)+(H 7 3))%10) := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_162 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h632 h511 (by simpa only [he] using h684)
    exact hs
  have h687 : H 8 4 ∈ ([0] : List Nat) := by
    have he : H 8 4 = (((A 8 4)+(H 8 3))/10) := r.high 8 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_015 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h684 h461
    simpa only [he] using hs
  have h690 : A 7 5 ∈ ([3,4,8,9,13,14] : List Nat) := by
    have he : A 8 5 = (((A 7 5)+(L 7 5))%10+((A 7 5)+(H 7 4))%10) := r.odd 7 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_163 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ ⟨H 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.2)⟩ h635 h561 (by simpa only [he] using h681)
    exact hs
  have h691 : A 8 5 ∈ ([8,9,18] : List Nat) := by
    have he : A 9 4 = (((A 8 4)+(L 8 4))%10+((A 8 5)+(H 8 4))%10) := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_164 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h684 h681 h687 (by simpa only [he] using h682)
    exact hs
  have h693 : A 6 5 ∈ ([0,1,10,11] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_165 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h579 h633 h580 (by simpa only [he] using h685)
    exact hs
  have h694 : A 7 5 ∈ ([9,13,14] : List Nat) := by
    have he : L 7 4 = (((A 7 5)+(L 7 5))/10) := r.low 7 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_166 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ h690 (by simpa only [he] using h686)
    exact hs
  have h699 : A 7 5 ∈ ([9] : List Nat) := by
    have he : A 7 5 = (((A 6 5)+(L 6 5))%10+((A 6 6)+(H 6 5))%10) := r.even 6 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_167 ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨L 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.1)⟩ ⟨A 6 6,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 6).1)⟩ ⟨H 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.2)⟩ h693 (by simpa only [he] using h694)
    simpa only [he] using hs
  have h701 : L 7 5 ∈ ([0] : List Nat) := by
    have he : A 8 5 = (((A 7 5)+(L 7 5))%10+((A 7 5)+(H 7 4))%10) := r.odd 7 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_168 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ ⟨H 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.2)⟩ h699 h561 (by simpa only [he] using h691)
    exact hs
  have h705 : False := by
    have he : L 7 4 = (((A 7 5)+(L 7 5))/10) := r.low 7 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).1)⟩ ⟨L 7 5,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 5).2.1)⟩ h699 h701 (by simpa only [he] using h686)
    exact hs
  exact h705

theorem node_008 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h228 : L 11 2 ∈ ([0,1] : List Nat))
    (h240 : A 12 1 ∈ ([8] : List Nat))
    (h260 : A 13 1 ∈ ([12] : List Nat))
    (h378 : H 11 1 ∈ ([0] : List Nat))
    (h381 : H 12 1 ∈ ([0] : List Nat))
    (h436 : H 9 2 ∈ ([1] : List Nat))
    (h461 : H 8 3 ∈ ([0] : List Nat))
    (h511 : H 7 3 ∈ ([1] : List Nat))
    (h543 : A 10 2 ∈ ([2] : List Nat))
    (h544 : H 10 2 ∈ ([0] : List Nat))
    (h545 : A 10 3 ∈ ([0,3,4,5,10,13,14,15] : List Nat))
    (h546 : A 11 2 ∈ ([2,6,7] : List Nat))
    (h547 : A 11 3 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15] : List Nat))
    (h548 : A 12 2 ∈ ([4,13,14] : List Nat))
    (h551 : L 9 2 ∈ ([0] : List Nat))
    (h555 : A 8 3 ∈ ([1] : List Nat))
    (h556 : A 9 3 ∈ ([1,2,4,6,7,9] : List Nat))
    (h561 : H 7 4 ∈ ([1] : List Nat))
    (h579 : A 6 4 ∈ ([17] : List Nat))
    (h580 : H 6 4 ∈ ([1] : List Nat))
    (h581 : A 6 5 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h582 : A 7 4 ∈ ([9,10,11,12,13,14,15,16,17] : List Nat))
    (h583 : A 8 4 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16] : List Nat))
    (h626 : L 10 2 ∈ ([0] : List Nat)) : False := by
  have h627 : A 10 3 ∈ ([0,3,4,5] : List Nat) := by
    have he : L 10 2 = (((A 10 3)+(L 10 3))/10) := r.low 10 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_132 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ h545 (by simpa only [he] using h626)
    exact hs
  have h628 : A 10 3 ∈ ([0,4,5] : List Nat) := by
    have he : A 11 2 = (((A 10 2)+(L 10 2))%10+((A 10 3)+(H 10 2))%10) := r.even 10 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_133 ⟨A 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).1)⟩ ⟨L 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.1)⟩ ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h543 h626 h627 h544 (by simpa only [he] using h546)
    exact hs
  have h629 : H 10 3 ∈ ([0] : List Nat) := by
    have he : H 10 3 = (((A 10 3)+(H 10 2))/10) := r.high 10 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_134 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨H 10 2,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 2).2.2)⟩ h628 h544
    simpa only [he] using hs
  have h630 : A 9 3 ∈ ([1,2,9] : List Nat) := by
    have he : A 10 3 = (((A 9 3)+(L 9 3))%10+((A 9 3)+(H 9 2))%10) := r.odd 9 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_135 ⟨A 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).1)⟩ ⟨L 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.1)⟩ ⟨H 9 2,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 2).2.2)⟩ h556 h436 (by simpa only [he] using h628)
    exact hs
  have h631 : A 8 4 ∈ ([0,1,7,8,10,11] : List Nat) := by
    have he : A 9 3 = (((A 8 3)+(L 8 3))%10+((A 8 4)+(H 8 3))%10) := r.even 8 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_136 ⟨A 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).1)⟩ ⟨L 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.1)⟩ ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨H 8 3,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 3).2.2)⟩ h555 h583 h461 (by simpa only [he] using h630)
    exact hs
  have h632 : A 7 4 ∈ ([9,10,13,14,15] : List Nat) := by
    have he : A 8 4 = (((A 7 4)+(L 7 4))%10+((A 7 4)+(H 7 3))%10) := r.odd 7 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_137 ⟨A 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).1)⟩ ⟨L 7 4,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 4).2.1)⟩ ⟨H 7 3,Nat.lt_succ_of_le ((r.bounds 7 (by decide) 3).2.2)⟩ h582 h511 (by simpa only [he] using h631)
    exact hs
  have h633 : A 6 5 ∈ ([0,1,2,4,5,6,7,10,11,12,14,15,16,17] : List Nat) := by
    have he : A 7 4 = (((A 6 4)+(L 6 4))%10+((A 6 5)+(H 6 4))%10) := r.even 6 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_138 ⟨A 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).1)⟩ ⟨L 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.1)⟩ ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨H 6 4,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 4).2.2)⟩ h579 h581 h580 (by simpa only [he] using h632)
    exact hs
  have h635 : A 7 5 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 7 5 = (((A 6 5)+(L 6 5))%10+((A 6 6)+(H 6 5))%10) := r.even 6 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_139 ⟨A 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).1)⟩ ⟨L 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.1)⟩ ⟨A 6 6,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 6).1)⟩ ⟨H 6 5,Nat.lt_succ_of_le ((r.bounds 6 (by decide) 5).2.2)⟩ h633
    simpa only [he] using hs
  have cases8 : L 11 2=0 ∨ L 11 2=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h228
  rcases cases8 with hc8_0 | hc8_1
  ·
    have h636 : L 11 2 ∈ ([0] : List Nat) := by simpa using hc8_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_009 A L H r h240 h260 h378 h381 h436 h543 h544 h546 h548 h551 h626 h628 h630 h636
  ·
    have h656 : L 11 2 ∈ ([1] : List Nat) := by simpa using hc8_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_010 A L H r h378 h436 h461 h511 h543 h544 h546 h547 h548 h555 h561 h579 h580 h626 h628 h629 h630 h631 h632 h633 h635 h656

theorem node_014 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h761 : H 10 4 ∈ ([1] : List Nat))
    (h783 : H 11 4 ∈ ([0] : List Nat))
    (h785 : L 11 4 ∈ ([1] : List Nat))
    (h787 : A 12 5 ∈ ([3,4,7,8,13,14,17,18] : List Nat))
    (h793 : A 11 5 ∈ ([9,11,12,13,14,16,17,18] : List Nat))
    (h797 : A 10 5 ∈ ([0] : List Nat)) : False := by
  have h801 : H 10 5 ∈ ([0] : List Nat) := by
    have he : H 10 5 = (((A 10 5)+(H 10 4))/10) := r.high 10 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_158 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h797 h761
    simpa only [he] using hs
  have h803 : A 11 5 ∈ ([9] : List Nat) := by
    have he : A 11 5 = (((A 10 5)+(L 10 5))%10+((A 10 6)+(H 10 5))%10) := r.even 10 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_233 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨L 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.1)⟩ ⟨A 10 6,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 6).1)⟩ ⟨H 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.2)⟩ h797 h801 (by simpa only [he] using h793)
    simpa only [he] using hs
  have h804 : L 11 5 ∈ ([1] : List Nat) := by
    have he : L 11 4 = (((A 11 5)+(L 11 5))/10) := r.low 11 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ h803 (by simpa only [he] using h785)
    exact hs
  have h807 : False := by
    have he : A 12 5 = (((A 11 5)+(L 11 5))%10+((A 11 5)+(H 11 4))%10) := r.odd 11 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_234 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ ⟨H 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.2)⟩ h803 h804 h783 (by simpa only [he] using h787)
    exact hs
  exact h807

theorem node_015 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h761 : H 10 4 ∈ ([1] : List Nat))
    (h775 : A 10 4 ∈ ([15] : List Nat))
    (h783 : H 11 4 ∈ ([0] : List Nat))
    (h784 : A 11 4 ∈ ([6] : List Nat))
    (h785 : L 11 4 ∈ ([1] : List Nat))
    (h787 : A 12 5 ∈ ([3,4,7,8,13,14,17,18] : List Nat))
    (h793 : A 11 5 ∈ ([9,11,12,13,14,16,17,18] : List Nat))
    (h808 : A 10 5 ∈ ([9] : List Nat)) : False := by
  have h811 : L 10 4 ∈ ([1] : List Nat) := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_235 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h775 h808 h761 (by simpa only [he] using h784)
    exact hs
  have h812 : H 10 5 ∈ ([1] : List Nat) := by
    have he : H 10 5 = (((A 10 5)+(H 10 4))/10) := r.high 10 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_025 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h808 h761
    simpa only [he] using hs
  have h813 : A 10 6 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
    have he : A 11 5 = (((A 10 5)+(L 10 5))%10+((A 10 6)+(H 10 5))%10) := r.even 10 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_236 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨L 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.1)⟩ ⟨A 10 6,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 6).1)⟩ ⟨H 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.2)⟩ h808 h812 (by simpa only [he] using h793)
    exact hs
  have h816 : L 10 5 ∈ ([1] : List Nat) := by
    have he : L 10 4 = (((A 10 5)+(L 10 5))/10) := r.low 10 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨L 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.1)⟩ h808 (by simpa only [he] using h811)
    exact hs
  have h817 : A 10 6 ∈ ([9,11,12,13,14,16,17,18] : List Nat) := by
    have he : L 10 5 = (((A 10 6)+(L 10 6))/10) := r.low 10 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_110 ⟨A 10 6,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 6).1)⟩ ⟨L 10 6,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 6).2.1)⟩ h813 (by simpa only [he] using h816)
    exact hs
  have h819 : A 11 5 ∈ ([9] : List Nat) := by
    have he : A 11 5 = (((A 10 5)+(L 10 5))%10+((A 10 6)+(H 10 5))%10) := r.even 10 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_237 ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨L 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.1)⟩ ⟨A 10 6,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 6).1)⟩ ⟨H 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).2.2)⟩ h808 h816 h817 h812 (by simpa only [he] using h793)
    simpa only [he] using hs
  have h824 : L 11 5 ∈ ([1] : List Nat) := by
    have he : L 11 4 = (((A 11 5)+(L 11 5))/10) := r.low 11 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ h819 (by simpa only [he] using h785)
    exact hs
  have h826 : False := by
    have he : A 12 5 = (((A 11 5)+(L 11 5))%10+((A 11 5)+(H 11 4))%10) := r.odd 11 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_234 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ ⟨H 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.2)⟩ h819 h824 h783 (by simpa only [he] using h787)
    exact hs
  exact h826

theorem node_013 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h516 : A 13 3 ∈ ([5] : List Nat))
    (h710 : H 10 3 ∈ ([1] : List Nat))
    (h715 : H 12 2 ∈ ([1] : List Nat))
    (h726 : H 9 3 ∈ ([0] : List Nat))
    (h727 : A 10 3 ∈ ([13] : List Nat))
    (h739 : H 9 4 ∈ ([0] : List Nat))
    (h747 : A 12 4 ∈ ([3,4,5,13,14,15] : List Nat))
    (h751 : A 11 3 ∈ ([9,10] : List Nat))
    (h753 : A 13 4 ∈ ([9,13,14] : List Nat))
    (h756 : A 12 5 ∈ ([2,3,4,5,6,7,8,9,12,13,14,15,16,17,18] : List Nat))
    (h759 : L 10 3 ∈ ([1] : List Nat))
    (h760 : A 10 4 ∈ ([14,15] : List Nat))
    (h761 : H 10 4 ∈ ([1] : List Nat))
    (h762 : A 10 5 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat))
    (h763 : A 11 4 ∈ ([6,7,11,12] : List Nat))
    (h765 : A 9 4 ∈ ([7] : List Nat))
    (h768 : A 9 5 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat))
    (h769 : A 12 3 ∈ ([0] : List Nat)) : False := by
  have h770 : A 11 3 ∈ ([10] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_215 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h751 h438 (by simpa only [he] using h769)
    exact hs
  have h771 : L 11 3 ∈ ([0] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_216 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h751 h438 (by simpa only [he] using h769)
    exact hs
  have h773 : H 12 3 ∈ ([0] : List Nat) := by
    have he : H 12 3 = (((A 12 3)+(H 12 2))/10) := r.high 12 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_158 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h769 h715
    simpa only [he] using hs
  have h774 : A 12 4 ∈ ([4,5,14,15] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_217 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h769 h747 h773 (by simpa only [he] using h516)
    exact hs
  have h775 : A 10 4 ∈ ([15] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_218 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h727 h759 h760 h710 (by simpa only [he] using h770)
    exact hs
  have h776 : H 11 3 ∈ ([1] : List Nat) := by
    have he : H 11 3 = (((A 11 3)+(H 11 2))/10) := r.high 11 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_219 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h770 h438
    simpa only [he] using hs
  have h777 : A 11 4 ∈ ([6,7] : List Nat) := by
    have he : L 11 3 = (((A 11 4)+(L 11 4))/10) := r.low 11 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_220 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ h763 (by simpa only [he] using h771)
    exact hs
  have h778 : A 12 4 ∈ ([14,15] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_221 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h777 h776 (by simpa only [he] using h774)
    simpa only [he] using hs
  have h779 : L 12 3 ∈ ([1] : List Nat) := by
    have he : L 12 3 = (((A 12 4)+(L 12 4))/10) := r.low 12 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_222 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ h778
    simpa only [he] using hs
  have h780 : A 12 4 ∈ ([14] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_223 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h769 h779 h778 h773 (by simpa only [he] using h516)
    exact hs
  have h781 : L 9 4 ∈ ([1] : List Nat) := by
    have he : A 10 4 = (((A 9 4)+(L 9 4))%10+((A 9 4)+(H 9 3))%10) := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_432 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h765 h726 (by simpa only [he] using h775)
    exact hs
  have h782 : A 10 5 ∈ ([0,1,9,10,11] : List Nat) := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_224 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h775 h762 h761 (by simpa only [he] using h777)
    exact hs
  have h783 : H 11 4 ∈ ([0] : List Nat) := by
    have he : H 11 4 = (((A 11 4)+(H 11 3))/10) := r.high 11 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_225 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h777 h776
    simpa only [he] using hs
  have h784 : A 11 4 ∈ ([6] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_226 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h777 h776 (by simpa only [he] using h780)
    exact hs
  have h785 : L 11 4 ∈ ([1] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_227 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h777 h776 (by simpa only [he] using h780)
    exact hs
  have h786 : H 12 4 ∈ ([1] : List Nat) := by
    have he : H 12 4 = (((A 12 4)+(H 12 3))/10) := r.high 12 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_326 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h780 h773
    simpa only [he] using hs
  have h787 : A 12 5 ∈ ([3,4,7,8,13,14,17,18] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_228 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h780 h756 h786 (by simpa only [he] using h753)
    exact hs
  have h788 : A 9 5 ∈ ([9,10,11,12,13] : List Nat) := by
    have he : L 9 4 = (((A 9 5)+(L 9 5))/10) := r.low 9 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_229 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ h768 (by simpa only [he] using h781)
    exact hs
  have h790 : A 10 5 ∈ ([0,1,9] : List Nat) := by
    have he : A 10 5 = (((A 9 5)+(L 9 5))%10+((A 9 5)+(H 9 4))%10) := r.odd 9 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_230 ⟨A 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).1)⟩ ⟨L 9 5,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 5).2.1)⟩ ⟨H 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.2)⟩ h788 h739 (by simpa only [he] using h782)
    simpa only [he] using hs
  have h791 : A 10 5 ∈ ([0,9] : List Nat) := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_231 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h775 h790 h761 (by simpa only [he] using h784)
    exact hs
  have h792 : A 11 5 ∈ ([1,2,3,4,6,7,8,9,11,12,13,14,16,17,18] : List Nat) := by
    have he : A 12 5 = (((A 11 5)+(L 11 5))%10+((A 11 5)+(H 11 4))%10) := r.odd 11 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_232 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ ⟨H 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.2)⟩ h783 (by simpa only [he] using h787)
    exact hs
  have h793 : A 11 5 ∈ ([9,11,12,13,14,16,17,18] : List Nat) := by
    have he : L 11 4 = (((A 11 5)+(L 11 5))/10) := r.low 11 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_110 ⟨A 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).1)⟩ ⟨L 11 5,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 5).2.1)⟩ h792 (by simpa only [he] using h785)
    exact hs
  have cases13 : A 10 5=0 ∨ A 10 5=9 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h791
  rcases cases13 with hc13_0 | hc13_1
  ·
    have h797 : A 10 5 ∈ ([0] : List Nat) := by simpa using hc13_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_014 A L H r h761 h783 h785 h787 h793 h797
  ·
    have h808 : A 10 5 ∈ ([9] : List Nat) := by simpa using hc13_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_015 A L H r h761 h775 h783 h784 h785 h787 h793 h808

theorem node_016 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h516 : A 13 3 ∈ ([5] : List Nat))
    (h715 : H 12 2 ∈ ([1] : List Nat))
    (h747 : A 12 4 ∈ ([3,4,5,13,14,15] : List Nat))
    (h751 : A 11 3 ∈ ([9,10] : List Nat))
    (h763 : A 11 4 ∈ ([6,7,11,12] : List Nat))
    (h827 : A 12 3 ∈ ([9] : List Nat)) : False := by
  have h828 : A 11 3 ∈ ([9] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_238 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h751 h438 (by simpa only [he] using h827)
    exact hs
  have h829 : L 11 3 ∈ ([1] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_239 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h751 h438 (by simpa only [he] using h827)
    exact hs
  have h831 : H 12 3 ∈ ([1] : List Nat) := by
    have he : H 12 3 = (((A 12 3)+(H 12 2))/10) := r.high 12 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_025 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h827 h715
    simpa only [he] using hs
  have h832 : L 12 3 ∈ ([1] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_240 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h827 h747 h831 (by simpa only [he] using h516)
    exact hs
  have h833 : A 12 4 ∈ ([4,14] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_241 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h827 h747 h831 (by simpa only [he] using h516)
    exact hs
  have h836 : H 11 3 ∈ ([0] : List Nat) := by
    have he : H 11 3 = (((A 11 3)+(H 11 2))/10) := r.high 11 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_039 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h828 h438
    simpa only [he] using hs
  have h837 : A 11 4 ∈ ([11,12] : List Nat) := by
    have he : L 11 3 = (((A 11 4)+(L 11 4))/10) := r.low 11 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_242 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ h763 (by simpa only [he] using h829)
    exact hs
  have h838 : A 12 4 ∈ ([14] : List Nat) := by
    have he : L 12 3 = (((A 12 4)+(L 12 4))/10) := r.low 12 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_243 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ h833 (by simpa only [he] using h832)
    exact hs
  have h839 : False := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_244 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h837 h836 (by simpa only [he] using h838)
    exact hs
  exact h839

theorem node_012 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h384 : H 13 1 ∈ ([1] : List Nat))
    (h438 : H 11 2 ∈ ([0] : List Nat))
    (h515 : A 14 3 ∈ ([11] : List Nat))
    (h516 : A 13 3 ∈ ([5] : List Nat))
    (h532 : A 13 4 ∈ ([3,4,8,9,13,14,18] : List Nat))
    (h710 : H 10 3 ∈ ([1] : List Nat))
    (h714 : A 12 2 ∈ ([13] : List Nat))
    (h715 : H 12 2 ∈ ([1] : List Nat))
    (h718 : A 12 4 ∈ ([0,1,3,4,5,9,10,11,13,14,15] : List Nat))
    (h725 : A 8 4 ∈ ([4,5,14,15] : List Nat))
    (h726 : H 9 3 ∈ ([0] : List Nat))
    (h727 : A 10 3 ∈ ([13] : List Nat))
    (h730 : A 11 3 ∈ ([9,10,12] : List Nat))
    (h731 : A 12 3 ∈ ([0,4,5,9] : List Nat))
    (h736 : A 11 4 ∈ ([4,5,6,7,9,10,11,12,14,15,16,17] : List Nat))
    (h738 : A 9 4 ∈ ([4,7,8,9] : List Nat))
    (h739 : H 9 4 ∈ ([0] : List Nat))
    (h740 : A 10 4 ∈ ([8,14,15,16,17,18] : List Nat))
    (h743 : A 8 5 ∈ ([0,1,2,3,4,5,9,10,11,12,13,14,15] : List Nat))
    (h745 : A 13 2 ∈ ([4] : List Nat)) : False := by
  have h746 : A 12 3 ∈ ([0,9] : List Nat) := by
    have he : A 13 2 = (((A 12 2)+(L 12 2))%10+((A 12 3)+(H 12 2))%10) := r.even 12 (by decide) (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_148 ⟨A 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).1)⟩ ⟨L 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.1)⟩ ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨H 12 2,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 2).2.2)⟩ h714 h731 h715 (by simpa only [he] using h745)
    exact hs
  have h747 : A 12 4 ∈ ([3,4,5,13,14,15] : List Nat) := by
    have he : A 13 3 = (((A 12 3)+(L 12 3))%10+((A 12 4)+(H 12 3))%10) := r.even 12 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_197 ⟨A 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).1)⟩ ⟨L 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.1)⟩ ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨H 12 3,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 3).2.2)⟩ h746 h718 (by simpa only [he] using h516)
    exact hs
  have h748 : A 13 4 ∈ ([3,4,8,9,13,14] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_198 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h747 (by simpa only [he] using h532)
    simpa only [he] using hs
  have h749 : H 13 2 ∈ ([0] : List Nat) := by
    have he : H 13 2 = (((A 13 2)+(H 13 1))/10) := r.high 13 (by decide) 2 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_008 ⟨A 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).1)⟩ ⟨H 13 1,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 1).2.2)⟩ h745 h384
    simpa only [he] using hs
  have h750 : L 13 3 ∈ ([1] : List Nat) := by
    have he : A 14 3 = (((A 13 3)+(L 13 3))%10+((A 13 3)+(H 13 2))%10) := r.odd 13 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_199 ⟨A 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).1)⟩ ⟨L 13 3,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 3).2.1)⟩ ⟨H 13 2,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 2).2.2)⟩ h516 h749 (by simpa only [he] using h515)
    exact hs
  have h751 : A 11 3 ∈ ([9,10] : List Nat) := by
    have he : A 12 3 = (((A 11 3)+(L 11 3))%10+((A 11 3)+(H 11 2))%10) := r.odd 11 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_200 ⟨A 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).1)⟩ ⟨L 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.1)⟩ ⟨H 11 2,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 2).2.2)⟩ h730 h438 (by simpa only [he] using h746)
    exact hs
  have h752 : A 11 4 ∈ ([6,7,11,12,16,17] : List Nat) := by
    have he : A 12 4 = (((A 11 4)+(L 11 4))%10+((A 11 4)+(H 11 3))%10) := r.odd 11 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_201 ⟨A 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).1)⟩ ⟨L 11 4,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 4).2.1)⟩ ⟨H 11 3,Nat.lt_succ_of_le ((r.bounds 11 (by decide) 3).2.2)⟩ h736 (by simpa only [he] using h747)
    exact hs
  have h753 : A 13 4 ∈ ([9,13,14] : List Nat) := by
    have he : L 13 3 = (((A 13 4)+(L 13 4))/10) := r.low 13 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_166 ⟨A 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).1)⟩ ⟨L 13 4,Nat.lt_succ_of_le ((r.bounds 13 (by decide) 4).2.1)⟩ h748 (by simpa only [he] using h750)
    exact hs
  have h754 : A 10 4 ∈ ([14,15,16] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_202 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h727 h740 h710 (by simpa only [he] using h751)
    exact hs
  have h755 : A 11 4 ∈ ([6,7,11,12,16] : List Nat) := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_203 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h754 (by simpa only [he] using h752)
    simpa only [he] using hs
  have h756 : A 12 5 ∈ ([2,3,4,5,6,7,8,9,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 13 4 = (((A 12 4)+(L 12 4))%10+((A 12 5)+(H 12 4))%10) := r.even 12 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_204 ⟨A 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).1)⟩ ⟨L 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.1)⟩ ⟨A 12 5,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 5).1)⟩ ⟨H 12 4,Nat.lt_succ_of_le ((r.bounds 12 (by decide) 4).2.2)⟩ h747 (by simpa only [he] using h753)
    exact hs
  have h758 : A 9 4 ∈ ([7,8] : List Nat) := by
    have he : A 10 4 = (((A 9 4)+(L 9 4))%10+((A 9 4)+(H 9 3))%10) := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_205 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h738 h726 (by simpa only [he] using h754)
    exact hs
  have h759 : L 10 3 ∈ ([1] : List Nat) := by
    have he : L 10 3 = (((A 10 4)+(L 10 4))/10) := r.low 10 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_206 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ h754
    simpa only [he] using hs
  have h760 : A 10 4 ∈ ([14,15] : List Nat) := by
    have he : A 11 3 = (((A 10 3)+(L 10 3))%10+((A 10 4)+(H 10 3))%10) := r.even 10 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_207 ⟨A 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).1)⟩ ⟨L 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.1)⟩ ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h727 h759 h754 h710 (by simpa only [he] using h751)
    exact hs
  have h761 : H 10 4 ∈ ([1] : List Nat) := by
    have he : H 10 4 = (((A 10 4)+(H 10 3))/10) := r.high 10 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_208 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨H 10 3,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 3).2.2)⟩ h760 h710
    simpa only [he] using hs
  have h762 : A 10 5 ∈ ([0,1,2,4,5,6,7,9,10,11,12,14,15,16,17] : List Nat) := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_209 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h760 h761 (by simpa only [he] using h755)
    exact hs
  have h763 : A 11 4 ∈ ([6,7,11,12] : List Nat) := by
    have he : A 11 4 = (((A 10 4)+(L 10 4))%10+((A 10 5)+(H 10 4))%10) := r.even 10 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_210 ⟨A 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).1)⟩ ⟨L 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.1)⟩ ⟨A 10 5,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 5).1)⟩ ⟨H 10 4,Nat.lt_succ_of_le ((r.bounds 10 (by decide) 4).2.2)⟩ h760 h761 (by simpa only [he] using h755)
    simpa only [he] using hs
  have h764 : A 8 5 ∈ ([0,1,2,3,4,10,11,12,13,14] : List Nat) := by
    have he : A 9 4 = (((A 8 4)+(L 8 4))%10+((A 8 5)+(H 8 4))%10) := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_211 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h725 h743 (by simpa only [he] using h758)
    exact hs
  have h765 : A 9 4 ∈ ([7] : List Nat) := by
    have he : A 10 4 = (((A 9 4)+(L 9 4))%10+((A 9 4)+(H 9 3))%10) := r.odd 9 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_212 ⟨A 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).1)⟩ ⟨L 9 4,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 4).2.1)⟩ ⟨H 9 3,Nat.lt_succ_of_le ((r.bounds 9 (by decide) 3).2.2)⟩ h758 h726 (by simpa only [he] using h760)
    exact hs
  have h767 : A 8 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he : A 9 4 = (((A 8 4)+(L 8 4))%10+((A 8 5)+(H 8 4))%10) := r.even 8 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_213 ⟨A 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).1)⟩ ⟨L 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.1)⟩ ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨H 8 4,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 4).2.2)⟩ h725 h764 (by simpa only [he] using h765)
    exact hs
  have h768 : A 9 5 ∈ ([0,1,2,3,4,5,6,7,8,9,10,11,12,13] : List Nat) := by
    have he : A 9 5 = (((A 8 5)+(L 8 5))%10+((A 8 6)+(H 8 5))%10) := r.even 8 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroCertificate.step_214 ⟨A 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).1)⟩ ⟨L 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.1)⟩ ⟨A 8 6,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 6).1)⟩ ⟨H 8 5,Nat.lt_succ_of_le ((r.bounds 8 (by decide) 5).2.2)⟩ h767
    simpa only [he] using hs
  have cases12 : A 12 3=0 ∨ A 12 3=9 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h746
  rcases cases12 with hc12_0 | hc12_1
  ·
    have h769 : A 12 3 ∈ ([0] : List Nat) := by simpa using hc12_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_013 A L H r h438 h516 h710 h715 h726 h727 h739 h747 h751 h753 h756 h759 h760 h761 h762 h763 h765 h768 h769
  ·
    have h827 : A 12 3 ∈ ([9] : List Nat) := by simpa using hc12_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_016 A L H r h438 h516 h715 h747 h751 h763 h827

theorem node_020 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h613 : H 3 4 ∈ ([0] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h623 : L 3 4 ∈ ([0] : List Nat))
    (h625 : H 3 5 ∈ ([0] : List Nat))
    (h741 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h881 : A 2 5 ∈ ([1,2,11,12] : List Nat))
    (h882 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat))
    (h883 : A 3 5 ∈ ([4,5,9] : List Nat))
    (h885 : H 4 5 ∈ ([1] : List Nat))
    (h892 : A 4 5 ∈ ([9] : List Nat)) : False := by
  have h893 : A 3 5 ∈ ([4,9] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_267 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h883 h613 (by simpa only [he] using h892)
    exact hs
  have h894 : L 3 5 ∈ ([1] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_268 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h883 h613 (by simpa only [he] using h892)
    exact hs
  have h895 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_269 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h619 h892 h620 (by simpa only [he] using h575)
    exact hs
  have h896 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_270 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h892 h885 (by simpa only [he] using h741)
    exact hs
  have h897 : A 2 6 ∈ ([0,1,2,3,5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_271 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h881 h882 (by simpa only [he] using h893)
    exact hs
  have h898 : A 3 5 ∈ ([4] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_272 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h893 h894 (by simpa only [he] using h623)
    exact hs
  have h899 : A 3 6 ∈ ([9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_026 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ (by simpa only [he] using h894)
    exact hs
  have h900 : L 4 5 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h892 (by simpa only [he] using h895)
    exact hs
  have h901 : A 4 6 ∈ ([9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : L 4 5 = (((A 4 6)+(L 4 6))/10) := r.low 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_273 ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨L 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).2.1)⟩ h896 (by simpa only [he] using h900)
    exact hs
  have h902 : A 4 6 ∈ ([10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_274 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h892 h900 h901 h885 (by simpa only [he] using h741)
    exact hs
  have h903 : A 2 6 ∈ ([0,1,2,3,10,11,12,13] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_275 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h881 h897 (by simpa only [he] using h898)
    exact hs
  have h905 : A 3 6 ∈ ([9,10,11,12,13] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_276 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h903 (by simpa only [he] using h899)
    simpa only [he] using hs
  have h906 : A 3 6 ∈ ([9] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_277 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h905 h625 (by simpa only [he] using h902)
    exact hs
  have h907 : L 3 6 ∈ ([0] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_278 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h905 h625 (by simpa only [he] using h902)
    exact hs
  have h913 : False := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h906 h907 (by simpa only [he] using h894)
    exact hs
  exact h913

theorem node_021 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h914 : A 4 5 ∈ ([10] : List Nat)) : False := by
  have h917 : L 4 4 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_280 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h914
    simpa only [he] using hs
  have h918 : False := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_281 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h619 h917 h914 h620 (by simpa only [he] using h575)
    exact hs
  exact h918

theorem node_019 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h589 : A 2 3 ∈ ([5] : List Nat))
    (h590 : H 2 3 ∈ ([0] : List Nat))
    (h605 : A 3 3 ∈ ([11] : List Nat))
    (h609 : A 2 4 ∈ ([5,6,15,16] : List Nat))
    (h611 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat))
    (h612 : A 3 4 ∈ ([8] : List Nat))
    (h613 : H 3 4 ∈ ([0] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h621 : A 4 5 ∈ ([0,9,10] : List Nat))
    (h623 : L 3 4 ∈ ([0] : List Nat))
    (h624 : A 3 5 ∈ ([0,4,5,9] : List Nat))
    (h625 : H 3 5 ∈ ([0] : List Nat))
    (h741 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h877 : L 2 3 ∈ ([0] : List Nat)) : False := by
  have h878 : A 2 4 ∈ ([5,6] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_259 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h609 (by simpa only [he] using h877)
    exact hs
  have h879 : A 2 4 ∈ ([6] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_260 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h589 h877 h878 h590 (by simpa only [he] using h605)
    exact hs
  have h880 : H 2 4 ∈ ([0] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_261 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h879 h590
    simpa only [he] using hs
  have h881 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_262 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h879 h611 h880 (by simpa only [he] using h612)
    exact hs
  have h882 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_263 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h881 (by simpa only [he] using h624)
    exact hs
  have h883 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_264 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h881 (by simpa only [he] using h624)
    simpa only [he] using hs
  have h884 : A 4 5 ∈ ([9,10] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_265 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h883 h613 (by simpa only [he] using h621)
    simpa only [he] using hs
  have h885 : H 4 5 ∈ ([1] : List Nat) := by
    have he : H 4 5 = (((A 4 5)+(H 4 4))/10) := r.high 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_266 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h884 h620
    simpa only [he] using hs
  have cases19 : A 4 5=9 ∨ A 4 5=10 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h884
  rcases cases19 with hc19_0 | hc19_1
  ·
    have h892 : A 4 5 ∈ ([9] : List Nat) := by simpa using hc19_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_020 A L H r h575 h613 h619 h620 h623 h625 h741 h881 h882 h883 h885 h892
  ·
    have h914 : A 4 5 ∈ ([10] : List Nat) := by simpa using hc19_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_021 A L H r h575 h619 h620 h914

theorem node_023 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h613 : H 3 4 ∈ ([0] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h623 : L 3 4 ∈ ([0] : List Nat))
    (h625 : H 3 5 ∈ ([0] : List Nat))
    (h741 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h925 : A 3 5 ∈ ([4,5,9] : List Nat))
    (h927 : H 4 5 ∈ ([1] : List Nat))
    (h938 : A 2 5 ∈ ([2] : List Nat))
    (h939 : H 2 5 ∈ ([0] : List Nat))
    (h950 : L 2 5 ∈ ([1] : List Nat))
    (h951 : A 2 6 ∈ ([11,12,16] : List Nat))
    (h952 : H 2 6 ∈ ([1] : List Nat))
    (h954 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat))
    (h957 : A 4 5 ∈ ([9] : List Nat)) : False := by
  have h958 : A 3 5 ∈ ([4,9] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_267 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h925 h613 (by simpa only [he] using h957)
    exact hs
  have h959 : L 3 5 ∈ ([1] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_268 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h925 h613 (by simpa only [he] using h957)
    exact hs
  have h960 : L 4 4 ∈ ([1] : List Nat) := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_269 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h619 h957 h620 (by simpa only [he] using h575)
    exact hs
  have h961 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_270 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h957 h927 (by simpa only [he] using h741)
    exact hs
  have h962 : A 2 6 ∈ ([11,16] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_307 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h938 h950 h951 h939 (by simpa only [he] using h958)
    exact hs
  have h963 : A 3 5 ∈ ([4] : List Nat) := by
    have he : L 3 4 = (((A 3 5)+(L 3 5))/10) := r.low 3 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_272 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ h958 h959 (by simpa only [he] using h623)
    exact hs
  have h964 : A 3 6 ∈ ([9,10,11,12,13,14,15,16] : List Nat) := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_308 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h954 (by simpa only [he] using h959)
    exact hs
  have h965 : L 4 5 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_061 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h957 (by simpa only [he] using h960)
    exact hs
  have h966 : A 4 6 ∈ ([0,1,2,3,5,6,7,8,9,10,11,12,13,18] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_309 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h964 h625 (by simpa only [he] using h961)
    simpa only [he] using hs
  have h967 : A 4 6 ∈ ([9,10,11,12,13,18] : List Nat) := by
    have he : L 4 5 = (((A 4 6)+(L 4 6))/10) := r.low 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_310 ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨L 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).2.1)⟩ h966 (by simpa only [he] using h965)
    exact hs
  have h968 : A 4 6 ∈ ([10,11,12,13,18] : List Nat) := by
    have he : A 5 5 = (((A 4 5)+(L 4 5))%10+((A 4 6)+(H 4 5))%10) := r.even 4 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_311 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ ⟨A 4 6,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 6).1)⟩ ⟨H 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.2)⟩ h957 h965 h967 h927 (by simpa only [he] using h741)
    exact hs
  have h970 : A 2 6 ∈ ([11] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_312 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h938 h950 h962 h939 (by simpa only [he] using h963)
    exact hs
  have h972 : A 3 6 ∈ ([9,10,11] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_313 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h970 h952 (by simpa only [he] using h964)
    simpa only [he] using hs
  have h973 : A 3 6 ∈ ([9] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_314 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h972 h625 (by simpa only [he] using h968)
    exact hs
  have h974 : L 3 6 ∈ ([0] : List Nat) := by
    have he : A 4 6 = (((A 3 6)+(L 3 6))%10+((A 3 6)+(H 3 5))%10) := r.odd 3 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_315 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ ⟨H 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.2)⟩ h972 h625 (by simpa only [he] using h968)
    exact hs
  have h984 : False := by
    have he : L 3 5 = (((A 3 6)+(L 3 6))/10) := r.low 3 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_279 ⟨A 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).1)⟩ ⟨L 3 6,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 6).2.1)⟩ h973 h974 (by simpa only [he] using h959)
    exact hs
  exact h984

theorem node_024 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h985 : A 4 5 ∈ ([10] : List Nat)) : False := by
  have h988 : L 4 4 ∈ ([1] : List Nat) := by
    have he : L 4 4 = (((A 4 5)+(L 4 5))/10) := r.low 4 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_280 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨L 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).2.1)⟩ h985
    simpa only [he] using hs
  have h989 : False := by
    have he : A 5 4 = (((A 4 4)+(L 4 4))%10+((A 4 5)+(H 4 4))%10) := r.even 4 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_281 ⟨A 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).1)⟩ ⟨L 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.1)⟩ ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h619 h988 h985 h620 (by simpa only [he] using h575)
    exact hs
  exact h989

theorem node_022 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h589 : A 2 3 ∈ ([5] : List Nat))
    (h590 : H 2 3 ∈ ([0] : List Nat))
    (h595 : A 0 4 ∈ ([12] : List Nat))
    (h598 : H 1 4 ∈ ([0] : List Nat))
    (h605 : A 3 3 ∈ ([11] : List Nat))
    (h609 : A 2 4 ∈ ([5,6,15,16] : List Nat))
    (h611 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat))
    (h612 : A 3 4 ∈ ([8] : List Nat))
    (h613 : H 3 4 ∈ ([0] : List Nat))
    (h616 : A 1 4 ∈ ([2,3,7,8] : List Nat))
    (h617 : A 1 5 ∈ ([0,1,5,6,10,11,15,16] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h621 : A 4 5 ∈ ([0,9,10] : List Nat))
    (h622 : A 0 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat))
    (h623 : L 3 4 ∈ ([0] : List Nat))
    (h624 : A 3 5 ∈ ([0,4,5,9] : List Nat))
    (h625 : H 3 5 ∈ ([0] : List Nat))
    (h741 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat))
    (h919 : L 2 3 ∈ ([1] : List Nat)) : False := by
  have h920 : A 2 4 ∈ ([15,16] : List Nat) := by
    have he : L 2 3 = (((A 2 4)+(L 2 4))/10) := r.low 2 (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_282 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ h609 (by simpa only [he] using h919)
    exact hs
  have h921 : A 2 4 ∈ ([15] : List Nat) := by
    have he : A 3 3 = (((A 2 3)+(L 2 3))%10+((A 2 4)+(H 2 3))%10) := r.even 2 (by decide) (by decide) 3 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_283 ⟨A 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).1)⟩ ⟨L 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.1)⟩ ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h589 h919 h920 h590 (by simpa only [he] using h605)
    exact hs
  have h922 : H 2 4 ∈ ([1] : List Nat) := by
    have he : H 2 4 = (((A 2 4)+(H 2 3))/10) := r.high 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_284 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨H 2 3,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 3).2.2)⟩ h921 h590
    simpa only [he] using hs
  have h923 : A 2 5 ∈ ([1,2,11,12] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_285 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h921 h611 h922 (by simpa only [he] using h612)
    exact hs
  have h924 : A 2 6 ∈ ([0,1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_263 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h923 (by simpa only [he] using h624)
    exact hs
  have h925 : A 3 5 ∈ ([4,5,9] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_264 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h923 (by simpa only [he] using h624)
    simpa only [he] using hs
  have h926 : A 4 5 ∈ ([9,10] : List Nat) := by
    have he : A 4 5 = (((A 3 5)+(L 3 5))%10+((A 3 5)+(H 3 4))%10) := r.odd 3 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_265 ⟨A 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).1)⟩ ⟨L 3 5,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 5).2.1)⟩ ⟨H 3 4,Nat.lt_succ_of_le ((r.bounds 3 (by decide) 4).2.2)⟩ h925 h613 (by simpa only [he] using h621)
    simpa only [he] using hs
  have h927 : H 4 5 ∈ ([1] : List Nat) := by
    have he : H 4 5 = (((A 4 5)+(H 4 4))/10) := r.high 4 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_266 ⟨A 4 5,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 5).1)⟩ ⟨H 4 4,Nat.lt_succ_of_le ((r.bounds 4 (by decide) 4).2.2)⟩ h926 h620
    simpa only [he] using hs
  have h928 : A 1 4 ∈ ([7] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_286 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h616 h480 (by simpa only [he] using h921)
    exact hs
  have h929 : L 1 4 ∈ ([1] : List Nat) := by
    have he : A 2 4 = (((A 1 4)+(L 1 4))%10+((A 1 4)+(H 1 3))%10) := r.odd 1 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_287 ⟨A 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).1)⟩ ⟨L 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.1)⟩ ⟨H 1 3,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 3).2.2)⟩ h616 h480 (by simpa only [he] using h921)
    exact hs
  have h930 : A 0 5 ∈ ([3,4,13,14] : List Nat) := by
    have he : A 1 4 = (((A 0 4)+(L 0 4))%10+((A 0 5)+(H 0 4))%10) := r.even 0 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_288 ⟨A 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).1)⟩ ⟨L 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.1)⟩ ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨H 0 4,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 4).2.2)⟩ h595 h622 h492 (by simpa only [he] using h928)
    exact hs
  have h931 : A 1 5 ∈ ([10,11,15,16] : List Nat) := by
    have he : L 1 4 = (((A 1 5)+(L 1 5))/10) := r.low 1 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_289 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ h617 (by simpa only [he] using h929)
    exact hs
  have h932 : A 0 6 ∈ ([4,5,6,7,8,14,15,16,17,18] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_290 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h930 (by simpa only [he] using h931)
    exact hs
  have h933 : A 1 5 ∈ ([10,11] : List Nat) := by
    have he : A 1 5 = (((A 0 5)+(L 0 5))%10+((A 0 6)+(H 0 5))%10) := r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_291 ⟨A 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).1)⟩ ⟨L 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.1)⟩ ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨H 0 5,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 5).2.2)⟩ h930 (by simpa only [he] using h931)
    simpa only [he] using hs
  have h934 : H 1 5 ∈ ([1] : List Nat) := by
    have he : H 1 5 = (((A 1 5)+(H 1 4))/10) := r.high 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_292 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h933 h598
    simpa only [he] using hs
  have h935 : A 2 5 ∈ ([1,2] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_293 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h933 h598 (by simpa only [he] using h923)
    simpa only [he] using hs
  have h936 : A 1 6 ∈ ([4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] : List Nat) := by
    have he : A 1 6 = (((A 0 6)+(L 0 6))%10+((A 0 7)+(H 0 6))%10) := r.even 0 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_294 ⟨A 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).1)⟩ ⟨L 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.1)⟩ ⟨A 0 7,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 7).1)⟩ ⟨H 0 6,Nat.lt_succ_of_le ((r.bounds 0 (by decide) 6).2.2)⟩ h932
    simpa only [he] using hs
  have h937 : L 2 4 ∈ ([0] : List Nat) := by
    have he : L 2 4 = (((A 2 5)+(L 2 5))/10) := r.low 2 (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_295 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ h935
    simpa only [he] using hs
  have h938 : A 2 5 ∈ ([2] : List Nat) := by
    have he : A 3 4 = (((A 2 4)+(L 2 4))%10+((A 2 5)+(H 2 4))%10) := r.even 2 (by decide) (by decide) 4 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_296 ⟨A 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).1)⟩ ⟨L 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.1)⟩ ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h921 h937 h935 h922 (by simpa only [he] using h612)
    exact hs
  have h939 : H 2 5 ∈ ([0] : List Nat) := by
    have he : H 2 5 = (((A 2 5)+(H 2 4))/10) := r.high 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_002 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨H 2 4,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 4).2.2)⟩ h938 h922
    simpa only [he] using hs
  have h940 : A 2 6 ∈ ([1,2,3,6,7,11,12,13,16,17] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_297 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h938 h924 h939 (by simpa only [he] using h925)
    exact hs
  have h942 : L 1 5 ∈ ([0] : List Nat) := by
    have he : A 2 5 = (((A 1 5)+(L 1 5))%10+((A 1 5)+(H 1 4))%10) := r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_298 ⟨A 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).1)⟩ ⟨L 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.1)⟩ ⟨H 1 4,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 4).2.2)⟩ h933 h598 (by simpa only [he] using h938)
    exact hs
  have h943 : A 1 6 ∈ ([5,6,7,8,10,11,12,13,15,16,17,18] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_299 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h936 h934 (by simpa only [he] using h940)
    exact hs
  have h944 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_300 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h940
    simpa only [he] using hs
  have h946 : A 1 6 ∈ ([5,6,7,8] : List Nat) := by
    have he : L 1 5 = (((A 1 6)+(L 1 6))/10) := r.low 1 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_301 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ h943 (by simpa only [he] using h942)
    exact hs
  have h949 : A 2 6 ∈ ([11,12,13,16,17] : List Nat) := by
    have he : A 2 6 = (((A 1 6)+(L 1 6))%10+((A 1 6)+(H 1 5))%10) := r.odd 1 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_302 ⟨A 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).1)⟩ ⟨L 1 6,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 6).2.1)⟩ ⟨H 1 5,Nat.lt_succ_of_le ((r.bounds 1 (by decide) 5).2.2)⟩ h946 h934 (by simpa only [he] using h940)
    simpa only [he] using hs
  have h950 : L 2 5 ∈ ([1] : List Nat) := by
    have he : L 2 5 = (((A 2 6)+(L 2 6))/10) := r.low 2 (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_303 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ h949
    simpa only [he] using hs
  have h951 : A 2 6 ∈ ([11,12,16] : List Nat) := by
    have he : A 3 5 = (((A 2 5)+(L 2 5))%10+((A 2 6)+(H 2 5))%10) := r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_304 ⟨A 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).1)⟩ ⟨L 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.1)⟩ ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h938 h950 h949 h939 (by simpa only [he] using h925)
    exact hs
  have h952 : H 2 6 ∈ ([1] : List Nat) := by
    have he : H 2 6 = (((A 2 6)+(H 2 5))/10) := r.high 2 (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_305 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨H 2 5,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 5).2.2)⟩ h951 h939
    simpa only [he] using hs
  have h954 : A 3 6 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] : List Nat) := by
    have he : A 3 6 = (((A 2 6)+(L 2 6))%10+((A 2 7)+(H 2 6))%10) := r.even 2 (by decide) (by decide) 6 (by decide) (by decide)
    have hs := UniformSixRelaxationProbe.ThirteenSixEighteenTurn.Certificate.step_306 ⟨A 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).1)⟩ ⟨L 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.1)⟩ ⟨A 2 7,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 7).1)⟩ ⟨H 2 6,Nat.lt_succ_of_le ((r.bounds 2 (by decide) 6).2.2)⟩ h951 h952 (by simpa only [he] using h944)
    simpa only [he] using hs
  have cases22 : A 4 5=9 ∨ A 4 5=10 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h926
  rcases cases22 with hc22_0 | hc22_1
  ·
    have h957 : A 4 5 ∈ ([9] : List Nat) := by simpa using hc22_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_023 A L H r h575 h613 h619 h620 h623 h625 h741 h925 h927 h938 h939 h950 h951 h952 h954 h957
  ·
    have h985 : A 4 5 ∈ ([10] : List Nat) := by simpa using hc22_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_024 A L H r h575 h619 h620 h985

theorem node_018 (A L H : Nat → Nat → Nat)
    (r : Rules A L H)
    (h49 : L 2 3 ∈ ([0,1] : List Nat))
    (h480 : H 1 3 ∈ ([0] : List Nat))
    (h492 : H 0 4 ∈ ([1] : List Nat))
    (h575 : A 5 4 ∈ ([8] : List Nat))
    (h589 : A 2 3 ∈ ([5] : List Nat))
    (h590 : H 2 3 ∈ ([0] : List Nat))
    (h595 : A 0 4 ∈ ([12] : List Nat))
    (h598 : H 1 4 ∈ ([0] : List Nat))
    (h605 : A 3 3 ∈ ([11] : List Nat))
    (h609 : A 2 4 ∈ ([5,6,15,16] : List Nat))
    (h611 : A 2 5 ∈ ([0,1,2,3,10,11,12,13] : List Nat))
    (h612 : A 3 4 ∈ ([8] : List Nat))
    (h613 : H 3 4 ∈ ([0] : List Nat))
    (h616 : A 1 4 ∈ ([2,3,7,8] : List Nat))
    (h617 : A 1 5 ∈ ([0,1,5,6,10,11,15,16] : List Nat))
    (h619 : A 4 4 ∈ ([17] : List Nat))
    (h620 : H 4 4 ∈ ([1] : List Nat))
    (h621 : A 4 5 ∈ ([0,9,10] : List Nat))
    (h622 : A 0 5 ∈ ([0,3,4,5,9,10,13,14,15] : List Nat))
    (h623 : L 3 4 ∈ ([0] : List Nat))
    (h624 : A 3 5 ∈ ([0,4,5,9] : List Nat))
    (h625 : H 3 5 ∈ ([0] : List Nat))
    (h741 : A 5 5 ∈ ([1,2,3,4,6,7,8,9] : List Nat)) : False := by
  have cases18 : L 2 3=0 ∨ L 2 3=1 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using h49
  rcases cases18 with hc18_0 | hc18_1
  ·
    have h877 : L 2 3 ∈ ([0] : List Nat) := by simpa using hc18_0
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_019 A L H r h575 h589 h590 h605 h609 h611 h612 h613 h619 h620 h621 h623 h624 h625 h741 h877
  ·
    have h919 : L 2 3 ∈ ([1] : List Nat) := by simpa using hc18_1
    exact UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes.node_022 A L H r h480 h492 h575 h589 h590 h595 h598 h605 h609 h611 h612 h613 h616 h617 h619 h620 h621 h622 h623 h624 h625 h741 h919

#print axioms node_004
#print axioms node_009
#print axioms node_010
#print axioms node_008
#print axioms node_014
#print axioms node_015
#print axioms node_013
#print axioms node_016
#print axioms node_012
#print axioms node_020
#print axioms node_021
#print axioms node_019
#print axioms node_023
#print axioms node_024
#print axioms node_022
#print axioms node_018
end UniformSixRelaxationProbe.ThirteenSixEighteenTurn.LowSixZeroNodes
