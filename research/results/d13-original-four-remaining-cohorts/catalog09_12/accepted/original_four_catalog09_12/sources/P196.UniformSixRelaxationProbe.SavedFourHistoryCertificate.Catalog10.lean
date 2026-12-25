import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog10
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem row_0640 : CaseCheck (caseOfNat 640) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0641 :
    ¬ SharedPredecessorWindow.Supported 17 12 5 9 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0641 : CaseCheck (caseOfNat 641) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 17 12 5 9 1 0 0 1 1 0
  exact no_case_0641

theorem no_case_0642 :
    ¬ SharedPredecessorWindow.Supported 17 12 5 10 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0642 : CaseCheck (caseOfNat 642) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 17 12 5 10 1 0 0 1 1 0
  exact no_case_0642

theorem no_case_0643 :
    ¬ SharedPredecessorWindow.Supported 17 12 5 11 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0643 : CaseCheck (caseOfNat 643) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 17 12 5 11 1 0 0 1 1 0
  exact no_case_0643

private theorem row_0644 : CaseCheck (caseOfNat 644) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0645 : CaseCheck (caseOfNat 645) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0646 :
    ¬ SharedPredecessorWindow.Supported 17 13 7 12 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0646 : CaseCheck (caseOfNat 646) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 17 13 7 12 1 0 0 1 1 0
  exact no_case_0646

theorem no_case_0647 :
    ¬ SharedPredecessorWindow.Supported 17 13 7 13 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0647 : CaseCheck (caseOfNat 647) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 17 13 7 13 1 0 0 1 1 0
  exact no_case_0647

theorem no_case_0648 :
    ¬ SharedPredecessorWindow.Supported 17 13 7 14 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0648 : CaseCheck (caseOfNat 648) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 17 13 7 14 1 0 0 1 1 0
  exact no_case_0648

private theorem row_0649 : CaseCheck (caseOfNat 649) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0650 : CaseCheck (caseOfNat 650) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0651 : CaseCheck (caseOfNat 651) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0652 : CaseCheck (caseOfNat 652) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0653 : CaseCheck (caseOfNat 653) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0654 : CaseCheck (caseOfNat 654) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0655 : CaseCheck (caseOfNat 655) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0656 : CaseCheck (caseOfNat 656) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0657 : CaseCheck (caseOfNat 657) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0658 : CaseCheck (caseOfNat 658) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0659 : CaseCheck (caseOfNat 659) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0660 : CaseCheck (caseOfNat 660) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0661 : CaseCheck (caseOfNat 661) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0662 : CaseCheck (caseOfNat 662) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0663 : CaseCheck (caseOfNat 663) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0664 : CaseCheck (caseOfNat 664) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0665 : CaseCheck (caseOfNat 665) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0666 : CaseCheck (caseOfNat 666) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0667 : CaseCheck (caseOfNat 667) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0668 : CaseCheck (caseOfNat 668) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0669 : CaseCheck (caseOfNat 669) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0670 : CaseCheck (caseOfNat 670) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0671 : CaseCheck (caseOfNat 671) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0672 : CaseCheck (caseOfNat 672) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0673 : CaseCheck (caseOfNat 673) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0674 :
    ¬ SharedPredecessorWindow.Supported 5 9 0 2 0 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0674 : CaseCheck (caseOfNat 674) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 9 0 2 0 1 1 0 1 0
  exact no_case_0674

theorem no_case_0675 :
    ¬ SharedPredecessorWindow.Supported 5 9 0 7 0 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0675 : CaseCheck (caseOfNat 675) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 9 0 7 0 1 1 0 1 0
  exact no_case_0675

private theorem row_0676 : CaseCheck (caseOfNat 676) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0677 : CaseCheck (caseOfNat 677) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0678 : CaseCheck (caseOfNat 678) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0679 : CaseCheck (caseOfNat 679) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0680 : CaseCheck (caseOfNat 680) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0681 : CaseCheck (caseOfNat 681) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0682 :
    ¬ SharedPredecessorWindow.Supported 5 10 2 6 0 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0682 : CaseCheck (caseOfNat 682) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 10 2 6 0 1 1 0 1 0
  exact no_case_0682

theorem no_case_0683 :
    ¬ SharedPredecessorWindow.Supported 5 10 2 8 0 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0683 : CaseCheck (caseOfNat 683) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 10 2 8 0 1 1 0 1 0
  exact no_case_0683

private theorem row_0684 : CaseCheck (caseOfNat 684) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0685 : CaseCheck (caseOfNat 685) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0686 : CaseCheck (caseOfNat 686) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0687 : CaseCheck (caseOfNat 687) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0688 : CaseCheck (caseOfNat 688) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0689 : CaseCheck (caseOfNat 689) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0690 :
    ¬ SharedPredecessorWindow.Supported 5 11 4 10 0 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0690 : CaseCheck (caseOfNat 690) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 11 4 10 0 1 1 0 1 0
  exact no_case_0690

theorem no_case_0691 :
    ¬ SharedPredecessorWindow.Supported 5 11 4 11 0 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0691 : CaseCheck (caseOfNat 691) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 11 4 11 0 1 1 0 1 0
  exact no_case_0691

theorem no_case_0692 :
    ¬ SharedPredecessorWindow.Supported 5 11 4 12 0 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0692 : CaseCheck (caseOfNat 692) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 11 4 12 0 1 1 0 1 0
  exact no_case_0692

private theorem row_0693 : CaseCheck (caseOfNat 693) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0694 : CaseCheck (caseOfNat 694) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0695 : CaseCheck (caseOfNat 695) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0696 : CaseCheck (caseOfNat 696) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0697 : CaseCheck (caseOfNat 697) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0698 :
    ¬ SharedPredecessorWindow.Supported 5 12 6 14 0 1 1 0 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0698 : CaseCheck (caseOfNat 698) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 5 12 6 14 0 1 1 0 1 0
  exact no_case_0698

private theorem row_0699 : CaseCheck (caseOfNat 699) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0700 : CaseCheck (caseOfNat 700) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0701 : CaseCheck (caseOfNat 701) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0702 : CaseCheck (caseOfNat 702) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0703 : CaseCheck (caseOfNat 703) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem case_block_040 : Block16 CaseCheck 40 :=
  Fin.cases (row_0640) (Fin.cases (row_0641) (Fin.cases (row_0642) (Fin.cases (row_0643) (Fin.cases (row_0644) (Fin.cases (row_0645) (Fin.cases (row_0646) (Fin.cases (row_0647) (Fin.cases (row_0648) (Fin.cases (row_0649) (Fin.cases (row_0650) (Fin.cases (row_0651) (Fin.cases (row_0652) (Fin.cases (row_0653) (Fin.cases (row_0654) (Fin.cases (row_0655) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_041 : Block16 CaseCheck 41 :=
  Fin.cases (row_0656) (Fin.cases (row_0657) (Fin.cases (row_0658) (Fin.cases (row_0659) (Fin.cases (row_0660) (Fin.cases (row_0661) (Fin.cases (row_0662) (Fin.cases (row_0663) (Fin.cases (row_0664) (Fin.cases (row_0665) (Fin.cases (row_0666) (Fin.cases (row_0667) (Fin.cases (row_0668) (Fin.cases (row_0669) (Fin.cases (row_0670) (Fin.cases (row_0671) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_042 : Block16 CaseCheck 42 :=
  Fin.cases (row_0672) (Fin.cases (row_0673) (Fin.cases (row_0674) (Fin.cases (row_0675) (Fin.cases (row_0676) (Fin.cases (row_0677) (Fin.cases (row_0678) (Fin.cases (row_0679) (Fin.cases (row_0680) (Fin.cases (row_0681) (Fin.cases (row_0682) (Fin.cases (row_0683) (Fin.cases (row_0684) (Fin.cases (row_0685) (Fin.cases (row_0686) (Fin.cases (row_0687) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_043 : Block16 CaseCheck 43 :=
  Fin.cases (row_0688) (Fin.cases (row_0689) (Fin.cases (row_0690) (Fin.cases (row_0691) (Fin.cases (row_0692) (Fin.cases (row_0693) (Fin.cases (row_0694) (Fin.cases (row_0695) (Fin.cases (row_0696) (Fin.cases (row_0697) (Fin.cases (row_0698) (Fin.cases (row_0699) (Fin.cases (row_0700) (Fin.cases (row_0701) (Fin.cases (row_0702) (Fin.cases (row_0703) (fun j => Fin.elim0 j))))))))))))))))

theorem seed_block_130 : Block16 SeedDataCheck 130 := by decide

theorem seed_block_131 : Block16 SeedDataCheck 131 := by decide

theorem seed_block_132 : Block16 SeedDataCheck 132 := by decide

theorem seed_block_133 : Block16 SeedDataCheck 133 := by decide

theorem seed_block_134 : Block16 SeedDataCheck 134 := by decide

theorem seed_block_135 : Block16 SeedDataCheck 135 := by decide

theorem seed_block_136 : Block16 SeedDataCheck 136 := by decide

theorem seed_block_137 : Block16 SeedDataCheck 137 := by decide

theorem seed_block_138 : Block16 SeedDataCheck 138 := by decide

theorem seed_block_139 : Block16 SeedDataCheck 139 := by decide

theorem seed_block_140 : Block16 SeedDataCheck 140 := by decide

theorem seed_block_141 : Block16 SeedDataCheck 141 := by decide

theorem seed_block_142 : Block16 SeedDataCheck 142 := by decide

theorem cases_checked : ∀ j : Fin 4, Block16 CaseCheck (40+j.val) :=
  Fin.cases (case_block_040) (Fin.cases (case_block_041) (Fin.cases (case_block_042) (Fin.cases (case_block_043) (fun j => Fin.elim0 j))))

theorem seeds_exact : ∀ j : Fin 13, Block16 SeedDataCheck (130+j.val) :=
  Fin.cases (seed_block_130) (Fin.cases (seed_block_131) (Fin.cases (seed_block_132) (Fin.cases (seed_block_133) (Fin.cases (seed_block_134) (Fin.cases (seed_block_135) (Fin.cases (seed_block_136) (Fin.cases (seed_block_137) (Fin.cases (seed_block_138) (Fin.cases (seed_block_139) (Fin.cases (seed_block_140) (Fin.cases (seed_block_141) (Fin.cases (seed_block_142) (fun j => Fin.elim0 j)))))))))))))

#print axioms cases_checked
#print axioms seeds_exact
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog10
