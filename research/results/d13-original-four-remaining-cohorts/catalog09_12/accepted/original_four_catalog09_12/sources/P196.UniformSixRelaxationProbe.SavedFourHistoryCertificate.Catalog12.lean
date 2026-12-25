import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog12
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem no_case_0768 :
    ¬ SharedPredecessorWindow.Supported 9 2 6 12 1 1 1 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0768 : CaseCheck (caseOfNat 768) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 2 6 12 1 1 1 0 0 0
  exact no_case_0768

theorem no_case_0769 :
    ¬ SharedPredecessorWindow.Supported 9 2 6 14 1 1 1 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0769 : CaseCheck (caseOfNat 769) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 2 6 14 1 1 1 0 0 0
  exact no_case_0769

private theorem row_0770 : CaseCheck (caseOfNat 770) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0771 : CaseCheck (caseOfNat 771) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0772 : CaseCheck (caseOfNat 772) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0773 : CaseCheck (caseOfNat 773) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0774 : CaseCheck (caseOfNat 774) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0775 :
    ¬ SharedPredecessorWindow.Supported 9 5 11 4 1 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0775 : CaseCheck (caseOfNat 775) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 5 11 4 1 0 0 0 0 1
  exact no_case_0775

theorem no_case_0776 :
    ¬ SharedPredecessorWindow.Supported 9 5 11 6 1 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0776 : CaseCheck (caseOfNat 776) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 5 11 6 1 0 0 0 0 1
  exact no_case_0776

theorem no_case_0777 :
    ¬ SharedPredecessorWindow.Supported 9 5 11 8 1 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0777 : CaseCheck (caseOfNat 777) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 5 11 8 1 0 0 0 0 1
  exact no_case_0777

private theorem row_0778 : CaseCheck (caseOfNat 778) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0779 : CaseCheck (caseOfNat 779) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0780 : CaseCheck (caseOfNat 780) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0781 :
    ¬ SharedPredecessorWindow.Supported 9 6 13 9 1 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0781 : CaseCheck (caseOfNat 781) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 6 13 9 1 0 0 0 0 1
  exact no_case_0781

theorem no_case_0782 :
    ¬ SharedPredecessorWindow.Supported 9 6 13 10 1 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0782 : CaseCheck (caseOfNat 782) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 6 13 10 1 0 0 0 0 1
  exact no_case_0782

theorem no_case_0783 :
    ¬ SharedPredecessorWindow.Supported 9 6 13 11 1 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0783 : CaseCheck (caseOfNat 783) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 6 13 11 1 0 0 0 0 1
  exact no_case_0783

theorem no_case_0784 :
    ¬ SharedPredecessorWindow.Supported 9 6 13 12 1 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0784 : CaseCheck (caseOfNat 784) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 6 13 12 1 0 0 0 0 1
  exact no_case_0784

private theorem row_0785 : CaseCheck (caseOfNat 785) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0786 : CaseCheck (caseOfNat 786) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0787 : CaseCheck (caseOfNat 787) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0788 : CaseCheck (caseOfNat 788) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0789 :
    ¬ SharedPredecessorWindow.Supported 9 7 15 12 1 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0789 : CaseCheck (caseOfNat 789) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 7 15 12 1 0 0 0 0 1
  exact no_case_0789

theorem no_case_0790 :
    ¬ SharedPredecessorWindow.Supported 9 7 15 14 1 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0790 : CaseCheck (caseOfNat 790) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 9 7 15 14 1 0 0 0 0 1
  exact no_case_0790

private theorem row_0791 : CaseCheck (caseOfNat 791) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0792 : CaseCheck (caseOfNat 792) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0793 : CaseCheck (caseOfNat 793) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0794 : CaseCheck (caseOfNat 794) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0795 : CaseCheck (caseOfNat 795) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0796 : CaseCheck (caseOfNat 796) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0797 :
    ¬ SharedPredecessorWindow.Supported 10 10 0 1 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0797 : CaseCheck (caseOfNat 797) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 10 10 0 1 1 0 0 1 1 0
  exact no_case_0797

theorem no_case_0798 :
    ¬ SharedPredecessorWindow.Supported 10 10 0 2 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0798 : CaseCheck (caseOfNat 798) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 10 10 0 2 1 0 0 1 1 0
  exact no_case_0798

theorem no_case_0799 :
    ¬ SharedPredecessorWindow.Supported 10 10 0 7 1 0 0 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0799 : CaseCheck (caseOfNat 799) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 10 10 0 7 1 0 0 1 1 0
  exact no_case_0799

theorem no_case_0800 :
    ¬ SharedPredecessorWindow.Supported 10 10 0 1 1 0 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0800 : CaseCheck (caseOfNat 800) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 10 10 0 1 1 0 1 1 1 0
  exact no_case_0800

theorem no_case_0801 :
    ¬ SharedPredecessorWindow.Supported 10 10 0 2 1 0 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0801 : CaseCheck (caseOfNat 801) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 10 10 0 2 1 0 1 1 1 0
  exact no_case_0801

theorem no_case_0802 :
    ¬ SharedPredecessorWindow.Supported 10 10 0 7 1 0 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0802 : CaseCheck (caseOfNat 802) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 10 10 0 7 1 0 1 1 1 0
  exact no_case_0802

private theorem row_0803 : CaseCheck (caseOfNat 803) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0804 : CaseCheck (caseOfNat 804) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0805 : CaseCheck (caseOfNat 805) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0806 : CaseCheck (caseOfNat 806) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0807 : CaseCheck (caseOfNat 807) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0808 : CaseCheck (caseOfNat 808) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0809 : CaseCheck (caseOfNat 809) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0810 :
    ¬ SharedPredecessorWindow.Supported 14 9 0 2 0 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0810 : CaseCheck (caseOfNat 810) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 9 0 2 0 1 1 1 1 0
  exact no_case_0810

theorem no_case_0811 :
    ¬ SharedPredecessorWindow.Supported 14 9 0 7 0 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0811 : CaseCheck (caseOfNat 811) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 9 0 7 0 1 1 1 1 0
  exact no_case_0811

theorem no_case_0812 :
    ¬ SharedPredecessorWindow.Supported 14 10 2 6 0 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0812 : CaseCheck (caseOfNat 812) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 10 2 6 0 1 1 1 1 0
  exact no_case_0812

theorem no_case_0813 :
    ¬ SharedPredecessorWindow.Supported 14 10 2 8 0 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0813 : CaseCheck (caseOfNat 813) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 10 2 8 0 1 1 1 1 0
  exact no_case_0813

private theorem row_0814 : CaseCheck (caseOfNat 814) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0815 : CaseCheck (caseOfNat 815) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0816 : CaseCheck (caseOfNat 816) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0817 : CaseCheck (caseOfNat 817) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0818 : CaseCheck (caseOfNat 818) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0819 :
    ¬ SharedPredecessorWindow.Supported 14 11 4 10 0 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0819 : CaseCheck (caseOfNat 819) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 11 4 10 0 1 1 1 1 0
  exact no_case_0819

theorem no_case_0820 :
    ¬ SharedPredecessorWindow.Supported 14 11 4 11 0 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0820 : CaseCheck (caseOfNat 820) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 11 4 11 0 1 1 1 1 0
  exact no_case_0820

theorem no_case_0821 :
    ¬ SharedPredecessorWindow.Supported 14 11 4 12 0 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0821 : CaseCheck (caseOfNat 821) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 11 4 12 0 1 1 1 1 0
  exact no_case_0821

private theorem row_0822 : CaseCheck (caseOfNat 822) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0823 :
    ¬ SharedPredecessorWindow.Supported 14 12 6 14 0 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0823 : CaseCheck (caseOfNat 823) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 12 6 14 0 1 1 1 1 0
  exact no_case_0823

private theorem row_0824 : CaseCheck (caseOfNat 824) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0825 : CaseCheck (caseOfNat 825) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0826 : CaseCheck (caseOfNat 826) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0827 : CaseCheck (caseOfNat 827) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0828 :
    ¬ SharedPredecessorWindow.Supported 14 9 0 1 1 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0828 : CaseCheck (caseOfNat 828) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 9 0 1 1 1 1 1 1 0
  exact no_case_0828

theorem no_case_0829 :
    ¬ SharedPredecessorWindow.Supported 14 9 0 2 1 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0829 : CaseCheck (caseOfNat 829) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 9 0 2 1 1 1 1 1 0
  exact no_case_0829

theorem no_case_0830 :
    ¬ SharedPredecessorWindow.Supported 14 9 0 7 1 1 1 1 1 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0830 : CaseCheck (caseOfNat 830) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 14 9 0 7 1 1 1 1 1 0
  exact no_case_0830

private theorem row_0831 : CaseCheck (caseOfNat 831) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem case_block_048 : Block16 CaseCheck 48 :=
  Fin.cases (row_0768) (Fin.cases (row_0769) (Fin.cases (row_0770) (Fin.cases (row_0771) (Fin.cases (row_0772) (Fin.cases (row_0773) (Fin.cases (row_0774) (Fin.cases (row_0775) (Fin.cases (row_0776) (Fin.cases (row_0777) (Fin.cases (row_0778) (Fin.cases (row_0779) (Fin.cases (row_0780) (Fin.cases (row_0781) (Fin.cases (row_0782) (Fin.cases (row_0783) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_049 : Block16 CaseCheck 49 :=
  Fin.cases (row_0784) (Fin.cases (row_0785) (Fin.cases (row_0786) (Fin.cases (row_0787) (Fin.cases (row_0788) (Fin.cases (row_0789) (Fin.cases (row_0790) (Fin.cases (row_0791) (Fin.cases (row_0792) (Fin.cases (row_0793) (Fin.cases (row_0794) (Fin.cases (row_0795) (Fin.cases (row_0796) (Fin.cases (row_0797) (Fin.cases (row_0798) (Fin.cases (row_0799) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_050 : Block16 CaseCheck 50 :=
  Fin.cases (row_0800) (Fin.cases (row_0801) (Fin.cases (row_0802) (Fin.cases (row_0803) (Fin.cases (row_0804) (Fin.cases (row_0805) (Fin.cases (row_0806) (Fin.cases (row_0807) (Fin.cases (row_0808) (Fin.cases (row_0809) (Fin.cases (row_0810) (Fin.cases (row_0811) (Fin.cases (row_0812) (Fin.cases (row_0813) (Fin.cases (row_0814) (Fin.cases (row_0815) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_051 : Block16 CaseCheck 51 :=
  Fin.cases (row_0816) (Fin.cases (row_0817) (Fin.cases (row_0818) (Fin.cases (row_0819) (Fin.cases (row_0820) (Fin.cases (row_0821) (Fin.cases (row_0822) (Fin.cases (row_0823) (Fin.cases (row_0824) (Fin.cases (row_0825) (Fin.cases (row_0826) (Fin.cases (row_0827) (Fin.cases (row_0828) (Fin.cases (row_0829) (Fin.cases (row_0830) (Fin.cases (row_0831) (fun j => Fin.elim0 j))))))))))))))))

theorem seed_block_156 : Block16 SeedDataCheck 156 := by decide

theorem seed_block_157 : Block16 SeedDataCheck 157 := by decide

theorem seed_block_158 : Block16 SeedDataCheck 158 := by decide

theorem seed_block_159 : Block16 SeedDataCheck 159 := by decide

theorem seed_block_160 : Block16 SeedDataCheck 160 := by decide

theorem seed_block_161 : Block16 SeedDataCheck 161 := by decide

theorem seed_block_162 : Block16 SeedDataCheck 162 := by decide

theorem seed_block_163 : Block16 SeedDataCheck 163 := by decide

theorem seed_block_164 : Block16 SeedDataCheck 164 := by decide

theorem seed_block_165 : Block16 SeedDataCheck 165 := by decide

theorem seed_block_166 : Block16 SeedDataCheck 166 := by decide

theorem seed_block_167 : Block16 SeedDataCheck 167 := by decide

theorem seed_block_168 : Block16 SeedDataCheck 168 := by decide

theorem cases_checked : ∀ j : Fin 4, Block16 CaseCheck (48+j.val) :=
  Fin.cases (case_block_048) (Fin.cases (case_block_049) (Fin.cases (case_block_050) (Fin.cases (case_block_051) (fun j => Fin.elim0 j))))

theorem seeds_exact : ∀ j : Fin 13, Block16 SeedDataCheck (156+j.val) :=
  Fin.cases (seed_block_156) (Fin.cases (seed_block_157) (Fin.cases (seed_block_158) (Fin.cases (seed_block_159) (Fin.cases (seed_block_160) (Fin.cases (seed_block_161) (Fin.cases (seed_block_162) (Fin.cases (seed_block_163) (Fin.cases (seed_block_164) (Fin.cases (seed_block_165) (Fin.cases (seed_block_166) (Fin.cases (seed_block_167) (Fin.cases (seed_block_168) (fun j => Fin.elim0 j)))))))))))))

#print axioms cases_checked
#print axioms seeds_exact
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog12
