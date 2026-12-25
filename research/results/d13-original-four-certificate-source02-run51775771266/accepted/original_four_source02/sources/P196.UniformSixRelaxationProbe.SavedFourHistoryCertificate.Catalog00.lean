import P196.UniformSixRelaxationProbe.SavedFourHistoryCertificateChecks

namespace UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog00
open SavedFiveHistorySeedCoverage SavedFourHistoryTables SavedFourHistoryIndexedChecks
open SavedFourHistoryCertificateChecks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem row_0000 : CaseCheck (caseOfNat 0) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0001 : CaseCheck (caseOfNat 1) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0002 : CaseCheck (caseOfNat 2) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0003 : CaseCheck (caseOfNat 3) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0004 : CaseCheck (caseOfNat 4) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0005 : CaseCheck (caseOfNat 5) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0006 : CaseCheck (caseOfNat 6) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0007 : CaseCheck (caseOfNat 7) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0008 : CaseCheck (caseOfNat 8) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0009 : CaseCheck (caseOfNat 9) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0010 : CaseCheck (caseOfNat 10) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0011 : CaseCheck (caseOfNat 11) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0012 : CaseCheck (caseOfNat 12) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0013 : CaseCheck (caseOfNat 13) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0014 : CaseCheck (caseOfNat 14) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0015 : CaseCheck (caseOfNat 15) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0016 :
    ¬ SharedPredecessorWindow.Supported 0 2 5 7 0 1 1 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0016 : CaseCheck (caseOfNat 16) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 2 5 7 0 1 1 0 0 0
  exact no_case_0016

theorem no_case_0017 :
    ¬ SharedPredecessorWindow.Supported 0 2 5 8 0 1 1 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0017 : CaseCheck (caseOfNat 17) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 2 5 8 0 1 1 0 0 0
  exact no_case_0017

theorem no_case_0018 :
    ¬ SharedPredecessorWindow.Supported 0 7 14 4 0 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0018 : CaseCheck (caseOfNat 18) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 7 14 4 0 0 0 0 0 1
  exact no_case_0018

private theorem row_0019 : CaseCheck (caseOfNat 19) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0020 :
    ¬ SharedPredecessorWindow.Supported 0 7 14 5 0 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0020 : CaseCheck (caseOfNat 20) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 7 14 5 0 0 0 0 0 1
  exact no_case_0020

theorem no_case_0021 :
    ¬ SharedPredecessorWindow.Supported 0 7 14 7 0 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0021 : CaseCheck (caseOfNat 21) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 7 14 7 0 0 0 0 0 1
  exact no_case_0021

theorem no_case_0022 :
    ¬ SharedPredecessorWindow.Supported 0 7 14 8 0 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0022 : CaseCheck (caseOfNat 22) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 7 14 8 0 0 0 0 0 1
  exact no_case_0022

theorem no_case_0023 :
    ¬ SharedPredecessorWindow.Supported 0 7 14 5 0 0 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0023 : CaseCheck (caseOfNat 23) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 7 14 5 0 0 1 0 0 1
  exact no_case_0023

theorem no_case_0024 :
    ¬ SharedPredecessorWindow.Supported 0 7 14 7 0 0 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0024 : CaseCheck (caseOfNat 24) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 7 14 7 0 0 1 0 0 1
  exact no_case_0024

theorem no_case_0025 :
    ¬ SharedPredecessorWindow.Supported 0 7 14 8 0 0 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0025 : CaseCheck (caseOfNat 25) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 7 14 8 0 0 1 0 0 1
  exact no_case_0025

private theorem row_0026 : CaseCheck (caseOfNat 26) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0027 : CaseCheck (caseOfNat 27) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0028 : CaseCheck (caseOfNat 28) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0029 : CaseCheck (caseOfNat 29) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0030 :
    ¬ SharedPredecessorWindow.Supported 0 2 5 7 1 1 1 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0030 : CaseCheck (caseOfNat 30) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 2 5 7 1 1 1 0 0 0
  exact no_case_0030

theorem no_case_0031 :
    ¬ SharedPredecessorWindow.Supported 0 2 5 8 1 1 1 0 0 0 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0031 : CaseCheck (caseOfNat 31) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 2 5 8 1 1 1 0 0 0
  exact no_case_0031

theorem no_case_0032 :
    ¬ SharedPredecessorWindow.Supported 0 7 14 4 1 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0032 : CaseCheck (caseOfNat 32) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 7 14 4 1 0 0 0 0 1
  exact no_case_0032

theorem no_case_0033 :
    ¬ SharedPredecessorWindow.Supported 0 7 14 5 1 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0033 : CaseCheck (caseOfNat 33) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 7 14 5 1 0 0 0 0 1
  exact no_case_0033

theorem no_case_0034 :
    ¬ SharedPredecessorWindow.Supported 0 7 14 7 1 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0034 : CaseCheck (caseOfNat 34) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 7 14 7 1 0 0 0 0 1
  exact no_case_0034

theorem no_case_0035 :
    ¬ SharedPredecessorWindow.Supported 0 7 14 8 1 0 0 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0035 : CaseCheck (caseOfNat 35) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 7 14 8 1 0 0 0 0 1
  exact no_case_0035

theorem no_case_0036 :
    ¬ SharedPredecessorWindow.Supported 0 7 14 5 1 0 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0036 : CaseCheck (caseOfNat 36) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 7 14 5 1 0 1 0 0 1
  exact no_case_0036

theorem no_case_0037 :
    ¬ SharedPredecessorWindow.Supported 0 7 14 7 1 0 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0037 : CaseCheck (caseOfNat 37) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 0 7 14 7 1 0 1 0 0 1
  exact no_case_0037

private theorem row_0038 : CaseCheck (caseOfNat 38) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0039 : CaseCheck (caseOfNat 39) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0040 : CaseCheck (caseOfNat 40) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0041 : CaseCheck (caseOfNat 41) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0042 : CaseCheck (caseOfNat 42) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0043 : CaseCheck (caseOfNat 43) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0044 : CaseCheck (caseOfNat 44) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0045 : CaseCheck (caseOfNat 45) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0046 : CaseCheck (caseOfNat 46) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0047 : CaseCheck (caseOfNat 47) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0048 : CaseCheck (caseOfNat 48) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0049 : CaseCheck (caseOfNat 49) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0050 : CaseCheck (caseOfNat 50) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0051 : CaseCheck (caseOfNat 51) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0052 : CaseCheck (caseOfNat 52) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0053 : CaseCheck (caseOfNat 53) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0054 : CaseCheck (caseOfNat 54) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0055 : CaseCheck (caseOfNat 55) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0056 :
    ¬ SharedPredecessorWindow.Supported 2 6 13 6 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0056 : CaseCheck (caseOfNat 56) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 2 6 13 6 0 1 1 0 0 1
  exact no_case_0056

theorem no_case_0057 :
    ¬ SharedPredecessorWindow.Supported 2 6 13 7 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0057 : CaseCheck (caseOfNat 57) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 2 6 13 7 0 1 1 0 0 1
  exact no_case_0057

theorem no_case_0058 :
    ¬ SharedPredecessorWindow.Supported 2 6 13 9 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0058 : CaseCheck (caseOfNat 58) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 2 6 13 9 0 1 1 0 0 1
  exact no_case_0058

private theorem row_0059 : CaseCheck (caseOfNat 59) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0060 : CaseCheck (caseOfNat 60) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0061 : CaseCheck (caseOfNat 61) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

private theorem row_0062 : CaseCheck (caseOfNat 62) := by
  refine ⟨by decide,by decide,?_⟩
  intro hflag
  change true=false at hflag
  cases hflag

theorem no_case_0063 :
    ¬ SharedPredecessorWindow.Supported 2 8 17 13 0 1 1 0 0 1 := by
  intro hs
  rcases hs with ⟨v0,k0,v1,k1,v2,k2,hl0,hl1,hl2,ha01,ha23,hlo,hhi,hv12⟩
  have bv0 := v0.isLt
  have bk0 := k0.isLt
  have bv1 := v1.isLt
  have bk1 := k1.isLt
  have bv2 := v2.isLt
  have bk2 := k2.isLt
  omega

private theorem row_0063 : CaseCheck (caseOfNat 63) := by
  refine ⟨by decide,by decide,?_⟩
  intro _hflag
  change ¬ SharedPredecessorWindow.Supported 2 8 17 13 0 1 1 0 0 1
  exact no_case_0063

theorem case_block_000 : Block16 CaseCheck 0 :=
  Fin.cases (row_0000) (Fin.cases (row_0001) (Fin.cases (row_0002) (Fin.cases (row_0003) (Fin.cases (row_0004) (Fin.cases (row_0005) (Fin.cases (row_0006) (Fin.cases (row_0007) (Fin.cases (row_0008) (Fin.cases (row_0009) (Fin.cases (row_0010) (Fin.cases (row_0011) (Fin.cases (row_0012) (Fin.cases (row_0013) (Fin.cases (row_0014) (Fin.cases (row_0015) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_001 : Block16 CaseCheck 1 :=
  Fin.cases (row_0016) (Fin.cases (row_0017) (Fin.cases (row_0018) (Fin.cases (row_0019) (Fin.cases (row_0020) (Fin.cases (row_0021) (Fin.cases (row_0022) (Fin.cases (row_0023) (Fin.cases (row_0024) (Fin.cases (row_0025) (Fin.cases (row_0026) (Fin.cases (row_0027) (Fin.cases (row_0028) (Fin.cases (row_0029) (Fin.cases (row_0030) (Fin.cases (row_0031) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_002 : Block16 CaseCheck 2 :=
  Fin.cases (row_0032) (Fin.cases (row_0033) (Fin.cases (row_0034) (Fin.cases (row_0035) (Fin.cases (row_0036) (Fin.cases (row_0037) (Fin.cases (row_0038) (Fin.cases (row_0039) (Fin.cases (row_0040) (Fin.cases (row_0041) (Fin.cases (row_0042) (Fin.cases (row_0043) (Fin.cases (row_0044) (Fin.cases (row_0045) (Fin.cases (row_0046) (Fin.cases (row_0047) (fun j => Fin.elim0 j))))))))))))))))

theorem case_block_003 : Block16 CaseCheck 3 :=
  Fin.cases (row_0048) (Fin.cases (row_0049) (Fin.cases (row_0050) (Fin.cases (row_0051) (Fin.cases (row_0052) (Fin.cases (row_0053) (Fin.cases (row_0054) (Fin.cases (row_0055) (Fin.cases (row_0056) (Fin.cases (row_0057) (Fin.cases (row_0058) (Fin.cases (row_0059) (Fin.cases (row_0060) (Fin.cases (row_0061) (Fin.cases (row_0062) (Fin.cases (row_0063) (fun j => Fin.elim0 j))))))))))))))))

theorem seed_block_000 : Block16 SeedDataCheck 0 := by decide

theorem seed_block_001 : Block16 SeedDataCheck 1 := by decide

theorem seed_block_002 : Block16 SeedDataCheck 2 := by decide

theorem seed_block_003 : Block16 SeedDataCheck 3 := by decide

theorem seed_block_004 : Block16 SeedDataCheck 4 := by decide

theorem seed_block_005 : Block16 SeedDataCheck 5 := by decide

theorem seed_block_006 : Block16 SeedDataCheck 6 := by decide

theorem seed_block_007 : Block16 SeedDataCheck 7 := by decide

theorem seed_block_008 : Block16 SeedDataCheck 8 := by decide

theorem seed_block_009 : Block16 SeedDataCheck 9 := by decide

theorem seed_block_010 : Block16 SeedDataCheck 10 := by decide

theorem seed_block_011 : Block16 SeedDataCheck 11 := by decide

theorem seed_block_012 : Block16 SeedDataCheck 12 := by decide

theorem cases_checked : ∀ j : Fin 4, Block16 CaseCheck (0+j.val) :=
  Fin.cases (case_block_000) (Fin.cases (case_block_001) (Fin.cases (case_block_002) (Fin.cases (case_block_003) (fun j => Fin.elim0 j))))

theorem seeds_exact : ∀ j : Fin 13, Block16 SeedDataCheck (0+j.val) :=
  Fin.cases (seed_block_000) (Fin.cases (seed_block_001) (Fin.cases (seed_block_002) (Fin.cases (seed_block_003) (Fin.cases (seed_block_004) (Fin.cases (seed_block_005) (Fin.cases (seed_block_006) (Fin.cases (seed_block_007) (Fin.cases (seed_block_008) (Fin.cases (seed_block_009) (Fin.cases (seed_block_010) (Fin.cases (seed_block_011) (Fin.cases (seed_block_012) (fun j => Fin.elim0 j)))))))))))))

#print axioms cases_checked
#print axioms seeds_exact
end UniformSixRelaxationProbe.SavedFourHistoryCertificate.Catalog00
