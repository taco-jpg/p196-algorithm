import P196.Bands.Interfaces.InterfaceDictionary.Records

/-! Canonical normalization is determined by the actual row, independently
of support cutoffs or selected carry witnesses. -/

namespace PaperInterfaceDictionary

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry PaperInterfaceGrowth

theorem row_equal_tails (u v : Profile) (he : u.row=v.row) :
    u.low=v.low ∧ u.high=v.high := by
  constructor
  · let i:=min u.lo v.lo-1
    have h1:=u.left_tail i (by dsimp [i]; omega)
    have h2:=v.left_tail i (by dsimp [i]; omega)
    rw [he] at h1
    exact h1.symm.trans h2
  · let i:=max u.hi v.hi
    have h1:=u.right_tail i (by dsimp [i]; omega)
    have h2:=v.right_tail i (by dsimp [i]; omega)
    rw [he] at h1
    exact h1.symm.trans h2

theorem canonicalCut_ext (u v : Profile) (hu : u.low≠u.high) (hv : v.low≠v.high)
    (he : u.row=v.row) : canonicalCut u hu=canonicalCut v hv := by
  have ht:=row_equal_tails u v he
  have hc:=canonicalCut_spec u hu
  rw [he,ht.1] at hc
  exact cut_unique v.row v.low _ _ hc (canonicalCut_spec v hv)

theorem rightCut_ext (u v : Profile) (hu : u.low≠u.high) (hv : v.low≠v.high)
    (he : u.row=v.row) : rightCut u hu=rightCut v hv := by
  unfold rightCut
  rw [canonicalCut_ext u.reflected v.reflected hu.symm hv.symm
    (congrArg reflect he)]

theorem coreWidth_ext (u v : Profile) (hu : u.low≠u.high) (hv : v.low≠v.high)
    (he : u.row=v.row) : coreWidth u hu=coreWidth v hv := by
  simp only [coreWidth,rightCut_ext u v hu hv he,canonicalCut_ext u v hu hv he]

theorem coreWord_ext (u v : Profile) (hu : u.low≠u.high) (hv : v.low≠v.high)
    (he : u.row=v.row) : coreWord u hu=coreWord v hv := by
  simp only [coreWord,coreWidth_ext u v hu hv he,canonicalCut_ext u v hu hv he,he]

theorem normalized_rows_equal (u v : Profile) (hu : u.low≠u.high) (hv : v.low≠v.high)
    (hl : u.low=v.low) (hh : u.high=v.high)
    (hcu : canonicalCut u hu=0) (hcv : canonicalCut v hv=0)
    (hW : coreWord u hu=coreWord v hv) : u.row=v.row := by
  have h1:=core_reconstruction u hu
  have h2:=core_reconstruction v hv
  rw [hcu] at h1
  rw [hcv] at h2
  rw [h1,h2,hl,hh,hW]

end PaperInterfaceDictionary

#print axioms PaperInterfaceDictionary.row_equal_tails
#print axioms PaperInterfaceDictionary.canonicalCut_ext
#print axioms PaperInterfaceDictionary.coreWord_ext
#print axioms PaperInterfaceDictionary.normalized_rows_equal
