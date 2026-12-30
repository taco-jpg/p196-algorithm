import P196.Bands.Interfaces.InterfaceGrowth.Lengths

/-! REPORT_205 D6: canonical stripping of both constant tails. The empty
sharp core is retained, and every normalization records its unique shift. -/

namespace PaperInterfaceDictionary

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry PaperInterfaceGrowth

noncomputable def rightCut (u : Profile) (hd : u.low≠u.high) : Int :=
  1-canonicalCut u.reflected hd.symm

theorem rightCut_spec (u : Profile) (hd : u.low≠u.high) :
    u.row (rightCut u hd-1)≠u.high ∧ ∀ i,rightCut u hd≤i → u.row i=u.high := by
  have hc:=canonicalCut_spec u.reflected hd.symm
  constructor
  · have he : rightCut u hd-1= -canonicalCut u.reflected hd.symm := by
      unfold rightCut
      omega
    rw [he]
    exact hc.1
  · intro i hi
    have hh:=hc.2 (-i) (by unfold rightCut at hi; omega)
    simpa only [Profile.reflected,reflect,Int.neg_neg] using hh

theorem canonical_cuts_ordered (u : Profile) (hd : u.low≠u.high) :
    canonicalCut u hd≤rightCut u hd := by
  by_cases h : canonicalCut u hd≤rightCut u hd
  · exact h
  · have hl:=(canonicalCut_spec u hd).2 (rightCut u hd) (by omega)
    have hr:=(rightCut_spec u hd).2 (rightCut u hd) (by omega)
    exact False.elim (hd (hl.symm.trans hr))

theorem right_cut_in_core (u : Profile) (hd : u.low≠u.high) :
    u.lo≤rightCut u hd ∧ rightCut u hd≤u.hi := by
  have hh:=canonical_cut_in_core u.reflected hd.symm
  change 1-u.hi≤canonicalCut u.reflected hd.symm ∧ canonicalCut u.reflected hd.symm≤1-u.lo at hh
  unfold rightCut
  omega

noncomputable def coreWidth (u : Profile) (hd : u.low≠u.high) : Nat :=
  (rightCut u hd-canonicalCut u hd).toNat

theorem coreWidth_cast (u : Profile) (hd : u.low≠u.high) :
    (coreWidth u hd:Int)=rightCut u hd-canonicalCut u hd := by
  have hh:=canonical_cuts_ordered u hd
  exact Int.toNat_of_nonneg (by omega)

noncomputable def coreWord (u : Profile) (hd : u.low≠u.high) : Word :=
  (List.range (coreWidth u hd)).map (fun (i : Nat)=>u.row (canonicalCut u hd+(i:Int)))

theorem coreWord_length (u : Profile) (hd : u.low≠u.high) :
    (coreWord u hd).length=coreWidth u hd := by simp [coreWord]

theorem coreWord_getD (u : Profile) (hd : u.low≠u.high) (i : Nat) (hi : i<coreWidth u hd) :
    (coreWord u hd).getD i 0=u.row (canonicalCut u hd+(i:Int)) := by
  simp only [coreWord,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range hi,Option.map_some,Option.getD_some]
  rfl

theorem coreWord_bounded (u : Profile) (hd : u.low≠u.high) : Bounded (coreWord u hd) := by
  intro x hx
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
  exact u.bounded _

theorem coreWord_trimmed (u : Profile) (hd : u.low≠u.high) (hw : 0<coreWidth u hd) :
    (coreWord u hd).getD 0 0≠u.low ∧
      (coreWord u hd).getD ((coreWord u hd).length-1) 0≠u.high := by
  constructor
  · rw [coreWord_getD u hd 0 hw]
    simpa only [Int.natCast_zero,Int.add_zero] using (canonicalCut_spec u hd).1
  · rw [coreWord_length,coreWord_getD u hd (coreWidth u hd-1) (by omega)]
    have hc:=coreWidth_cast u hd
    have he : canonicalCut u hd+((coreWidth u hd-1:Int))=rightCut u hd-1 := by omega
    have hn : ((coreWidth u hd-1:Nat):Int)=(coreWidth u hd:Int)-1 := by omega
    rw [hn,he]
    exact (rightCut_spec u hd).1

def decode (A B : Nat) (W : Word) : Row := fun i=>
  if i<0 then A else if i<(W.length:Int) then extend W i else B

theorem core_reconstruction (u : Profile) (hd : u.low≠u.high) :
    u.row=shiftRow (canonicalCut u hd) (decode u.low u.high (coreWord u hd)) := by
  funext i
  change u.row i=decode u.low u.high (coreWord u hd) (i-canonicalCut u hd)
  unfold decode
  by_cases hl : i<canonicalCut u hd
  · rw [if_pos (by omega)]
    exact (canonicalCut_spec u hd).2 i hl
  · rw [if_neg (by omega)]
    by_cases hr : i<rightCut u hd
    · have hc:=coreWidth_cast u hd
      rw [if_pos (by rw [coreWord_length]; omega)]
      have hnon : 0≤i-canonicalCut u hd := by omega
      have hindex : (i-canonicalCut u hd).toNat<coreWidth u hd := by omega
      simp only [extend,if_pos hnon]
      change u.row i=(coreWord u hd).getD (i-canonicalCut u hd).toNat 0
      rw [coreWord_getD u hd _ hindex]
      congr 1
      omega
    · rw [if_neg (by rw [coreWord_length]; have hc:=coreWidth_cast u hd; omega)]
      exact (rightCut_spec u hd).2 i (by omega)

theorem decoded_canonical_cut (u : Profile) (hd : u.low≠u.high) :
    IsCut (decode u.low u.high (coreWord u hd)) u.low 0 := by
  refine ⟨?_,?_⟩
  · have hh:=congrFun (core_reconstruction u hd) (canonicalCut u hd)
    simp only [shiftRow,Int.sub_self] at hh
    exact fun he=>(canonicalCut_spec u hd).1 (hh.trans he)
  · intro i hi
    simp only [decode,if_pos hi]

theorem canonical_shift_unique (u : Profile) (hd : u.low≠u.high) (w : Row) (v : Int)
    (hw : IsCut w u.low 0) (he : u.row=shiftRow v w) : v=canonicalCut u hd := by
  have hh:=shift_cut w u.low 0 v hw
  rw [Int.zero_add,←he] at hh
  exact cut_unique u.row u.low v (canonicalCut u hd) hh (canonicalCut_spec u hd)

end PaperInterfaceDictionary

#print axioms PaperInterfaceDictionary.rightCut_spec
#print axioms PaperInterfaceDictionary.canonical_cuts_ordered
#print axioms PaperInterfaceDictionary.right_cut_in_core
#print axioms PaperInterfaceDictionary.coreWord_bounded
#print axioms PaperInterfaceDictionary.coreWord_trimmed
#print axioms PaperInterfaceDictionary.core_reconstruction
#print axioms PaperInterfaceDictionary.decoded_canonical_cut
#print axioms PaperInterfaceDictionary.canonical_shift_unique
