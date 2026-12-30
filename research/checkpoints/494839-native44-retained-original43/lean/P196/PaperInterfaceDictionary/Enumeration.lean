import P196.Drafts.Agent9FiniteEnsembleMarkerCount.Agent9FiniteProducts

/-! Shared explicit enumeration of all nineteen-symbol words of bounded
length. The existing finite alphabet product is reused unchanged. -/

namespace PaperInterfaceDictionary

open P196.Agent9.Ensemble

def boundedWords (H : Nat) : List (List Nat) :=
  (List.range (H+1)).flatMap (wordChoices (List.range 19))

def coreCount (H : Nat) : Nat :=
  ((List.range (H+1)).map (fun k=>19^k)).sum

theorem mem_boundedWords_iff (H : Nat) (W : List Nat) :
    W∈boundedWords H ↔ W.length≤H ∧ ∀ a,a∈W → a≤18 := by
  constructor
  · intro h
    obtain ⟨k,hk,hW⟩:=List.mem_flatMap.mp h
    have hh:=(mem_wordChoices (List.range 19) k W).mp hW
    have hk':=List.mem_range.mp hk
    refine ⟨by omega,?_⟩
    intro a ha
    have hb:=List.mem_range.mp (hh.2 a ha)
    omega
  · rintro ⟨hW,hb⟩
    apply List.mem_flatMap.mpr
    refine ⟨W.length,List.mem_range.mpr (by omega),?_⟩
    apply (mem_wordChoices (List.range 19) W.length W).mpr
    exact ⟨rfl,fun a ha=>List.mem_range.mpr (by have hh:=hb a ha; omega)⟩

theorem boundedWords_length (H : Nat) : (boundedWords H).length=coreCount H := by
  simp only [boundedWords,List.length_flatMap,length_wordChoices,List.length_range,coreCount]

theorem boundedWords_nodup (H : Nat) : (boundedWords H).Nodup := by
  have hn : (List.range (H+1)).Nodup:=List.nodup_range
  apply List.pairwise_flatMap.mpr
  constructor
  · intro k _
    exact wordChoices_nodup _ List.nodup_range k
  · apply List.Pairwise.imp_of_mem (p := hn)
    intro k l _ _ hne W hW V hV he
    have hk:=((mem_wordChoices (List.range 19) k W).mp hW).1
    have hl:=((mem_wordChoices (List.range 19) l V).mp hV).1
    subst V
    exact hne (hk.symm.trans hl)

end PaperInterfaceDictionary

#print axioms PaperInterfaceDictionary.mem_boundedWords_iff
#print axioms PaperInterfaceDictionary.boundedWords_length
#print axioms PaperInterfaceDictionary.boundedWords_nodup
