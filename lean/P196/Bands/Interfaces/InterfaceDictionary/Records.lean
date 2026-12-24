import P196.Bands.Interfaces.InterfaceDictionary.Core
import P196.Bands.Interfaces.InterfaceDictionary.Enumeration

/-! Explicit oriented and phased dictionaries. Untrimmed words may be
included in this finite cover; the actual canonical cores form a subset. -/

namespace PaperInterfaceDictionary

open Agent109 PaperIsolatedInterfaces PaperInterfaceSymmetry PaperInterfaceGrowth
open P196.Agent9.Ensemble

abbrev OrientedCore := Bool × Word
abbrev State := Nat × OrientedCore

def orientedDictionary (H : Nat) : List OrientedCore :=
  [false,true].flatMap (fun o=>(boundedWords H).map (fun W=>(o,W)))

def phasedDictionary (p H : Nat) : List State :=
  (List.range p).flatMap (fun j=>(orientedDictionary H).map (fun s=>(j,s)))

def dictionaryStates (p H : Nat) : List (Option State) :=
  none::(phasedDictionary p H).map some

def tailLow (A B : Nat) (o : Bool) : Nat := if o then B else A
def tailHigh (A B : Nat) (o : Bool) : Nat := if o then A else B

theorem mem_orientedDictionary (H : Nat) (o : Bool) (W : Word) :
    (o,W)∈orientedDictionary H ↔ W.length≤H ∧ Bounded W := by
  constructor
  · intro h
    obtain ⟨o',_,hW⟩:=List.mem_flatMap.mp h
    obtain ⟨W',hW',he⟩:=List.mem_map.mp hW
    have hh:=(Prod.mk.inj he).2
    subst W'
    exact (mem_boundedWords_iff H W).mp hW'
  · intro h
    apply List.mem_flatMap.mpr
    refine ⟨o,by cases o <;> simp,?_⟩
    exact List.mem_map.mpr ⟨W,(mem_boundedWords_iff H W).mpr h,rfl⟩

theorem orientedDictionary_length (H : Nat) :
    (orientedDictionary H).length=2*coreCount H := by
  rw [orientedDictionary,length_flatMap_map,boundedWords_length]
  rfl

theorem orientedDictionary_nodup (H : Nat) : (orientedDictionary H).Nodup := by
  apply nodup_flatMap_map _ _ _ (by decide) (boundedWords_nodup H)
  intro a _ a' _ b _ b' _ he
  exact Prod.mk.inj he

theorem mem_phasedDictionary (p H j : Nat) (o : Bool) (W : Word) :
    (j,o,W)∈phasedDictionary p H ↔ j<p ∧ W.length≤H ∧ Bounded W := by
  constructor
  · intro h
    obtain ⟨j',hj',hs⟩:=List.mem_flatMap.mp h
    obtain ⟨s,hs,he⟩:=List.mem_map.mp hs
    obtain ⟨hj,hs'⟩:=Prod.mk.inj he
    subst j'
    subst s
    exact ⟨List.mem_range.mp hj',(mem_orientedDictionary H o W).mp hs⟩
  · rintro ⟨hj,hW⟩
    apply List.mem_flatMap.mpr
    exact ⟨j,List.mem_range.mpr hj,List.mem_map.mpr
      ⟨(o,W),(mem_orientedDictionary H o W).mpr hW,rfl⟩⟩

theorem phasedDictionary_length (p H : Nat) :
    (phasedDictionary p H).length=p*(2*coreCount H) := by
  rw [phasedDictionary,length_flatMap_map,List.length_range,orientedDictionary_length]

theorem phasedDictionary_nodup (p H : Nat) : (phasedDictionary p H).Nodup := by
  apply nodup_flatMap_map _ _ _ List.nodup_range (orientedDictionary_nodup H)
  intro a _ a' _ b _ b' _ he
  exact Prod.mk.inj he

theorem dictionary_state_count (p H : Nat) :
    (dictionaryStates p H).length=p*(2*coreCount H)+1 := by
  simp only [dictionaryStates,List.length_cons,List.length_map,phasedDictionary_length]

theorem dictionaryStates_nodup (p H : Nat) : (dictionaryStates p H).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · simp
  · exact List.Pairwise.map some (fun _ _ h he=>h (Option.some.inj he))
      (phasedDictionary_nodup p H)

theorem canonical_record_mem (p H j : Nat) (hj : j<p) (o : Bool)
    (u : Profile) (hd : u.low≠u.high) (hw : coreWidth u hd≤H) :
    some (j,o,coreWord u hd)∈dictionaryStates p H := by
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  refine ⟨(j,o,coreWord u hd),?_,rfl⟩
  exact (mem_phasedDictionary p H j o (coreWord u hd)).mpr
    ⟨hj,by rwa [coreWord_length],coreWord_bounded u hd⟩

theorem oriented_profile_cover (A B H : Nat) (u : Profile) (hd : u.low≠u.high)
    (ht : (u.low=A ∧ u.high=B) ∨ (u.low=B ∧ u.high=A))
    (hw : coreWidth u hd≤H) :
    ∃ o W,(o,W)∈orientedDictionary H ∧
      IsCut (decode (tailLow A B o) (tailHigh A B o) W) u.low 0 ∧
      u.row=shiftRow (canonicalCut u hd) (decode (tailLow A B o) (tailHigh A B o) W) := by
  have hm (o : Bool) : (o,coreWord u hd)∈orientedDictionary H :=
    (mem_orientedDictionary H o _).mpr ⟨by rwa [coreWord_length],coreWord_bounded u hd⟩
  rcases ht with ⟨hA,hB⟩|⟨hB,hA⟩
  · refine ⟨false,coreWord u hd,hm false,?_,?_⟩ <;>
      simp only [tailLow,tailHigh,Bool.false_eq_true,if_false]
    · simpa only [hA,hB] using decoded_canonical_cut u hd
    · simpa only [hA,hB] using core_reconstruction u hd
  · refine ⟨true,coreWord u hd,hm true,?_,?_⟩ <;>
      simp only [tailLow,tailHigh,Bool.true_eq,if_true]
    · simpa only [hA,hB] using decoded_canonical_cut u hd
    · simpa only [hA,hB] using core_reconstruction u hd

end PaperInterfaceDictionary

#print axioms PaperInterfaceDictionary.mem_orientedDictionary
#print axioms PaperInterfaceDictionary.orientedDictionary_length
#print axioms PaperInterfaceDictionary.orientedDictionary_nodup
#print axioms PaperInterfaceDictionary.mem_phasedDictionary
#print axioms PaperInterfaceDictionary.dictionary_state_count
#print axioms PaperInterfaceDictionary.dictionaryStates_nodup
#print axioms PaperInterfaceDictionary.canonical_record_mem
#print axioms PaperInterfaceDictionary.oriented_profile_cover
