import P196.Bands.Interfaces.IsolatedInterfaces.Ordinary
import P196.Periodic.Bulk.BulkArithmetic.Orders

/-! Canonical marked cuts: the first departure from the left-tail symbol.
Distinct eventual tails make the cut exist and make every translation unique. -/

namespace PaperInterfaceSymmetry

open PaperIsolatedInterfaces

def IsCut (u : Row) (A : Nat) (c : Int) : Prop :=
  u c≠A ∧ ∀ i,i<c → u i=A

theorem cut_unique (u : Row) (A : Nat) (a b : Int)
    (ha : IsCut u A a) (hb : IsCut u A b) : a=b := by
  by_cases hab : a<b
  · exact False.elim (ha.1 (hb.2 a hab))
  · by_cases hba : b<a
    · exact False.elim (hb.1 (ha.2 b hba))
    · omega

theorem cut_exists (u : Profile) (hd : u.low≠u.high) : ∃ c,IsCut u.row u.low c := by
  have hex : ∃ n : Nat,u.row (u.lo+(n:Int))≠u.low := by
    refine ⟨(u.hi-u.lo).toNat,?_⟩
    have he : u.lo+(((u.hi-u.lo).toNat):Int)=u.hi := by have ho:=u.ordered; omega
    rw [he,u.right_tail u.hi (by omega)]
    exact Ne.symm hd
  obtain ⟨n,hn,hm⟩:=PaperBulkArithmetic.least_witness
    (fun n : Nat=>u.row (u.lo+(n:Int))≠u.low) hex
  refine ⟨u.lo+(n:Int),hn,?_⟩
  intro i hi
  by_cases hil : i<u.lo
  · exact u.left_tail i hil
  · by_cases he : u.row i=u.low
    · exact he
    · have hj : u.lo+(((i-u.lo).toNat):Int)=i := by omega
      have hh:=hm (i-u.lo).toNat (by rwa [hj])
      omega

noncomputable def canonicalCut (u : Profile) (hd : u.low≠u.high) : Int :=
  Classical.choose (cut_exists u hd)

theorem canonicalCut_spec (u : Profile) (hd : u.low≠u.high) :
    IsCut u.row u.low (canonicalCut u hd) := Classical.choose_spec (cut_exists u hd)

theorem shift_cut (u : Row) (A : Nat) (c v : Int) (h : IsCut u A c) :
    IsCut (shiftRow v u) A (c+v) := by
  refine ⟨?_,?_⟩
  · simpa only [shiftRow,Int.add_sub_cancel] using h.1
  · intro i hi
    exact h.2 (i-v) (by omega)

theorem canonicalCut_shift (u : Profile) (hd : u.low≠u.high) (v : Int) :
    canonicalCut (u.shift v) hd=canonicalCut u hd+v :=
  cut_unique (u.shift v).row u.low _ _ (canonicalCut_spec (u.shift v) hd)
    (shift_cut u.row u.low (canonicalCut u hd) v (canonicalCut_spec u hd))

/-- Distinct eventual tails exclude every nonzero translation period. -/
theorem translations_injective (u : Profile) (hd : u.low≠u.high) (p q : Int)
    (he : shiftRow p u.row=shiftRow q u.row) : p=q := by
  have hp:=shift_cut u.row u.low (canonicalCut u hd) p (canonicalCut_spec u hd)
  have hq:=shift_cut u.row u.low (canonicalCut u hd) q (canonicalCut_spec u hd)
  rw [he] at hp
  have h:=cut_unique _ u.low _ _ hp hq
  omega

theorem no_nonzero_translation (u : Profile) (hd : u.low≠u.high) (p : Int)
    (he : shiftRow p u.row=u.row) : p=0 := by
  apply translations_injective u hd p 0
  exact he.trans (by funext i; simp [shiftRow])

end PaperInterfaceSymmetry

#print axioms PaperInterfaceSymmetry.cut_exists
#print axioms PaperInterfaceSymmetry.canonicalCut_shift
#print axioms PaperInterfaceSymmetry.translations_injective
#print axioms PaperInterfaceSymmetry.no_nonzero_translation
