import P196.N228RootPrefix17415.First228
import P196.N228ClosingPrefix17415.FourthFourFifthNine
import P196.N228RootPrefix17415.FourNineChecks.Sixth0
import P196.N228RootPrefix17415.FourNineChecks.Sixth1
import P196.N228RootPrefix17415.FourNineChecks.Sixth2
import P196.N228RootPrefix17415.FourNineChecks.Sixth3
import P196.N228RootPrefix17415.FourNineChecks.Sixth4
import P196.N228RootPrefix17415.FourNineChecks.Sixth5
import P196.N228RootPrefix17415.FourNineChecks.Sixth6
import P196.N228RootPrefix17415.FourNineChecks.Sixth7
import P196.N228RootPrefix17415.FourNineChecks.Sixth8
import P196.N228RootPrefix17415.FourNineChecks.Sixth9

namespace N228RootPrefix17415
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem four_nine_sixth_exhausted (w : Nat) (hw : w ≤ 9) :
    ∃ n, n ≤ 45 ∧ layers [[17,4,15,4,9,w]] n = [] := by
  have hc : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨18, by decide, sixth17415490_exhausted⟩
  · exact ⟨18, by decide, sixth17415491_exhausted⟩
  · exact ⟨18, by decide, sixth17415492_exhausted⟩
  · exact ⟨23, by decide, sixth17415493_exhausted⟩
  · exact ⟨18, by decide, sixth17415494_exhausted⟩
  · exact ⟨23, by decide, sixth17415495_exhausted⟩
  · exact ⟨18, by decide, sixth17415496_exhausted⟩
  · exact ⟨23, by decide, sixth17415497_exhausted⟩
  · exact ⟨23, by decide, sixth17415498_exhausted⟩
  · exact ⟨23, by decide, sixth17415499_exhausted⟩

/-- The actual closing edges supply a physical sixth at most9. Each possible
sixth is ruled out by its opening certificate, for every finite suffix. -/
theorem first228_no_prefix1741549
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,15,4,9]++T := by
  intro hroot
  obtain ⟨w,U,rfl,hw⟩ :=
    N228ClosingPrefix17415.first228_prefix1741549_shape Q h k T hroot
  obtain ⟨n,hn,hc⟩ := four_nine_sixth_exhausted w hw
  have hr : Q (76*k.val)=[17,4,15,4,9,w]++U := by simpa using hroot
  have hp : HasPrefix [[17,4,15,4,9,w]] (Q (76*k.val+0)) :=
    ⟨[17,4,15,4,9,w],by simp,U,by simpa only [Nat.add_zero] using hr⟩
  have he := layers_sound n [[17,4,15,4,9,w]] (fun i => Q (76*k.val+i)) hp
    (fun t ht => geometry45 ⟨t,by omega⟩)
    (fun t ht => high45 ⟨t,by omega⟩)
    (fun t ht => first228_edges45 Q h k t (by omega))
  rw [hc] at he
  obtain ⟨A,hA,_,_⟩ := he
  exact List.not_mem_nil hA

#print axioms first228_no_prefix1741549
end N228RootPrefix17415
