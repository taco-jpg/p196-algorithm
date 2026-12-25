import P196.N228RootPrefix17415.NinePairs
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth0
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth1
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth2
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth3
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth4
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth5
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth6
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth7
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth8
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth9
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth10
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth11
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth12
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth13
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth14
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth15
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth16
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth17
import P196.N228RootPrefix17415.FiveZeroChecks.Sixth18

namespace N228RootPrefix17415
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem five_zero_sixth_exhausted (w : Nat) (hw : w ≤ 18) :
    ∃ n, n ≤ 45 ∧ layers [[17,4,15,5,0,w]] n = [] := by
  have hc : w=0 ∨ w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=6 ∨ w=7 ∨ w=8 ∨ w=9 ∨ w=10 ∨ w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 ∨ w=17 ∨ w=18 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨16, by decide, sixth1741550_0_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_1_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_2_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_3_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_4_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_5_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_6_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_7_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_8_exhausted⟩
  · exact ⟨23, by decide, sixth1741550_9_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_10_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_11_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_12_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_13_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_14_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_15_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_16_exhausted⟩
  · exact ⟨16, by decide, sixth1741550_17_exhausted⟩
  · exact ⟨23, by decide, sixth1741550_18_exhausted⟩

/-- The actual closing edge requires a physical sixth cell. Every bounded
sixth is ruled out by its opening certificate, for every finite suffix. -/
theorem first228_no_prefix1741550
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,15,5,0]++T := by
  intro hroot
  obtain ⟨w,U,rfl⟩ :=
    first228_fifth_not_terminal Q h k 5 0 T (by decide) (by decide) hroot
  have hr : Q (76*k.val)=[17,4,15,5,0,w]++U := by simpa using hroot
  have hedge := first228_edges45 Q h k 0 (by decide)
  have hw : w≤18 := hedge.1 w (by
    simpa only [Nat.add_zero,hr] using
      (show w ∈ [17,4,15,5,0,w]++U from by simp))
  obtain ⟨n,hn,hc⟩ := five_zero_sixth_exhausted w hw
  have hp : HasPrefix [[17,4,15,5,0,w]] (Q (76*k.val+0)) :=
    ⟨[17,4,15,5,0,w],by simp,U,by simpa only [Nat.add_zero] using hr⟩
  have he := layers_sound n [[17,4,15,5,0,w]] (fun i => Q (76*k.val+i)) hp
    (fun t ht => geometry45 ⟨t,by omega⟩)
    (fun t ht => high45 ⟨t,by omega⟩)
    (fun t ht => first228_edges45 Q h k t (by omega))
  rw [hc] at he
  obtain ⟨A,hA,_,_⟩ := he
  exact List.not_mem_nil hA

#print axioms first228_no_prefix1741550
end N228RootPrefix17415
