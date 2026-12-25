import P196.N228RootPrefix17416.LowFourthChecks
import P196.N228RootPrefix17415.First228
import P196.N228ClosingPrefix17416.FourthStrict

namespace N228RootPrefix17416
open N228RootPrefix17415
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The excluded prefix belongs to the same actual root and arbitrary tail;
each lap uses its own original opening edges. -/
theorem first228_no_low_fourth
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (w : Fin 5) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,16,w.val]++T := by
  intro hroot
  let n : Nat := if w.val=0 then 12 else 10
  have hn : n≤45 := by
    dsimp [n]
    split <;> decide
  have hc : layers [[17,4,16,w.val]] n = [] := low_fourth_exhausted w
  have hp : HasPrefix [[17,4,16,w.val]] (Q (76*k.val+0)) :=
    ⟨[17,4,16,w.val],by simp,T,by simpa only [Nat.add_zero] using hroot⟩
  have he := layers_sound n [[17,4,16,w.val]] (fun i => Q (76*k.val+i)) hp
    (fun t ht => geometry45 ⟨t,by omega⟩)
    (fun t ht => high45 ⟨t,by omega⟩)
    (fun t ht => first228_edges45 Q h k t (by omega))
  rw [hc] at he
  obtain ⟨A,hA,_,_⟩ := he
  exact List.not_mem_nil hA

/-- The checked closing bound supplies a physical fourth. Eliminating
its five low possibilities forces nine without any width premise. -/
theorem first228_prefix17416_fourth_nine
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) (hroot : Q (76*k.val)=[17,4,16]++T) :
    ∃ U, T=9::U := by
  obtain ⟨w,U,hT,hw⟩ :=
    N228ClosingPrefix17416.first228_prefix17416_sharp_fourth Q h k T hroot
  rcases hw with hw | hw
  · exact False.elim (first228_no_low_fourth Q h k ⟨w,by omega⟩ U
      (by simpa [hT] using hroot))
  · exact ⟨U,by simpa [hw] using hT⟩

#print axioms first228_no_low_fourth
#print axioms first228_prefix17416_fourth_nine
end N228RootPrefix17416
