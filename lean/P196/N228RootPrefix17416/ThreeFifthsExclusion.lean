import P196.N228RootPrefix17416.FifthTwelve
import P196.N228RootPrefix17416.FifthThirteen
import P196.N228RootPrefix17416.FifthFourteen
import P196.N228RootPrefix17415.First228
import P196.N228ClosingPrefix17416.FifthAfterNineLowerTwelve

namespace N228RootPrefix17416
open N228RootPrefix17415
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem first228_no_empty_prefix
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (P T : List Nat) (n : Nat) (hn : n≤45)
    (hc : layers [P] n = []) :
    Q (76*k.val) ≠ P++T := by
  intro hroot
  have hp : HasPrefix [P] (Q (76*k.val+0)) :=
    ⟨P,by simp,T,by simpa only [Nat.add_zero] using hroot⟩
  have he := layers_sound n [P] (fun i => Q (76*k.val+i)) hp
    (fun t ht => geometry45 ⟨t,by omega⟩)
    (fun t ht => high45 ⟨t,by omega⟩)
    (fun t ht => first228_edges45 Q h k t (by omega))
  rw [hc] at he
  obtain ⟨A,hA,_,_⟩ := he
  exact List.not_mem_nil hA

/-- This exclusion keeps the actual root word and its arbitrary finite tail. -/
theorem first228_no_prefix17416912
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,16,9,12]++T :=
  first228_no_empty_prefix Q h k [17,4,16,9,12] T 10
    (by decide) prefix17416912_exhausted

theorem first228_no_prefix17416913
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,16,9,13]++T :=
  first228_no_empty_prefix Q h k [17,4,16,9,13] T 12
    (by decide) prefix17416913_exhausted

theorem first228_no_prefix17416914
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,16,9,14]++T :=
  first228_no_empty_prefix Q h k [17,4,16,9,14] T 12
    (by decide) prefix17416914_exhausted

/-- The accepted closing interval supplies a physical fifth even for short
tails. The three saved-layer certificates eliminate every permitted value. -/
theorem first228_no_prefix174169
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3)
    (T : List Nat) : Q (76*k.val) ≠ [17,4,16,9]++T := by
  intro hroot
  obtain ⟨x,U,hT,hlo,hhi⟩ :=
    N228ClosingPrefix17416.first228_prefix174169_fifth_twelve_fourteen Q h k T hroot
  have hx : x=12 ∨ x=13 ∨ x=14 := by omega
  rcases hx with rfl | rfl | rfl
  · apply first228_no_prefix17416912 Q h k U
    simpa only [hT,List.cons_append,List.nil_append] using hroot
  · apply first228_no_prefix17416913 Q h k U
    simpa only [hT,List.cons_append,List.nil_append] using hroot
  · apply first228_no_prefix17416914 Q h k U
    simpa only [hT,List.cons_append,List.nil_append] using hroot

#print axioms first228_no_prefix17416912
#print axioms first228_no_prefix17416913
#print axioms first228_no_prefix17416914
#print axioms first228_no_prefix174169
end N228RootPrefix17416

