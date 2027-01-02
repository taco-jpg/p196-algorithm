import Lean.Elab.Command
import P196.OriginalCountObserver.NineOutputPortGrammar

/-!
Complete original Ready preimages of a positive output-nine stock after an
arbitrary nonempty cap. The actual center and optional final emitted pair
remain in the same original path. This is an inverse-grammar interface,
not an assertion that the literal196 orbit reaches or avoids the grammar.
-/
namespace P196.OriginalCountObserver.PositiveNineStockInverse
open Lean Elab
open Lean.Elab.Command (modifyScope)
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.NineOutputPortGrammar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

elab "use_nine_stock_inverse " ids:ident* : command => do
  for id in ids do
    let nm := Lean.mkPrivateNameCore
      `P196.OriginalCountObserver.QuietGapInverseStock
      (`P196.OriginalCountObserver.QuietGapInverseStock ++ id.getId)
    let _ ← Lean.getConstInfo nm
    modifyScope fun scope =>
      { scope with openDecls := OpenDecl.explicit id.getId nm :: scope.openDecls }

use_nine_stock_inverse ready_pair_path path_split_output path_length word_eta

def NineStockInverseGrammar
    (cap : List Nat) (n : Nat) (z : Option Nat) (p : Word) : Prop :=
  ∃ (b : Nat) (front back : List Nat) (s t : State),
    b ≤ 1 ∧ front.length = cap.length ∧
    PairPath (initial b) front cap s ∧
    FinishedNineSuffix s back n t p.center z ∧
    p.pairs = front ++ back

theorem positive_nine_stock_inverse_grammar
    (cap : List Nat) (hcap : cap ≠ []) (k : Nat)
    (z : Option Nat) (p : Word) :
    (Ready p ∧ stepWord p = ⟨cap ++ List.replicate (k+1) 9,z⟩) ↔
      NineStockInverseGrammar cap (k+1) z p := by
  constructor
  · rintro ⟨hr,he⟩
    obtain ⟨b,ys,t,hb,hpath,hterm,hstep⟩ := ready_pair_path p hr
    have hw := hstep.symm.trans he
    have hout :
        ys ++ (terminalExtra t p.center).toList =
          cap ++ List.replicate (k+1) 9 := congrArg Word.pairs hw
    have hc : terminalCenter t p.center = z := congrArg Word.center hw
    cases hext : terminalExtra t p.center with
    | none =>
      have hy : ys = cap ++ List.replicate (k+1) 9 := by
        simpa only [hext,Option.toList_none,List.append_nil] using hout
      rw [hy] at hpath
      obtain ⟨front,back,s,hinput,hfront,hback⟩ :=
        path_split_output cap (List.replicate (k+1) 9) hpath
      have hphys :=
        nonempty_original_prefix_port b hb front cap s hfront hcap
      refine ⟨b,front,back,s,t,hb,path_length hfront,hfront,?_,hinput⟩
      apply (finished_nines_iff s back (k+1) t p.center z hphys).mp
      refine ⟨List.replicate (k+1) 9,hback,hterm,?_,hc⟩
      simp only [hext,Option.toList_none,List.append_nil]
    | some a =>
      have hy' : ys ++ [a] = (cap ++ List.replicate k 9) ++ [9] := by
        simpa only [hext,Option.toList_some,List.replicate_succ',
          List.append_assoc] using hout
      have hparts := List.append_inj' hy' (by rfl)
      have ha : a = 9 := by simpa using hparts.2
      have hy : ys = cap ++ List.replicate k 9 := hparts.1
      rw [hy] at hpath
      obtain ⟨front,back,s,hinput,hfront,hback⟩ :=
        path_split_output cap (List.replicate k 9) hpath
      have hphys :=
        nonempty_original_prefix_port b hb front cap s hfront hcap
      refine ⟨b,front,back,s,t,hb,path_length hfront,hfront,?_,hinput⟩
      apply (finished_nines_iff s back (k+1) t p.center z hphys).mp
      refine ⟨List.replicate k 9,hback,hterm,?_,hc⟩
      simpa only [hext,ha,Option.toList_some] using
        (List.replicate_succ' (n := k) (a := (9 : Nat))).symm
  · rintro ⟨b,front,back,s,t,hb,_hlen,hfront,htail,hinput⟩
    have hs := original_nine_tail_realization b hb front cap back s t
      (k+1) p.center z hcap hfront htail
    have hp := word_eta (w := p) hinput rfl
    exact hp.symm ▸ hs

theorem positive_nine_stock_parent_components
    (cap : List Nat) (hcap : cap ≠ []) (k : Nat)
    (z : Option Nat) (p : Word)
    (hr : Ready p)
    (he : stepWord p = ⟨cap ++ List.replicate (k+1) 9,z⟩) :
    ∃ (b : Nat) (front back : List Nat) (i j : Port) (e : Option Nat),
      b ≤ 1 ∧ front.length = cap.length ∧ p.pairs = front ++ back ∧
      PairPath (initial b) front cap (portState i) ∧
      NineWalk i back j ∧ (p.center,e,z) ∈ finishRows j ∧
      k+1 = back.length + e.toList.length ∧
      component i = component j ∧ component i < 6 := by
  rcases (positive_nine_stock_inverse_grammar cap hcap k z p).mp ⟨hr,he⟩ with
    ⟨b,front,back,s,t,hb,hlen,hfront,htail,hinput⟩
  rcases htail with ⟨i,j,e,hs,_ht,hwalk,hfinish,hcount⟩
  refine ⟨b,front,back,i,j,e,hb,hlen,hinput,?_,hwalk,hfinish,hcount,
    finished_nine_component p.center e z hwalk hfinish⟩
  simpa only [hs] using hfront

#print axioms positive_nine_stock_inverse_grammar
#print axioms positive_nine_stock_parent_components
end P196.OriginalCountObserver.PositiveNineStockInverse
