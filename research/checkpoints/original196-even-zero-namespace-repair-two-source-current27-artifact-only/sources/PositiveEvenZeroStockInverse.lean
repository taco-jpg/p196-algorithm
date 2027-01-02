import P196.OriginalCountObserver.EvenZeroStockInverse

/-!
The exact positive-padding extension of the even zero-stock inverse grammar.
At padding one, terminalExtra may consume the entire zero suffix; a genuine
center-ten predecessor must then be retained. The >=2 theorem is imported.
-/
namespace P196.OriginalCountObserver.PositiveEvenZeroStockInverse

open Lean Elab
open Lean.Elab.Command (modifyScope)
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalForwardImage
open P196.OriginalCountObserver.EvenZeroStockInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

use_inverse_stock st z0 z1 port PortShape zero_edge_mem path_nil path_cons
  path_length path_overflow path_end_shape path_append repeat_path
  path_split_output ready_pair_path word_eta

elab "use_even_zero_stock " ids:ident* : command => do
  for id in ids do
    let nm := Lean.mkPrivateNameCore
      `P196.OriginalCountObserver.EvenZeroStockInverse
      (`P196.OriginalCountObserver.EvenZeroStockInverse ++ id.getId)
    let _ ← Lean.getConstInfo nm
    modifyScope fun scope =>
      { scope with openDecls := OpenDecl.explicit id.getId nm :: scope.openDecls }

use_even_zero_stock even_zero_tail

def centerTenPort : State := ⟨1,0,1,0,true⟩

private theorem extra_zero_checked :
    ∀ g l h : Fin 2, ∀ d : Fin 10, ∀ v : Fin 19,
      Terminal (port g l h d) (some v.val) →
      terminalExtra (port g l h d) (some v.val) = some 0 →
      (port g l h d = z1 ∧ v.val = 0) ∨
      (port g l h d = centerTenPort ∧ v.val = 10) := by
  decide +kernel

private theorem extra_zero_cases (s : State) (c : Option Nat)
    (hs : PortShape s) (ht : Terminal s c)
    (hx : terminalExtra s c = some 0) :
    (s = z1 ∧ c = some 0) ∨
    (s = centerTenPort ∧ c = some 10) := by
  obtain ⟨g,l,h,d,rfl⟩ := hs
  cases c with
  | none => simp [terminalExtra] at hx
  | some v =>
    let v' : Fin 19 := ⟨v,by have hv : v ≤ 18 := ht.2.1; omega⟩
    rcases extra_zero_checked g l h d v' ht hx with ⟨hs,hv⟩ | ⟨hs,hv⟩
    · exact Or.inl ⟨hs,congrArg some hv⟩
    · exact Or.inr ⟨hs,congrArg some hv⟩

def PositiveEvenZeroGrammar (cap : List Nat) (k : Nat) (p : Word) : Prop :=
  ∃ front : List Nat, front.length = cap.length ∧
    ((PairPath (initial 0) front cap z0 ∧
        p = ⟨front ++ List.replicate (k+1) 0,none⟩) ∨
     (PairPath (initial 0) front cap n0 ∧
        p = ⟨front ++ List.replicate (k+1) 9,none⟩) ∨
     (PairPath (initial 1) front cap z1 ∧
        p = ⟨front ++ List.replicate k 0,some 0⟩) ∨
     (k = 0 ∧ PairPath (initial 1) front cap centerTenPort ∧
        p = ⟨front,some 10⟩))

private theorem single_zero_inverse_grammar
    (cap : List Nat) (hcap : 0 < cap.length) (p : Word) :
    (Ready p ∧ stepWord p = ⟨cap ++ [0],none⟩) ↔
      PositiveEvenZeroGrammar cap 0 p := by
  constructor
  · rintro ⟨hr,he⟩
    obtain ⟨b,ys,t,hb,hpath,ht,hstep⟩ := ready_pair_path p hr
    have hout := hstep.symm.trans he
    have hc := congrArg Word.center hout
    change terminalCenter t p.center = none at hc
    have hys := congrArg Word.pairs hout
    change ys ++ (terminalExtra t p.center).toList = cap ++ [0] at hys
    cases hextra : terminalExtra t p.center with
    | none =>
      simp only [hextra,Option.toList_none,List.append_nil] at hys
      rw [hys] at hpath
      obtain ⟨front,back,u,hpairs,hfront,hback⟩ :=
        path_split_output cap [0] hpath
      have hlen := path_length hfront
      have hne : front ≠ [] := by
        intro hz; simp only [hz,List.length_nil] at hlen; omega
      have hshape := path_end_shape hfront hb (by change 0 ≤ 1; decide) hne
      have hg := path_overflow hfront
      refine ⟨front,hlen,?_⟩
      rcases even_zero_tail 0 u t back p.center hshape hback ht hc
        (Or.inl hextra) with
        ⟨hu,hstock,ht0,hcenter⟩ | ⟨hu,hstock,ht0,hcenter⟩ | ⟨hu,hstock,ht0,hcenter⟩
      · have hb0 : b = 0 := by simpa only [initial,hu,z0,st] using hg
        exact Or.inl ⟨by simpa only [hb0,hu] using hfront,
          word_eta (hpairs.trans (congrArg (fun xs => front ++ xs) hstock)) hcenter⟩
      · have hb0 : b = 0 := by simpa only [initial,hu,n0,st] using hg
        exact Or.inr (Or.inl ⟨by simpa only [hb0,hu] using hfront,
          word_eta (hpairs.trans (congrArg (fun xs => front ++ xs) hstock)) hcenter⟩)
      · simp [ht0,hcenter,terminalExtra,z1,st] at hextra
    | some a =>
      simp only [hextra,Option.toList_some] at hys
      have hs := List.append_inj' hys (by rfl)
      have ha : a = 0 := (List.cons.inj hs.2).1
      have hx : terminalExtra t p.center = some 0 := by
        simpa only [ha] using hextra
      rw [hs.1] at hpath
      have hlen := path_length hpath
      have hne : p.pairs ≠ [] := by
        intro hz; simp only [hz,List.length_nil] at hlen; omega
      have hshape := path_end_shape hpath hb (by change 0 ≤ 1; decide) hne
      have hg := path_overflow hpath
      refine ⟨p.pairs,hlen,?_⟩
      rcases extra_zero_cases t p.center hshape ht hx with ⟨ht0,hcenter⟩ | ⟨ht0,hcenter⟩
      · have hb1 : b = 1 := by simpa only [initial,ht0,z1,st] using hg
        refine Or.inr (Or.inr (Or.inl ⟨?_,?_⟩))
        · simpa only [hb1,ht0] using hpath
        · simpa only [List.replicate_zero,List.append_nil] using
            (word_eta (w := p) rfl hcenter : p = ⟨p.pairs,some 0⟩)
      · have hb1 : b = 1 := by simpa only [initial,ht0,centerTenPort] using hg
        exact Or.inr (Or.inr (Or.inr ⟨rfl,
          by simpa only [hb1,ht0] using hpath,word_eta rfl hcenter⟩))
  · rintro ⟨front,_,hcases⟩
    rcases hcases with ⟨hp,rfl⟩ | ⟨hp,rfl⟩ | ⟨hp,rfl⟩ | ⟨_,hp,rfl⟩
    · have hs := pairPath_semantics 0 (by decide)
        (front ++ List.replicate 1 0) (cap ++ List.replicate 1 0)
        z0 none (path_append hp (repeat_path z0 0 0 (by decide) (by decide) 1))
        (by decide)
      change Ready (⟨front ++ [0],none⟩ : Word) ∧
        stepWord ⟨front ++ [0],none⟩ = ⟨(cap ++ [0]) ++ [],none⟩ at hs
      simpa only [List.replicate_succ,List.replicate_zero,List.append_nil] using hs
    · have hs := pairPath_semantics 0 (by decide)
        (front ++ List.replicate 1 9) (cap ++ List.replicate 1 0)
        n0 none (path_append hp (repeat_path n0 9 0 (by decide) (by decide) 1))
        (by decide)
      change Ready (⟨front ++ [9],none⟩ : Word) ∧
        stepWord ⟨front ++ [9],none⟩ = ⟨(cap ++ [0]) ++ [],none⟩ at hs
      simpa only [List.replicate_succ,List.replicate_zero,List.append_nil] using hs
    · have hs := pairPath_semantics 1 (by decide) front cap z1 (some 0) hp (by decide)
      change Ready (⟨front,some 0⟩ : Word) ∧
        stepWord ⟨front,some 0⟩ = ⟨cap ++ [0],none⟩ at hs
      simpa only [List.replicate_zero,List.append_nil] using hs
    · exact pairPath_semantics 1 (by decide) front cap centerTenPort (some 10) hp (by decide)

/-- Complete original grammar at every positive zero-stock length, including
the genuine terminal-only center-ten exception when the stock length is one. -/
theorem positive_even_zero_inverse_grammar
    (cap : List Nat) (hcap : 0 < cap.length) (k : Nat) (p : Word) :
    (Ready p ∧ stepWord p = ⟨cap ++ List.replicate (k+1) 0,none⟩) ↔
      PositiveEvenZeroGrammar cap k p := by
  cases k with
  | zero => exact single_zero_inverse_grammar cap hcap p
  | succ k =>
    have h := even_zero_inverse_grammar cap hcap k p
    simpa only [PositiveEvenZeroGrammar,EvenZeroInverseGrammar,
      show k+1 ≠ 0 from by omega,false_and,or_false] using h

theorem positive_even_zero_parent_normal_form
    (cap : List Nat) (hcap : 0 < cap.length) (k : Nat) (p : Word)
    (hr : Ready p)
    (he : stepWord p = ⟨cap ++ List.replicate (k+1) 0,none⟩) :
    ∃ front : List Nat, front.length = cap.length ∧
      (p = ⟨front ++ List.replicate (k+1) 0,none⟩ ∨
       p = ⟨front ++ List.replicate (k+1) 9,none⟩ ∨
       p = ⟨front ++ List.replicate k 0,some 0⟩ ∨
       (k = 0 ∧ p = ⟨front,some 10⟩)) := by
  obtain ⟨front,hlen,h⟩ := (positive_even_zero_inverse_grammar cap hcap k p).mp ⟨hr,he⟩
  refine ⟨front,hlen,?_⟩
  rcases h with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨hk,_,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨hk,h⟩))

theorem single_zero_center_ten_witness :
    Ready (⟨[9],some 10⟩ : Word) ∧
      stepWord ⟨[9],some 10⟩ = ⟨[10,0],none⟩ := by
  exact pairPath_semantics 1 (by decide) [9] [10] centerTenPort (some 10)
    (PairPath.cons (by decide : Transition (initial 1) 9 centerTenPort)
      (PairPath.nil centerTenPort)) (by decide)

#print axioms positive_even_zero_inverse_grammar
#print axioms positive_even_zero_parent_normal_form
#print axioms single_zero_center_ten_witness

end P196.OriginalCountObserver.PositiveEvenZeroStockInverse
