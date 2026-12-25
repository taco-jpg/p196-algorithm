import P196.Boundaries.UniformCaps.NeutralNineLeftCharge.Data
import P196.Boundaries.UniformCaps.NeutralNineCap.Charge
import P196.Boundaries.Seam228.RootPrefix17413.Basic

/-! A compatible nonresetting neutral pair supplies the ORIGINAL First228
interface. The LEFT carry is its actual forward exit; the complete RIGHT
edge forces the complementary reverse carry. All228 rows and the final
227-to-zero edge remain independent. This is not a LEFT-only exclusion.
-/
namespace NeutralNineCompatiblePair

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Keep both complete collars. Their artificial output cells overlap only
inside the imported exact gluing theorem. -/
def joined (P R : Nat → List Nat) (t : Nat) : List Nat :=
  (P t++[9,9])++([9,9]++R t)

private theorem neutral_interfaces (P R : List Nat) (hi c : Nat)
    (hc : c≤1) (hR : exitCarry R.reverse hi=1-c) :
    exitCarry ([9,9]++R).reverse hi=1-c ∧
    (∃ D, digits ([9,9]++R) c=9*(1-c)::D) ∧
    (∃ E, (digits ([9,9]++R).reverse hi).reverse=9*c::E) ∧
    (∃ F, (digits (P++[9,9]).reverse (1-c)).reverse=F++[9*c]) := by
  have hc' : 1-c≤1 := by omega
  have hn := NeutralNineCap.nine_carry c hc
  have hn' := NeutralNineCap.nine_carry (1-c) hc'
  have hd : (9+c)%10=9*(1-c) := by
    have hs : c=0 ∨ c=1 := by omega
    rcases hs with rfl|rfl <;> omega
  have hd' : (9+(1-c))%10=9*c := by
    have hs : c=0 ∨ c=1 := by omega
    rcases hs with rfl|rfl <;> omega
  refine ⟨?_,?_,?_,?_⟩
  · simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exit_append,exitCarry,hR,hn']
  · refine ⟨(9+c)%10::digits R c,?_⟩
    simp only [List.cons_append,List.nil_append,digits,hn,hd]
  · refine ⟨9*c::(digits R.reverse hi).reverse,?_⟩
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits_append,exit_append,digits,exitCarry,
      hR,hn',hd',List.append_nil,List.cons_append]
  · refine ⟨(digits P.reverse (1-c)).reverse++[9*c],?_⟩
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits_append,digits,exitCarry,
      hn',hd',List.append_nil,List.append_assoc,List.cons_append]

/-- One complete pair gives the exact original frame edge. The nonempty
RIGHT source and target supply the accepted opposition theorem; the
LEFT source width and all cap contents remain arbitrary. -/
theorem collar_accept (t : Nat) (P R P' R' : List Nat)
    (hRn : R≠[]) (hR'n : R'≠[])
    (hL : Accept (leftFrameAt t (leftCarry P t))
      (P++[9,9]) (P'++[9,9]))
    (hR : Accept
      (N76UniformCapGluing.rightFrame (tableFrame (t%76))
        (leftCarry P t) (9*leftCarry P t) 9)
      ([9,9]++R) ([9,9]++R')) :
    Accept (tableFrame (t%76))
      ((P++[9,9])++([9,9]++R))
      ((P'++[9,9])++([9,9]++R')) := by
  have hf := N76UniformCapGluing.table_shape (t%76)
    (Nat.mod_lt _ (by decide))
  have hc : leftCarry P t≤1 :=
    exit_bound (P++[9,9]) (tableFrame (t%76)).lowIn hf.lowIn hL.1
  have hop := NeutralNineCap.accepted_neutral_opposition
    (tableFrame (t%76)) (leftCarry P t) R R' hf hc hRn hR'n hR
  have hrev : exitCarry R.reverse (tableFrame (t%76)).highIn=1-leftCarry P t := by
    omega
  obtain ⟨hB,hDR,hHR,hHL⟩ :=
    neutral_interfaces P R (tableFrame (t%76)).highIn (leftCarry P t) hc hrev
  exact PeriodicCapGluing.accept_join (tableFrame (t%76))
    (P++[9,9]) ([9,9]++R) (P'++[9,9]) ([9,9]++R')
    (leftCarry P t) (1-leftCarry P t)
    (9*(1-leftCarry P t)) (9*leftCarry P t) (9*leftCarry P t) 9 9
    hf.highLeft hf.highRight hf.highSum hf.targetSum
    rfl hB hDR hHR hHL ⟨9::R',rfl⟩ hL hR

/-- Actual same-carry compatibility is sufficient for the original
First228 interface. No resetting-tile premise, fixed carry schedule,
equal-root assumption or inferred periodic extension is used. -/
theorem first228_of_compatible_caps (P R : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (hRn : ∀ t, t<228 → R t≠[]) :
    N228Construction.First228 (joined P R) := by
  apply (literal_first228_iff_original (joined P R)).mp
  intro t ht
  have hn : (t+1)%228<228 := Nat.mod_lt _ (by decide)
  have he := collar_accept t (P t) (R t) (P ((t+1)%228)) (R ((t+1)%228))
    (hRn t ht) (hRn ((t+1)%228) hn) (hL t ht) (hR t ht).2
  simpa only [joined,Nat.mod_eq_of_lt ht] using he

/-- The accepted original whole-prefix theorem applies to a compatible
pair at each independent root0,76,152. This does NOT exclude the same
prefix from an isolated LEFT cap. -/
theorem compatible_caps_no_prefix17413 (P R : Nat → List Nat)
    (hL : LeftCaps228 P)
    (hR : NeutralNineCap.ReturningNeutralRightCap
      (fun t => leftCarry (P t) t) R)
    (hRn : ∀ t, t<228 → R t≠[])
    (k : Fin 3) (T : List Nat) :
    P (76*k.val)≠[17,4,13]++T := by
  intro hp
  have hj : joined P R (76*k.val) =
      [17,4,13]++((T++[9,9])++([9,9]++R (76*k.val))) := by
    simp only [joined,hp,List.append_assoc]
  exact N228RootPrefix17413.first228_no_prefix17413 (joined P R)
    (first228_of_compatible_caps P R hL hR hRn) k
    ((T++[9,9])++([9,9]++R (76*k.val))) hj

/-- A LEFT stream with this prefix has no positive-width compatible
RIGHT stream under that SAME actual carry sequence. It may still be a
valid isolated LEFT stream. -/
theorem no_compatible_right_of_prefix17413 (P : Nat → List Nat)
    (hL : LeftCaps228 P) (k : Fin 3) (T : List Nat)
    (hp : P (76*k.val)=[17,4,13]++T) :
    ¬ ∃ R : Nat → List Nat,
      NeutralNineCap.ReturningNeutralRightCap (fun t => leftCarry (P t) t) R ∧
      (∀ t, t<228 → R t≠[]) := by
  rintro ⟨R,hR,hRn⟩
  exact compatible_caps_no_prefix17413 P R hL hR hRn k T hp

#print axioms collar_accept
#print axioms first228_of_compatible_caps
#print axioms compatible_caps_no_prefix17413
#print axioms no_compatible_right_of_prefix17413
end NeutralNineCompatiblePair
