import P196.NeutralNineCap.SpatialSplice
import P196.Agent117P2641.Agent124CodeCert
import P196.FoldedDFAMonitor.FinitePrefixCertificate.Core

/-! A finite width reduction for the original complete neutral RIGHT return.
The actual prescribed carry stream C, all 228 rows and the closing edge remain
unchanged. This theorem does not supply an accepted cap or an orbit entry. -/
namespace NeutralNineCap.SpatialWidthBound

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.SpatialSplice
open SevenColumn.Certificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem headD_lt (X : List Nat) (b : Nat) (hb : 0<b)
    (hX : ∀ x ∈ X, x<b) : X.headD 0<b := by
  cases X with
  | nil => exact hb
  | cons a T => exact hX a (by simp)

private theorem digits_member_lt (X : List Nat) (c x : Nat)
    (hx : x ∈ digits X c) : x<10 := by
  induction X generalizing c with
  | nil => simp [digits] at hx
  | cons a T ih =>
      simp only [digits,List.mem_cons] at hx
      rcases hx with he | hm
      · subst x
        exact Nat.mod_lt _ (by decide)
      · exact ih ((a+c)/10) hm

private theorem bounded_take (X : List Nat) (j : Nat)
    (hX : bounded X) : bounded (X.take j) := by
  intro x hx
  exact hX x (List.mem_of_mem_take hx)

private theorem bounded_drop (X : List Nat) (j : Nat)
    (hX : bounded X) : bounded (X.drop j) := by
  intro x hx
  exact hX x (List.mem_of_mem_drop hx)

private theorem bounded_reverse (X : List Nat) (hX : bounded X) :
    bounded X.reverse := by
  intro x hx
  exact hX x (List.mem_reverse.mp hx)

/-- Every actual cut port has seven coefficients below19. No cut-position
or fixed-carry hypothesis is needed for this bound. -/
theorem portAt_word_bounded (f : CapFrame) (X Z : List Nat) (j : Nat)
    (hl : f.lowIn≤1) (hh : f.highIn≤1)
    (hX : bounded X) (hZ : bounded Z) :
    ∀ x ∈ (portAt f X Z j).word, x<19 := by
  have hlc : exitCarry (X.take j) f.lowIn≤1 :=
    exit_bound _ _ hl (bounded_take X j hX)
  have hhc : exitCarry (X.drop j).reverse f.highIn≤1 :=
    exit_bound _ _ hh (bounded_reverse _ (bounded_drop X j hX))
  have hd0 : (digits (X.drop j) (exitCarry (X.take j) f.lowIn)).headD 0<10 :=
    headD_lt _ 10 (by decide) (digits_member_lt _ _)
  have hd1 : (digits (X.drop j).reverse f.highIn).reverse.headD 0<10 := by
    apply headD_lt _ 10 (by decide)
    intro x hx
    exact digits_member_lt _ _ x (List.mem_reverse.mp hx)
  have hd2 : (digits (X.take j).reverse
      (exitCarry (X.drop j).reverse f.highIn)).headD 0<10 :=
    headD_lt _ 10 (by decide) (digits_member_lt _ _)
  have hz0 : (Z.drop j).headD 0<19 := by
    apply headD_lt _ 19 (by decide)
    intro x hx
    have hx18 := bounded_drop Z j hZ x hx
    omega
  have hz1 : (Z.take j).reverse.headD 0<19 := by
    apply headD_lt _ 19 (by decide)
    intro x hx
    have hx18 := bounded_reverse _ (bounded_take Z j hZ) x hx
    omega
  intro x hx
  simp only [portAt,makePort,CutPort.word,List.mem_cons,List.not_mem_nil,
    or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem capPort_word_bounded (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (i t : Nat) (ht : t<228) :
    ∀ x ∈ (capPort C Q i t).word, x<19 := by
  obtain ⟨hc,ha⟩ := h t ht
  have hn : (t+1)%228<228 := Nat.mod_lt _ (by decide)
  have hz := (h ((t+1)%228) hn).2.1
  have hf := table_shape (t%76) (Nat.mod_lt _ (by decide))
  exact portAt_word_bounded (edgeFrame C t) ([9,9]++Q t)
    ([9,9]++Q ((t+1)%228)) (i+2) hc hf.highIn ha.1 hz

private def component (s : CutPort) (r : Nat) : Nat :=
  (s.word.drop r).headD 0

private theorem component_bounded (s : CutPort)
    (hs : ∀ x ∈ s.word, x<19) (r : Nat) : component s r<19 := by
  apply headD_lt _ 19 (by decide)
  intro x hx
  exact hs x (List.mem_of_mem_drop hx)

private theorem component_ext (s u : CutPort)
    (h : ∀ r, r<7 → component s r=component u r) : s=u := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  cases s
  cases u
  simp_all [component,CutPort.word]

/-- Seven actual components for each independently indexed phase. -/
def cutWord (C : Nat → Nat) (Q : Nat → List Nat) (i : Nat) : List Nat :=
  List.ofFn (fun k : Fin (7*228) =>
    component (capPort C Q i (k.val/7)) (k.val%7))

theorem cutWord_length (C : Nat → Nat) (Q : Nat → List Nat) (i : Nat) :
    (cutWord C Q i).length=7*228 := by
  simp only [cutWord,List.length_ofFn]

theorem cutWord_bounded (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (i : Nat) :
    ∀ x ∈ cutWord C Q i, x<19 := by
  intro x hx
  obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hx
  have hk := k.isLt
  exact component_bounded _ (capPort_word_bounded C Q h i (k.val/7)
    (by omega)) (k.val%7)

private theorem cutWord_entry (C : Nat → Nat) (Q : Nat → List Nat)
    (i t r : Nat) (ht : t<228) (hr : r<7) :
    (cutWord C Q i)[7*t+r]?=some (component (capPort C Q i t) r) := by
  have hk : 7*t+r<7*228 := by omega
  have hd : (7*t+r)/7=t := by omega
  have hm : (7*t+r)%7=r := by omega
  simp [cutWord,List.getElem?_ofFn,hk,hd,hm]

theorem cutWord_injective (C : Nat → Nat) (Q : Nat → List Nat) (i j : Nat)
    (he : cutWord C Q i=cutWord C Q j) :
    ∀ t, t<228 → capPort C Q i t=capPort C Q j t := by
  intro t ht
  apply component_ext
  intro r hr
  have he' := congrArg (fun X : List Nat => X[7*t+r]?) he
  rw [cutWord_entry C Q i t r ht hr,cutWord_entry C Q j t r ht hr] at he'
  exact Option.some.inj he'

/-- The existing sentinel base19 code occupies exactly one fixed-length
interval. Its encoding and decoder are reused, rather than redefined. -/
private theorem foldl_codeStep_interval (X : List Nat)
    (hX : ∀ x ∈ X, x<19) (a : Nat) :
    a*19^X.length≤X.foldl Agent124.CodeCert.codeStep a ∧
    X.foldl Agent124.CodeCert.codeStep a<(a+1)*19^X.length := by
  induction X generalizing a with
  | nil => simp
  | cons d T ih =>
      have hd : d<19 := hX d (by simp)
      have hT : ∀ x ∈ T, x<19 := by
        intro x hx
        exact hX x (by simp [hx])
      obtain ⟨hlo,hhi⟩ := ih hT (19*a+d)
      simp only [List.foldl_cons,Agent124.CodeCert.codeStep,List.length_cons]
      constructor
      · calc
          a*19^(T.length+1)=(19*a)*19^T.length := by
            simp only [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
          _≤(19*a+d)*19^T.length := Nat.mul_le_mul_right _ (by omega)
          _≤T.foldl Agent124.CodeCert.codeStep (19*a+d) := hlo
      · calc
          T.foldl Agent124.CodeCert.codeStep (19*a+d)<
              (19*a+d+1)*19^T.length := hhi
          _≤(19*(a+1))*19^T.length := Nat.mul_le_mul_right _ (by omega)
          _=(a+1)*19^(T.length+1) := by
            simp only [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

def stateBound : Nat := 19^(7*228)

def cutCode (C : Nat → Nat) (Q : Nat → List Nat) (i : Nat) : Nat :=
  wordCode (cutWord C Q i)-stateBound

private theorem cutWord_code_interval (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (i : Nat) :
    stateBound≤wordCode (cutWord C Q i) ∧
    wordCode (cutWord C Q i)<2*stateBound := by
  have hi := foldl_codeStep_interval (cutWord C Q i)
    (cutWord_bounded C Q h i) 1
  simpa only [cutWord_length,Nat.one_mul,Nat.reduceAdd,
    ← Agent124.CodeCert.wordCode_eq,stateBound] using hi

theorem cutCode_lt (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (i : Nat) :
    cutCode C Q i<stateBound := by
  obtain ⟨hl,hh⟩ := cutWord_code_interval C Q h i
  unfold cutCode
  omega

theorem cutCode_injective (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (i j : Nat)
    (he : cutCode C Q i=cutCode C Q j) :
    ∀ t, t<228 → capPort C Q i t=capPort C Q j t := by
  have hi := (cutWord_code_interval C Q h i).1
  have hj := (cutWord_code_interval C Q h j).1
  have hcode : wordCode (cutWord C Q i)=wordCode (cutWord C Q j) := by
    unfold cutCode at he
    omega
  have hwi := Agent124.CodeCert.decodeF_wordCode (7*228) (cutWord C Q i)
    (cutWord_length C Q i) (cutWord_bounded C Q h i) (7*228) (by omega) []
  have hwj := Agent124.CodeCert.decodeF_wordCode (7*228) (cutWord C Q j)
    (cutWord_length C Q j) (cutWord_bounded C Q h j) (7*228) (by omega) []
  have hd := congrArg (fun n => Agent124.CodeCert.decodeF (7*228) n []) hcode
  rw [hwi,hwj] at hd
  simp only [List.append_nil] at hd
  exact cutWord_injective C Q i j hd

/-- The existing finite pigeonhole theorem supplies two actual interior cuts
with all228 cut states equal when the root width exceeds stateBound. -/
theorem repeated_cut (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (hw : stateBound<(Q 0).length) :
    ∃ i j, i<j ∧ j<(Q 0).length ∧
      ∀ t, t<228 → capPort C Q i t=capPort C Q j t := by
  classical
  by_contra hn
  let f : Fin (Q 0).length → Fin stateBound :=
    fun i => ⟨cutCode C Q i.val,cutCode_lt C Q h i.val⟩
  have hf : ∀ i j, f i=f j → i=j := by
    intro i j hij
    apply Fin.ext
    have he : cutCode C Q i.val=cutCode C Q j.val := congrArg Fin.val hij
    have hp := cutCode_injective C Q h i.val j.val he
    by_contra hne
    by_cases hlt : i.val<j.val
    · exact hn ⟨i.val,j.val,hlt,j.isLt,hp⟩
    · have hgt : j.val<i.val := by omega
      exact hn ⟨j.val,i.val,hgt,i.isLt,fun t ht => (hp t ht).symm⟩
  have hl := Agent104.DFASafety.FinitePrefixCertificate.fin_injective_le
    (Q 0).length stateBound f hf
  omega

/-- A complete cap wider than the finite cut-state alphabet has a strictly
shorter complete cap with exactly the same actual carry stream. -/
theorem shorter_return_of_large_width (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (hw : stateBound<(Q 0).length) :
    ∃ P, ReturningNeutralRightCap C P ∧ (P 0).length<(Q 0).length := by
  obtain ⟨i,j,hij,hj,hm⟩ := repeated_cut C Q h hw
  exact ⟨cutCap Q i j,returning_neutral_splice C Q h i j hij hj hm,
    cutCap_shorter Q i j hij hj⟩

private theorem bounded_representative_aux (C : Nat → Nat) (w : Nat) :
    ∀ Q : Nat → List Nat, ReturningNeutralRightCap C Q →
      (Q 0).length=w →
      ∃ P, ReturningNeutralRightCap C P ∧ (P 0).length≤stateBound := by
  refine Nat.strongRecOn w ?_
  intro w ih Q h hw
  by_cases hb : w≤stateBound
  · exact ⟨Q,h,by omega⟩
  · obtain ⟨P,hP,hlt⟩ := shorter_return_of_large_width C Q h (by omega)
    exact ih (P 0).length (by omega) P hP rfl

/-- Any actual complete neutral RIGHT return has a representative of width
at most19^(7*228), for the SAME prescribed C and all original physical edges. -/
theorem bounded_returning_representative (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) :
    ∃ P, ReturningNeutralRightCap C P ∧ (P 0).length≤stateBound := by
  exact bounded_representative_aux C (Q 0).length Q h rfl

/-- This finite-width reduction is an existence equivalence, not a witness. -/
theorem returning_exists_iff_bounded (C : Nat → Nat) :
    (∃ Q, ReturningNeutralRightCap C Q) ↔
      ∃ Q, ReturningNeutralRightCap C Q ∧ (Q 0).length≤stateBound := by
  constructor
  · rintro ⟨Q,hQ⟩
    exact bounded_returning_representative C Q hQ
  · rintro ⟨Q,hQ,_⟩
    exact ⟨Q,hQ⟩

#print axioms portAt_word_bounded
#print axioms cutCode_lt
#print axioms cutCode_injective
#print axioms shorter_return_of_large_width
#print axioms bounded_returning_representative
#print axioms returning_exists_iff_bounded

end NeutralNineCap.SpatialWidthBound
