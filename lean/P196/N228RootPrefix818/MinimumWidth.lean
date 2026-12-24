import P196.N228ClosingPrefix844.Scalars
import P196.N228ClosingPrefix.Core
import P196.N76LiteralBridge.PeriodicAdapter

namespace N228RootPrefix818
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix844.Finite
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem third_nine_checked : ∀ s z : Fin 2, ∀ d : Fin 19, ∀ k : Fin 2,
    (d.val+(B z+A s/10)/10)%10+(B z+(d.val+k.val)/10)%10=9 →
    d.val=6 ∨ d.val=15 := by
  decide +kernel

private theorem three_formula (a b d k : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (hk : k≤1) :
    prefixFrame closingEven [a,b,d] k =
      [a%10+(5+(a+(b+(d+k)/10)/10)/10),
       (b+a/10)%10+(a+(b+(d+k)/10)/10)%10,
       (d+(b+a/10)/10)%10+(b+(d+k)/10)%10] := by
  have h1 : (d+k)/10≤1 := by omega
  have h2 : (b+(d+k)/10)/10≤1 := by omega
  have h3 : (a+(b+(d+k)/10)/10)/10≤1 := by omega
  have ht : (a+(b+(d+k)/10)/10)/10=0 ∨ (a+(b+(d+k)/10)/10)/10=1 := by omega
  rcases ht with hz | hz <;> simp [prefixFrame,closingEven,digits,exitCarry,hz]

theorem prefix649_preimage (a b d k : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (hk : k≤1)
    (hp : prefixFrame closingEven [a,b,d] k = [6,4,9]) :
    d=6 ∨ d=15 := by
  have h1 : (d+k)/10≤1 := by omega
  have h2 : (b+(d+k)/10)/10≤1 := by omega
  rw [three_formula a b d k ha hb hd hk] at hp
  simp only [List.cons.injEq] at hp
  have haa : a=1 ∨ a=10 := head_checked ⟨a,by omega⟩ ⟨(b+(d+k)/10)/10,by omega⟩ hp.1
  rcases haa with rfl | rfl
  · have hbb : b=3 ∨ b=12 := second_checked ⟨0,by decide⟩ ⟨b,by omega⟩
      ⟨(d+k)/10,by omega⟩ hp.2.1
    rcases hbb with rfl | rfl
    · exact third_nine_checked ⟨0,by decide⟩ ⟨0,by decide⟩
        ⟨d,by omega⟩ ⟨k,by omega⟩ hp.2.2.1
    · exact third_nine_checked ⟨0,by decide⟩ ⟨1,by decide⟩
        ⟨d,by omega⟩ ⟨k,by omega⟩ hp.2.2.1
  · have hbb : b=3 ∨ b=12 := second_checked ⟨1,by decide⟩ ⟨b,by omega⟩
      ⟨(d+k)/10,by omega⟩ hp.2.1
    rcases hbb with rfl | rfl
    · exact third_nine_checked ⟨1,by decide⟩ ⟨0,by decide⟩
        ⟨d,by omega⟩ ⟨k,by omega⟩ hp.2.2.1
    · exact third_nine_checked ⟨1,by decide⟩ ⟨1,by decide⟩
        ⟨d,by omega⟩ ⟨k,by omega⟩ hp.2.2.1

theorem phase74_prefix649_structure (P T : List Nat)
    (h : Accept closingEven P (6::4::9::T)) :
    ∃ a b d A, P=a::b::d::A ∧ (d=6 ∨ d=15) := by
  have hlen := accepted_length closingEven P (6::4::9::T) (by decide) h
  cases P with
  | nil => simp at hlen
  | cons a P =>
    cases P with
    | nil => simp at hlen
    | cons b P =>
      cases P with
      | nil => simp at hlen
      | cons d A =>
        have ha := h.1 a (by simp)
        have hb := h.1 b (by simp)
        have hd := h.1 d (by simp)
        have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
          (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
        have hp := take_window_prefix closingEven [a,b,d] A
        have hw := h.2.2.1
        change frameWindow closingEven ([a,b,d]++A) = []++(6::4::9::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,d] (exitCarry A.reverse 1) = [6,4,9] := by
          simpa [closingEven] using hp.symm
        exact ⟨a,b,d,A,rfl,prefix649_preimage a b d _ ha hb hd hk hp'⟩

private theorem three_cell_border (a b d : Nat)
    (hl : (d+(b+a/10)/10)/10≤1) :
    (frameWindow closingEven [a,b,d]).getLastD 0 =
      (d+(b+a/10)/10)/10+(d+1)%10 := by
  have hcases : (d+(b+a/10)/10)/10=0 ∨
      (d+(b+a/10)/10)/10=1 := by omega
  rcases hcases with hl0|hl1 <;>
    by_cases hg : (a+(b+(d+1)/10)/10)/10=0
  all_goals simp [frameWindow,window,closingEven,digits,exitCarry, *]

/-- The actual right border rules out this complete three-cell middle word. -/
theorem phase74_not_three649 (P : List Nat)
    (h : Accept closingEven P [6,4,9]) : False := by
  obtain ⟨a,b,d,D,rfl,hpre⟩ := phase74_prefix649_structure P [] h
  have hlen := accepted_length closingEven (a::b::d::D) [6,4,9] (by decide) h
  have hD : D=[] := by
    have hn : D.length=0 := by simpa using hlen.symm
    exact List.length_eq_zero.mp hn
  subst D
  have ha : a≤18 := h.1 a (by simp)
  have hb : b≤18 := h.1 b (by simp)
  have hlo := exit_bound [a,b,d] 0 (by decide) h.1
  change (d+(b+a/10)/10)/10≤1 at hlo
  have hw := h.2.2.1
  change frameWindow closingEven [a,b,d]=[6,4,9,2] at hw
  have hr := congrArg (fun L : List Nat => L.getLastD 0) hw
  dsimp only at hr
  rw [three_cell_border a b d hlo] at hr
  change (d+(b+a/10)/10)/10+(d+1)%10=2 at hr
  have hab : (b+a/10)/10≤1 := by omega
  rcases hpre with hpre|hpre <;> omega

/-- The same two actual incoming words supply the fourth physical cell.
No freely chosen suffix carry or independent width assumption is added. -/
theorem literal_closing_prefix818_minimum_width (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (8::18::T)) :
    4≤(8::18::T).length := by
  have hlen := accepted_length closingOdd Z (8::18::T) (by decide) h75
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (8::18::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun y hy => b y (by simp [hy])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=4 := by omega
    have hg : exitCarry A.reverse 0=0 := by omega
    subst a
    have wt : 18::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wt
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun y hy => bA y (by simp [hy])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=9 := by omega
      subst c
      cases C with
      | nil => exact False.elim (phase74_not_three649 P h74)
      | cons d D =>
        simp only [List.length_cons] at hlen ⊢
        omega

theorem first228_prefix818_minimum_width (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[8,18]++T) :
    4≤(Q (76*k.val)).length := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept closingOdd (Q (s+1)) (8::18::T) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz,hroot] using he1
  have hw := literal_closing_prefix818_minimum_width (Q s) (Q (s+1)) T h74 h75
  simpa only [hroot,List.cons_append,List.nil_append] using hw

#print axioms phase74_prefix649_structure
#print axioms phase74_not_three649
#print axioms literal_closing_prefix818_minimum_width
#print axioms first228_prefix818_minimum_width
end N228RootPrefix818

