import P196.N228ClosingPrefix17416.FourthAlphabet
import P196.N228ClosingPrefix174.OddStrict

namespace N228ClosingPrefix17416
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem upper_twelve_source_checked :
    ∀ s : Fin 2, ∀ d e : Fin 19, ∀ k : Fin 2,
    let c : Nat := if s.val=0 then 5 else 14
    (d.val+c/10)%10+(c+(d.val+(e.val+k.val)/10)/10)%10=7 →
    (e.val+(d.val+c/10)/10)%10+(d.val+(e.val+k.val)/10)%10=12 →
      e.val=9 ∧ k.val=1 ∧ (d.val+c/10)/10=0 := by
  decide +kernel

private theorem upper_twelve_source (c d e k : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hk : k≤1)
    (hu : (d+c/10)%10+(c+(d+(e+k)/10)/10)%10=7)
    (hv : (e+(d+c/10)/10)%10+(d+(e+k)/10)%10=12) :
    e=9 ∧ k=1 ∧ (d+c/10)/10=0 := by
  rcases hc with rfl|rfl
  · exact upper_twelve_source_checked ⟨0,by decide⟩
      ⟨d,by omega⟩ ⟨e,by omega⟩ ⟨k,by omega⟩ hu hv
  · exact upper_twelve_source_checked ⟨1,by decide⟩
      ⟨d,by omega⟩ ⟨e,by omega⟩ ⟨k,by omega⟩ hu hv

private theorem strict_five_formula (a b c d e k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+k)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

private theorem strict_drop_five (a b c d e L B : Nat) (F : List Nat) :
    (window (a::b::c::d::e::F) 0 1 [L] [B] []).drop 5 =
      window F ((e+(d+(c+(b+a/10)/10)/10)/10)/10) 1 [L]
        [(e+exitCarry F.reverse 1)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

/-- The maximal actual middle coefficient12 with a high tail exit
would enter the already checked dual finite carry latch. -/
theorem phase74_prefix6812712_no_high_exit (P T : List Nat)
    (hT : exitCarry T.reverse 0=1)
    (h : Accept closingEven P (6::8::12::7::12::T)) : False := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (7::12::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::12::7::12::T) (by decide) h
  cases A with
  | nil => simp at hlen
  | cons d D =>
    cases D with
    | nil => simp at hlen
    | cons e F =>
      have ha : a≤18 := h.1 a (by simp)
      have hb : b≤18 := h.1 b (by simp)
      have hd : d≤18 := h.1 d (by simp)
      have he : e≤18 := h.1 e (by simp)
      have bF : bounded F := fun x hx => h.1 x (by simp [hx])
      have hk : exitCarry F.reverse 1≤1 := exit_bound _ 1 (by decide)
        (fun x hx => bF x (List.mem_reverse.mp hx))
      have hab : (b+a/10)/10≤1 := by omega
      have hlow : (c+(b+a/10)/10)/10=c/10 := by
        rcases hc with hc|hc <;> omega
      have hp := take_window_prefix closingEven [a,b,c,d,e] F
      have hw := h.2.2.1
      change frameWindow closingEven ([a,b,c,d,e]++F) =
        []++(6::8::12::7::12::T)++[2] at hw
      rw [hw] at hp
      have hp' : prefixFrame closingEven [a,b,c,d,e]
          (exitCarry F.reverse 1) = [6,8,12,7,12] := by
        simpa [closingEven] using hp.symm
      have hform := strict_five_formula a b c d e (exitCarry F.reverse 1)
      rw [hp',hlow] at hform
      change [7,12] =
        [(d+c/10)%10+(c+(d+(e+exitCarry F.reverse 1)/10)/10)%10,
         (e+(d+c/10)/10)%10+(d+(e+exitCarry F.reverse 1)/10)%10]
        at hform
      simp only [List.cons.injEq] at hform
      obtain ⟨he9,hk1,hd0⟩ := upper_twelve_source c d e
        (exitCarry F.reverse 1) hc hd he hk hform.1.symm hform.2.1.symm
      let L : Nat := if exitCarry (a::b::c::d::e::F) 0=0 then 0 else 1
      let B : Nat := if exitCarry (a::b::c::d::e::F).reverse 1=0 then 5 else 6
      have hwin : window (a::b::c::d::e::F) 0 1 [L] [B] [] =
          (6::8::12::7::12::T)++[2] := by
        have hw := h.2.2.1
        by_cases hl : exitCarry (a::b::c::d::e::F) 0=0 <;>
          by_cases hg : exitCarry (a::b::c::d::e::F).reverse 1=0
        all_goals simpa only [L,B,frameWindow,closingEven,hl,hg,
          if_pos,if_neg,List.nil_append] using hw
      have hdrop := congrArg (fun W : List Nat => W.drop 5) hwin
      change (window (a::b::c::d::e::F) 0 1 [L] [B] []).drop 5 =
        ((6::8::12::7::12::T)++[2]).drop 5 at hdrop
      rw [strict_drop_five] at hdrop
      simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
      rw [hlow,hd0,he9,hk1] at hdrop
      simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hdrop
      apply dual_nine_latch_impossible F L (by dsimp [L]; split <;> omega) bF hk1
      rw [hdrop]
      simpa [List.reverse_append,exit_append,exitCarry] using hT

theorem literal_closing_no_prefix174165 (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::16::5::T)) : False := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17416_cut Z (5::T) h75
  cases D with
  | nil => simp [exitCarry] at gD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=12 := by omega
    have hk : exitCarry E.reverse 0=1 := by omega
    subst e
    exact phase74_prefix6812712_no_high_exit P E hk h74

theorem first228_no_prefix174165 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,16,5]++T) : False := by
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
  have h75 : Accept closingOdd (Q (s+1)) (Q (76*k.val)) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz] using he1
  rw [hroot] at h75
  exact literal_closing_no_prefix174165 (Q s) (Q (s+1)) T h74 h75

theorem first228_prefix17416_sharp_fourth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,16]++T) :
    ∃ w U, T=w::U ∧ (w≤4 ∨ w=9) := by
  obtain ⟨w,U,hT,hw⟩ := first228_prefix17416_fourth Q h k T hroot
  refine ⟨w,U,hT,?_⟩
  by_cases h5 : w=5
  · exact False.elim (first228_no_prefix174165 Q h k U (by simpa [hT,h5] using hroot))
  · rcases hw with hw|hw
    · left
      omega
    · exact Or.inr hw

#print axioms phase74_prefix6812712_no_high_exit
#print axioms literal_closing_no_prefix174165
#print axioms first228_no_prefix174165
#print axioms first228_prefix17416_sharp_fourth
end N228ClosingPrefix17416
