import P196.N228ClosingPrefix17415.FourthFive
import P196.N228ClosingPrefix174.OddStrict

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem source_after_seven_two_ten_checked :
    ∀ i : Fin 2, ∀ d e f : Fin 19, ∀ k : Fin 2,
      let c := if i.val=0 then 5 else 14
      let u := (d.val+c/10)%10+
        (c+(d.val+(e.val+(f.val+k.val)/10)/10)/10)%10
      let v := (e.val+(d.val+c/10)/10)%10+
        (d.val+(e.val+(f.val+k.val)/10)/10)%10
      let s := (f.val+(e.val+(d.val+c/10)/10)/10)%10+
        (e.val+(f.val+k.val)/10)%10
      u=7 → v=2 → s=10 → f.val=9 ∧ k.val=1 := by
  decide +kernel

private theorem source_after_seven_two_ten (c d e f k : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hu : (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=7)
    (hv : (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=2)
    (hs : (f+(e+(d+c/10)/10)/10)%10+(e+(f+k)/10)%10=10) :
    f=9 ∧ k=1 := by
  rcases hc with rfl|rfl
  · exact source_after_seven_two_ten_checked ⟨0,by decide⟩
      ⟨d,by omega⟩ ⟨e,by omega⟩ ⟨f,by omega⟩ ⟨k,by omega⟩ hu hv hs
  · exact source_after_seven_two_ten_checked ⟨1,by decide⟩
      ⟨d,by omega⟩ ⟨e,by omega⟩ ⟨f,by omega⟩ ⟨k,by omega⟩ hu hv hs


private theorem even_six_formula (a b c d e f k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

private theorem even_drop_six (a b c d e f L B : Nat) (F : List Nat) :
    (window (a::b::c::d::e::f::F) 0 1 [L] [B] []).drop 6 =
      window F ((f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10) 1 [L]
        [(f+exitCarry F.reverse 1)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

/-- The actual finite tail after6,8,12,7,2,10 cannot have reverse exit1.
This reuses the published dual_nine_latch_impossible, with the same
source tail and its actual finite boundary, rather than a new latch. -/
theorem phase74_prefix68127210_no_high_exit (P T : List Nat)
    (hT : exitCarry T.reverse 0=1)
    (h : Accept closingEven P (6::8::12::7::2::10::T)) : False := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (7::2::10::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::12::7::2::10::T) (by decide) h
  cases A with
  | nil => simp at hlen
  | cons d D =>
    cases D with
    | nil => simp at hlen
    | cons e E =>
      cases E with
      | nil => simp at hlen
      | cons f F =>
        have ha : a≤18 := h.1 a (by simp)
        have hb : b≤18 := h.1 b (by simp)
        have hd : d≤18 := h.1 d (by simp)
        have he : e≤18 := h.1 e (by simp)
        have hf : f≤18 := h.1 f (by simp)
        have hk : exitCarry F.reverse 1≤1 := exit_bound _ 1 (by decide)
          (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
        have hab : (b+a/10)/10≤1 := by omega
        have hlow : (c+(b+a/10)/10)/10=c/10 := by
          rcases hc with hc|hc <;> omega
        have hld : (d+c/10)/10≤1 := by
          rcases hc with hc|hc <;> omega
        have hp := take_window_prefix closingEven [a,b,c,d,e,f] F
        have hw := h.2.2.1
        change frameWindow closingEven ([a,b,c,d,e,f]++F) =
          []++(6::8::12::7::2::10::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse 1) = [6,8,12,7,2,10] := by
          simpa [closingEven] using hp.symm
        have hform := even_six_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [7,2,10] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        obtain ⟨hf9,hk1⟩ := source_after_seven_two_ten c d e f
          (exitCarry F.reverse 1) hc hd he hf hk hform.1.symm
          hform.2.1.symm hform.2.2.1.symm
        have hle : (e+(d+c/10)/10)/10≤1 := by omega
        have hecarry : (e+(d+c/10)/10)/10=0 := by
          have hs := hform.2.2.1.symm
          rw [hf9,hk1] at hs
          simp only [Nat.reduceAdd,Nat.reduceDiv] at hs
          have hm : (e+1)%10<10 := Nat.mod_lt _ (by decide)
          omega
        let L : Nat := if exitCarry (a::b::c::d::e::f::F) 0=0 then 0 else 1
        let B : Nat := if exitCarry (a::b::c::d::e::f::F).reverse 1=0 then 5 else 6
        have hwin : window (a::b::c::d::e::f::F) 0 1 [L] [B] [] =
            (6::8::12::7::2::10::T)++[2] := by
          have hw := h.2.2.1
          by_cases hl : exitCarry (a::b::c::d::e::f::F) 0=0 <;>
            by_cases hg : exitCarry (a::b::c::d::e::f::F).reverse 1=0
          all_goals simpa only [L,B,frameWindow,closingEven,hl,hg,
            if_pos,if_neg,List.nil_append] using hw
        have hdrop := congrArg (fun W : List Nat => W.drop 6) hwin
        change (window (a::b::c::d::e::f::F) 0 1 [L] [B] []).drop 6 =
          ((6::8::12::7::2::10::T)++[2]).drop 6 at hdrop
        rw [even_drop_six] at hdrop
        simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
        rw [hlow,hecarry,hf9,hk1] at hdrop
        simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hdrop
        apply dual_nine_latch_impossible F L (by dsimp [L]; split <;> omega)
          (fun x hx => h.1 x (by simp [hx])) hk1
        rw [hdrop]
        simpa [List.reverse_append,exit_append,exitCarry] using hT

/-- The two actual closing edges exclude every finite root with prefix17,4,15,5,1. -/
theorem literal_closing_no_prefix1741551 (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::15::5::1::T)) : False := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17415_cut Z (5::1::T) h75
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=2 := by omega
    have hgE : exitCarry E.reverse 0=1 := by omega
    subst e
    have wE : 1::T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wD.2
    cases E with
    | nil => simp [exitCarry] at hgE
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      have hf_upper := phase74_prefix681272_next_upper P F f h74
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      have hf : f=10 := by omega
      have hgF : exitCarry F.reverse 0=1 := by omega
      subst f
      exact phase74_prefix68127210_no_high_exit P F hgF h74

theorem first228_no_prefix1741551 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,15,5,1]++T) : False := by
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
  exact literal_closing_no_prefix1741551 (Q s) (Q (s+1)) T h74 h75

#print axioms phase74_prefix68127210_no_high_exit
#print axioms literal_closing_no_prefix1741551
#print axioms first228_no_prefix1741551
end N228ClosingPrefix17415
