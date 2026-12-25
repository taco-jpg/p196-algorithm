import P196.N228ClosingPrefix17415.FourthThirteen

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem source_after_seven_nine_eight_joint (c d e f k : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hu : (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=7)
    (hv : (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=9)
    (hs : (f+(e+(d+c/10)/10)/10)%10+(e+(f+k)/10)%10=8) :
    (d=2 ∨ d=11) ∧ (e=7 ∨ e=16) ∧ (f=1 ∨ f=10) := by
  have hfk : (f+k)/10≤1 := by omega
  have hef : (e+(f+k)/10)/10≤1 := by omega
  have hde : (d+(e+(f+k)/10)/10)/10≤1 := by omega
  have hde_cases : (d+(e+(f+k)/10)/10)/10=0 ∨
      (d+(e+(f+k)/10)/10)/10=1 := by omega
  have hfk_cases : (f+k)/10=0 ∨ (f+k)/10=1 := by omega
  have hef_cases : (e+(f+k)/10)/10=0 ∨ (e+(f+k)/10)/10=1 := by omega
  have hd' : d=2 ∨ d=11 := by
    rcases hc with hc|hc <;> rcases hde_cases with hde|hde <;> subst c
    all_goals simp only [Nat.reduceDiv,hde,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hu
    all_goals omega
  rcases hc with hc|hc <;> rcases hd' with hd'|hd' <;>
    subst c <;> subst d
  all_goals rcases hfk_cases with hp|hp <;> rcases hef_cases with hq|hq
  all_goals have hq' := hq
  all_goals simp only [hp,Nat.add_zero] at hq'
  all_goals simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero,
    hp,hq'] at hu hv hs
  all_goals omega

private theorem even_six_formula (a b c d e f k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  by_cases hz : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hz]

/-- The three source restrictions hold jointly for the actual finite phase74 word. -/
theorem phase74_prefix6812798_source (P T : List Nat)
    (h : Accept closingEven P (6::8::12::7::9::8::T)) :
    ∃ a b c d e f F, P=a::b::c::d::e::f::F ∧
      (c=5 ∨ c=14) ∧ (d=2 ∨ d=11) ∧ (e=7 ∨ e=16) ∧ (f=1 ∨ f=10) := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (7::9::8::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::12::7::9::8::T) (by decide) h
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
        have hp := take_window_prefix closingEven [a,b,c,d,e,f] F
        have hw := h.2.2.1
        change frameWindow closingEven ([a,b,c,d,e,f]++F) =
          []++(6::8::12::7::9::8::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse 1) = [6,8,12,7,9,8] := by
          simpa [closingEven] using hp.symm
        have hform := even_six_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [7,9,8] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        obtain ⟨hd',he',hf'⟩ := source_after_seven_nine_eight_joint c d e f
          (exitCarry F.reverse 1) hc hd he hf hk
          hform.1.symm hform.2.1.symm hform.2.2.1.symm
        exact ⟨a,b,c,d,e,f,F,rfl,hc,hd',he',hf'⟩

#print axioms phase74_prefix6812798_source
end N228ClosingPrefix17415
