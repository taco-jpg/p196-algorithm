import P196.N228ClosingPrefix173SixthSix.Checks

namespace N228ClosingPrefix173SixthSix
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix173 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem seven_formula (a b c d e f g k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f,g] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+(g+k)/10)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+(g+k)/10)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+(g+k)/10)/10)%10,
       (g+(f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10)%10+
          (f+(g+k)/10)%10] := by
  by_cases hg :
    (a+(b+(c+(d+(e+(f+(g+k)/10)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

/-- Both adjacent middle cells come from one physical seven-cell source window. -/
theorem phase74_seven_cell_middle_preimage (P T : List Nat) (v s t : Nat)
    (h : Accept closingEven P (6::8::11::12::v::s::t::T)) :
    ∃ e l f g k, e≤18 ∧ l≤1 ∧ f≤18 ∧ g≤18 ∧ k≤1 ∧
      ((v=9 → e=1 ∨ e=10) ∧ (v=10 → e=2 ∨ e=11) ∧
       (v=14 → e=6 ∨ e=15) ∧ (v=15 → e=7 ∨ e=16)) ∧
      s=(f+(e+l)/10)%10+(e+(f+(g+k)/10)/10)%10 ∧
      t=(g+(f+(e+l)/10)/10)%10+(f+(g+k)/10)%10 := by
  obtain ⟨a,b,c,A,rfl,hc⟩ :=
    phase74_prefix6811_source P (12::v::s::t::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::11::12::v::s::t::T) (by decide) h
  cases A with
  | nil => simp at hlen
  | cons d D =>
    cases D with
    | nil => simp at hlen
    | cons e E =>
      cases E with
      | nil => simp at hlen
      | cons f F =>
        cases F with
        | nil => simp at hlen
        | cons g G =>
          have ha : a≤18 := h.1 a (by simp)
          have hb : b≤18 := h.1 b (by simp)
          have hd : d≤18 := h.1 d (by simp)
          have he : e≤18 := h.1 e (by simp)
          have hf : f≤18 := h.1 f (by simp)
          have hgs : g≤18 := h.1 g (by simp)
          have hk : exitCarry G.reverse 1≤1 := exit_bound _ 1 (by decide)
            (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
          have hab : (b+a/10)/10≤1 := by omega
          have hlow : (c+(b+a/10)/10)/10=c/10 := by
            rcases hc with hc|hc <;> omega
          have hld : (d+c/10)/10≤1 := by
            rcases hc with hc|hc <;> omega
          have hgc : (g+exitCarry G.reverse 1)/10≤1 := by omega
          have hfc : (f+(g+exitCarry G.reverse 1)/10)/10≤1 := by omega
          have hp := take_window_prefix closingEven [a,b,c,d,e,f,g] G
          have hw := h.2.2.1
          change frameWindow closingEven ([a,b,c,d,e,f,g]++G) =
            []++(6::8::11::12::v::s::t::T)++[2] at hw
          rw [hw] at hp
          have hp' : prefixFrame closingEven [a,b,c,d,e,f,g]
              (exitCarry G.reverse 1) = [6,8,11,12,v,s,t] := by
            simpa [closingEven] using hp.symm
          have hform := seven_formula a b c d e f g (exitCarry G.reverse 1)
          rw [hp',hlow] at hform
          change [12,v,s,t] =
            [(d+c/10)%10+
                (c+(d+(e+(f+(g+exitCarry G.reverse 1)/10)/10)/10)/10)%10,
             (e+(d+c/10)/10)%10+
                (d+(e+(f+(g+exitCarry G.reverse 1)/10)/10)/10)%10,
             (f+(e+(d+c/10)/10)/10)%10+
                (e+(f+(g+exitCarry G.reverse 1)/10)/10)%10,
             (g+(f+(e+(d+c/10)/10)/10)/10)%10+
                (f+(g+exitCarry G.reverse 1)/10)%10] at hform
          simp only [List.cons.injEq] at hform
          have hpre := sixth_source_preimages c d e
            ((f+(g+exitCarry G.reverse 1)/10)/10)
            hc hd he hfc hform.1.symm
          dsimp only at hpre
          rw [←hform.2.1] at hpre
          exact ⟨e,(d+c/10)/10,f,g,exitCarry G.reverse 1,
            he,hld,hf,hgs,hk,hpre,hform.2.2.1,hform.2.2.2.1⟩

#print axioms phase74_seven_cell_middle_preimage
end N228ClosingPrefix173SixthSix
