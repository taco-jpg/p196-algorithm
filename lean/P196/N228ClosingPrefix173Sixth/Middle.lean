import P196.N228ClosingPrefix173Sixth.Checks

namespace N228ClosingPrefix173Sixth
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
  by_cases hh :
    (a+(b+(c+(d+(e+(f+(g+k)/10)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hh]

/-- Both adjacent middle coefficients use one actual phase74 source,
including its actual reverse suffix carry and the inherited low carry. -/
theorem phase74_prefix681110_middle_bounds (P T : List Nat) (v s t : Nat)
    (h : Accept closingEven P (6::8::11::10::v::s::t::T))
    (hs : 2≤s) (hs' : s≤9) :
    (v=6 → s≤t+1 ∧ t≤s+10) ∧
    (v=7 → s≤t+2 ∧ t≤s+9) := by
  obtain ⟨a,b,c,A,rfl,hc⟩ :=
    phase74_prefix6811_source P (10::v::s::t::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::11::10::v::s::t::T) (by decide) h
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
          have hg : g≤18 := h.1 g (by simp)
          have hk : exitCarry G.reverse 1≤1 := exit_bound _ 1 (by decide)
            (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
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
            []++(6::8::11::10::v::s::t::T)++[2] at hw
          rw [hw] at hp
          have hp' : prefixFrame closingEven [a,b,c,d,e,f,g]
              (exitCarry G.reverse 1) = [6,8,11,10,v,s,t] := by
            simpa [closingEven] using hp.symm
          have hform := seven_formula a b c d e f g (exitCarry G.reverse 1)
          rw [hp',hlow] at hform
          change [10,v,s,t] =
            [(d+c/10)%10+
                (c+(d+(e+(f+(g+exitCarry G.reverse 1)/10)/10)/10)/10)%10,
             (e+(d+c/10)/10)%10+
                (d+(e+(f+(g+exitCarry G.reverse 1)/10)/10)/10)%10,
             (f+(e+(d+c/10)/10)/10)%10+
                (e+(f+(g+exitCarry G.reverse 1)/10)/10)%10,
             (g+(f+(e+(d+c/10)/10)/10)/10)%10+
                (f+(g+exitCarry G.reverse 1)/10)%10] at hform
          simp only [List.cons.injEq] at hform
          have hpre := preimages c d e
            ((f+(g+exitCarry G.reverse 1)/10)/10)
            hc hd he hfc hform.1.symm
          dsimp only at hpre
          rw [←hform.2.1] at hpre
          have hmid := middle_bounds e f g ((d+c/10)/10)
            (exitCarry G.reverse 1) hf hg hld hk
            (by simpa only [←hform.2.2.1] using hs)
            (by simpa only [←hform.2.2.1] using hs')
          dsimp only at hmid
          rw [←hform.2.2.1,←hform.2.2.2.1] at hmid
          exact ⟨fun hv => hmid.1 (hpre.1 hv),
            fun hv => hmid.2 (hpre.2 hv)⟩

#print axioms phase74_prefix681110_middle_bounds
end N228ClosingPrefix173Sixth
