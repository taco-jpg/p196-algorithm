import P196.N228ClosingPrefix174.FifthEven

namespace N228ClosingPrefix174
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem minimal_source (c d e f k v s : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hv : 2≤v) (hv9 : v≤9)
    (hu : (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=6)
    (hV : (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=v)
    (hS : (f+(e+(d+c/10)/10)/10)%10+(e+(f+k)/10)%10=s)
    (hmin : s+2=v) : e=v+8 ∧ f=9 ∧ k=0 := by
  have hfk : (f+k)/10≤1 := by omega
  have hef : (e+(f+k)/10)/10≤1 := by omega
  have hde : (d+(e+(f+k)/10)/10)/10≤1 := by omega
  have hde_cases : (d+(e+(f+k)/10)/10)/10=0 ∨
      (d+(e+(f+k)/10)/10)/10=1 := by omega
  have hfk_cases : (f+k)/10=0 ∨ (f+k)/10=1 := by omega
  have hef_cases : (e+(f+k)/10)/10=0 ∨ (e+(f+k)/10)/10=1 := by omega
  have hd' : d=1 ∨ d=10 := by
    rcases hc with hc|hc <;> rcases hde_cases with hde|hde <;> subst c
    all_goals simp only [Nat.reduceDiv,hde,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hu
    all_goals omega
  rcases hc with hc|hc <;> rcases hd' with hd'|hd' <;>
    subst c <;> subst d
  all_goals rcases hfk_cases with hp|hp <;> rcases hef_cases with hq|hq
  all_goals have hq' := hq
  all_goals simp only [hp,Nat.add_zero] at hq'
  all_goals simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero,
    hp,hq'] at hu hV hS
  all_goals omega

private theorem minimal_six_formula (a b c d e f k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

private theorem minimal_seven_last (a b c d e f g k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f,g] k).drop 6 =
      [(g+(f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10)%10+
       (f+(g+k)/10)%10] := by
  by_cases hh : (a+(b+(c+(d+(e+(f+(g+k)/10)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hh]

/-- Equality in the adjacent middle-coefficient bound forces a genuine next
middle cell, whose value is at least nine. All carries are from the same word. -/
theorem phase74_prefix68126_minimal_next (P T : List Nat) (v s : Nat)
    (hv : 2≤v) (hv9 : v≤9) (hmin : s+2=v)
    (h : Accept closingEven P (6::8::12::6::v::s::T)) :
    ∃ t U, T=t::U ∧ 9≤t := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (6::v::s::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::12::6::v::s::T) (by decide) h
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
          []++(6::8::12::6::v::s::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse 1) = [6,8,12,6,v,s] := by
          simpa [closingEven] using hp.symm
        have hform := minimal_six_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [6,v,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        obtain ⟨hev,hf9,hk0⟩ := minimal_source c d e f (exitCarry F.reverse 1) v s
          hc hd he hf hk hv hv9 hform.1.symm hform.2.1.symm
          hform.2.2.1.symm hmin
        cases F with
        | nil => simp [exitCarry] at hk0
        | cons g G =>
          cases T with
          | nil => simp at hlen
          | cons t U =>
            refine ⟨t,U,rfl,?_⟩
            have hgq : (g+exitCarry G.reverse 1)/10=0 := by
              simpa only [N152CarrySeparation.TerminalPrefixProduct.high_cons] using hk0
            have hp7 := take_window_prefix closingEven [a,b,c,d,e,f,g] G
            have hw7 := h.2.2.1
            change frameWindow closingEven ([a,b,c,d,e,f,g]++G) =
              []++(6::8::12::6::v::s::t::U)++[2] at hw7
            rw [hw7] at hp7
            have hp7' : prefixFrame closingEven [a,b,c,d,e,f,g]
                (exitCarry G.reverse 1) = [6,8,12,6,v,s,t] := by
              simpa [closingEven] using hp7.symm
            have ht := minimal_seven_last a b c d e f g (exitCarry G.reverse 1)
            rw [hp7',hlow,hgq] at ht
            change [t] = [(g+(f+(e+(d+c/10)/10)/10)/10)%10+f%10] at ht
            simp only [List.cons.injEq] at ht
            rw [hf9] at ht
            omega

/-- At the minimal fifth coefficient allowed by the preceding bound,
the sixth returned coefficient is forced to eighteen. -/
theorem literal_closing_prefix17413_even_minimal (P Z T : List Nat) (v w u : Nat)
    (hv : 2≤v) (hv9 : v≤9) (hmin : w+4=2*v)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::13::(2*v)::w::u::T)) : u=18 := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17413_cut Z ((2*v)::w::u::T) h75
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=v := by omega
    have hgE : exitCarry E.reverse 0=0 := by omega
    subst e
    have hvdiv : v/10=0 := by omega
    have wE : w::u::T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
      simpa only [exitCarry,Nat.add_zero,hvdiv] using wD.2
    cases E with
    | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wE
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      have hfmin : f+2=v := by omega
      have hgF : exitCarry F.reverse 0=0 := by omega
      have hfdiv : f/10=0 := by omega
      obtain ⟨t,U,rfl,ht⟩ := phase74_prefix68126_minimal_next P F v f
        hv hv9 hfmin h74
      have bU : bounded U := fun x hx => bF x (by simp [hx])
      have hU := exit_bound U.reverse 0 (by decide) (by simpa [bounded] using bU)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgF
      have ht9 : t=9 := by omega
      have hgU : exitCarry U.reverse 0=0 := by omega
      have wF : u::T=NeutralRunInverse.aligned (t::U) 0 0++
          [4+exitCarry (t::U) 0] := by
        simpa only [exitCarry,Nat.add_zero,hfdiv] using wE.2
      rw [aligned_cons] at wF
      simp only [List.cons_append,List.cons.injEq] at wF
      omega

theorem first228_prefix17413_even_minimal (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (v w u : Nat) (T : List Nat)
    (hv : 2≤v) (hv9 : v≤9) (hmin : w+4=2*v)
    (hroot : Q (76*k.val)=[17,4,13,2*v,w,u]++T) : u=18 := by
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
  exact literal_closing_prefix17413_even_minimal (Q s) (Q (s+1)) T v w u
    hv hv9 hmin h74 h75

#print axioms phase74_prefix68126_minimal_next
#print axioms literal_closing_prefix17413_even_minimal
#print axioms first228_prefix17413_even_minimal
end N228ClosingPrefix174
