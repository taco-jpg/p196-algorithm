import P196.N228ClosingPrefix17415.FourthThirteen

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem source_after_seven_nine_seven (c d e f k : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hu : (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=7)
    (hv : (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=9)
    (hs : (f+(e+(d+c/10)/10)/10)%10+(e+(f+k)/10)%10=7) :
    f=0 ∨ (f=9 ∧ k=1) := by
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

private theorem following_upper (f g l k : Nat)
    (hf : f=0 ∨ (f=9 ∧ (g+k)/10=1)) (hg : g≤18) (hk : k≤1) :
    (g+(f+l)/10)%10+(f+(g+k)/10)%10≤10 := by
  have hq : (g+k)/10≤1 := by omega
  have hr : (g+(f+l)/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hf with hf|⟨hf,hp⟩ <;> omega

private theorem even_seven_formula (a b c d e f g k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f,g] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+(g+k)/10)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+(g+k)/10)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+(g+k)/10)/10)%10,
       (g+(f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10)%10+
          (f+(g+k)/10)%10] := by
  by_cases hz : (a+(b+(c+(d+(e+(f+(g+k)/10)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hz]

/-- The actual phase74 source forces the coefficient after6,8,12,7,9,7
to be at most10. Its own suffix supplies the omitted carry. -/
theorem phase74_prefix6812797_next_upper (P T : List Nat) (s : Nat)
    (h : Accept closingEven P (6::8::12::7::9::7::s::T)) : s≤10 := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (7::9::7::s::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::12::7::9::7::s::T) (by decide) h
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
          have hp := take_window_prefix closingEven [a,b,c,d,e,f,g] G
          have hw := h.2.2.1
          change frameWindow closingEven ([a,b,c,d,e,f,g]++G) =
            []++(6::8::12::7::9::7::s::T)++[2] at hw
          rw [hw] at hp
          have hp' : prefixFrame closingEven [a,b,c,d,e,f,g]
              (exitCarry G.reverse 1) = [6,8,12,7,9,7,s] := by
            simpa [closingEven] using hp.symm
          have hform := even_seven_formula a b c d e f g (exitCarry G.reverse 1)
          rw [hp',hlow] at hform
          change [7,9,7,s] =
            [(d+c/10)%10+(c+(d+(e+(f+(g+exitCarry G.reverse 1)/10)/10)/10)/10)%10,
             (e+(d+c/10)/10)%10+(d+(e+(f+(g+exitCarry G.reverse 1)/10)/10)/10)%10,
             (f+(e+(d+c/10)/10)/10)%10+(e+(f+(g+exitCarry G.reverse 1)/10)/10)%10,
             (g+(f+(e+(d+c/10)/10)/10)/10)%10+(f+(g+exitCarry G.reverse 1)/10)%10]
            at hform
          simp only [List.cons.injEq] at hform
          have hsource := source_after_seven_nine_seven c d e f
            ((g+exitCarry G.reverse 1)/10) hc hd he hf (by omega)
            hform.1.symm hform.2.1.symm hform.2.2.1.symm
          have hnext := following_upper f g ((e+(d+c/10)/10)/10)
            (exitCarry G.reverse 1) hsource hg hk
          rw [←hform.2.2.2.1] at hnext
          exact hnext

/-- Every finite actual closing suffix after17,4,15,18,15 has a physical
sixth coefficient in zero, one or nine. No seventh coefficient is assumed. -/
theorem literal_closing_prefix174151815_shape (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::15::18::15::T)) :
    ∃ w U, T=w::U ∧ (w=0 ∨ w=1 ∨ w=9) := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17415_cut Z (18::15::T) h75
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=9 := by omega
    have hgE : exitCarry E.reverse 0=0 := by omega
    subst e
    have wE : 15::T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wD.2
    cases E with
    | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wE
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      have hf : f=7 := by omega
      have hgF : exitCarry F.reverse 0=1 := by omega
      subst f
      have wF : T=NeutralRunInverse.aligned F 0 0++[4+exitCarry F 0] := by
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wE.2
      cases F with
      | nil => simp [exitCarry] at hgF
      | cons g G =>
        have bg := bF g (by simp)
        have bG : bounded G := fun x hx => bF x (by simp [hx])
        have hG := exit_bound G.reverse 0 (by decide) (by simpa [bounded] using bG)
        have hnext := phase74_prefix6812797_next_upper P G g h74
        rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgF
        rw [aligned_cons] at wF
        simp only [List.cons_append] at wF
        cases T with
        | nil => simp at wF
        | cons w U =>
          simp only [List.cons.injEq] at wF
          exact ⟨w,U,rfl,by omega⟩

theorem first228_prefix174151815_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,15,18,15]++T) :
    ∃ w U, T=w::U ∧ (w=0 ∨ w=1 ∨ w=9) := by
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
  exact literal_closing_prefix174151815_shape (Q s) (Q (s+1)) T h74 h75

#print axioms phase74_prefix6812797_next_upper
#print axioms literal_closing_prefix174151815_shape
#print axioms first228_prefix174151815_shape
end N228ClosingPrefix17415
