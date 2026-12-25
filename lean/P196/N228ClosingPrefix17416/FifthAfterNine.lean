import P196.N228ClosingPrefix17416.FourthAlphabet

namespace N228ClosingPrefix17416
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem middle_nine_source_checked :
    ∀ s : Fin 2, ∀ d e : Fin 19, ∀ p : Fin 2,
    let c : Nat := if s.val=0 then 5 else 14
    (d.val+c/10)%10+(c+(d.val+(e.val+p.val)/10)/10)%10=7 →
    (e.val+(d.val+c/10)/10)%10+(d.val+(e.val+p.val)/10)%10=9 →
      e.val=7 ∨ e.val=16 := by
  decide +kernel

private theorem middle_nine_source (c d e p : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hp : p≤1)
    (hu : (d+c/10)%10+(c+(d+(e+p)/10)/10)%10=7)
    (hv : (e+(d+c/10)/10)%10+(d+(e+p)/10)%10=9) :
    e=7 ∨ e=16 := by
  rcases hc with rfl|rfl
  · exact middle_nine_source_checked ⟨0,by decide⟩ ⟨d,by omega⟩
      ⟨e,by omega⟩ ⟨p,by omega⟩ hu hv
  · exact middle_nine_source_checked ⟨1,by decide⟩ ⟨d,by omega⟩
      ⟨e,by omega⟩ ⟨p,by omega⟩ hu hv

private theorem following_seventeen_upper (e f l k : Nat)
    (he : e=7 ∨ e=16) (hf : f≤18) (hk : k≤1) :
    (f+l)%10+(e+(f+k)/10)%10≤17 := by
  have hm : (f+l)%10<10 := Nat.mod_lt _ (by decide)
  have hq : (f+k)/10=0 ∨ (f+k)/10=1 := by omega
  rcases he with rfl|rfl <;> rcases hq with hq|hq <;>
    simp only [hq,Nat.reduceAdd,Nat.reduceMod] <;> omega

private theorem six_prefix_formula (a b c d e f k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

/-- The fifth output cell is nine on the same actual phase74 word.
Its following output coefficient is at most seventeen. -/
theorem phase74_prefix681279_next_upper (P T : List Nat) (s : Nat)
    (h : Accept closingEven P (6::8::12::7::9::s::T)) : s≤17 := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (7::9::s::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::12::7::9::s::T) (by decide) h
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
          []++(6::8::12::7::9::s::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse 1) = [6,8,12,7,9,s] := by
          simpa [closingEven] using hp.symm
        have hform := six_prefix_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [7,9,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        have he' := middle_nine_source c d e ((f+exitCarry F.reverse 1)/10)
          hc hd he (by omega) hform.1.symm hform.2.1.symm
        have hu := following_seventeen_upper e f ((e+(d+c/10)/10)/10)
          (exitCarry F.reverse 1) he' hf hk
        rw [←hform.2.2.1] at hu
        exact hu

/-- A physical fifth exists after174169 and is at most fifteen.
The reverse carry remains the one from the actual phase75 source suffix. -/
theorem literal_closing_prefix174169_fifth (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::16::9::T)) :
    ∃ x U, T=x::U ∧ x≤15 := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17416_cut Z (9::T) h75
  cases D with
  | nil => simp [exitCarry] at gD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    have he := phase74_prefix68127_next_upper P E e h74
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he9 : e=9 := by omega
    have hgE : exitCarry E.reverse 0=1 := by omega
    subst e
    have wT : T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wD.2
    cases E with
    | nil => simp [exitCarry] at hgE
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      have hf := phase74_prefix681279_next_upper P F f h74
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgE
      rw [aligned_cons] at wT
      simp only [List.cons_append] at wT
      cases T with
      | nil => simp at wT
      | cons x U =>
        simp only [List.cons.injEq] at wT
        refine ⟨x,U,rfl,?_⟩
        omega

/-- The two actual incoming edges at every independent original lap root. -/
theorem first228_prefix174169_fifth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,16,9]++T) :
    ∃ x U, T=x::U ∧ x≤15 := by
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
  exact literal_closing_prefix174169_fifth (Q s) (Q (s+1)) T h74 h75

#print axioms phase74_prefix681279_next_upper
#print axioms literal_closing_prefix174169_fifth
#print axioms first228_prefix174169_fifth
end N228ClosingPrefix17416
