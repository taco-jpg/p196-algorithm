import P196.N228ClosingPrefix17416.FifthAfterNineSharp
import P196.N228ClosingPrefix174.OddStrict

namespace N228ClosingPrefix17416
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem upper_seventeen_forces_latch (c d e f k : Nat)
    (hc : c=5 ∨ c=14) (hd : d=2 ∨ d=11) (he : e=7 ∨ e=16)
    (hf : f≤18) (hk : k≤1)
    (h : (f+(e+(d+c/10)/10)/10)%10+(e+(f+k)/10)%10=17) :
    e=7 ∧ f=9 ∧ k=1 := by
  have hq : (f+k)/10≤1 := by omega
  have hq_cases : (f+k)/10=0 ∨ (f+k)/10=1 := by omega
  have he7 : e=7 := by
    rcases he with he7|he16
    · exact he7
    · subst e
      have hm : (f+(16+(d+c/10)/10)/10)%10<10 :=
        Nat.mod_lt _ (by decide)
      rcases hq_cases with hq0|hq1
      · simp only [hq0,Nat.reduceAdd,Nat.reduceMod] at h
        omega
      · simp only [hq1,Nat.reduceAdd,Nat.reduceMod] at h
        omega
  have hc_bound : c≤14 := by omega
  have hd_bound : d≤11 := by omega
  have hdc : (d+c/10)/10≤1 := by omega
  have hlow : (e+(d+c/10)/10)/10=0 := by omega
  rw [hlow,he7] at h
  simp only [Nat.add_zero] at h
  have hq1 : (f+k)/10=1 := by
    rcases hq_cases with hq0|hq1
    · have hm : f%10<10 := Nat.mod_lt _ (by decide)
      simp only [hq0,Nat.reduceAdd,Nat.reduceMod] at h
      omega
    · exact hq1
  have hf9 : f=9 := by
    simp only [hq1,Nat.reduceAdd,Nat.reduceMod] at h
    omega
  have hk1 : k=1 := by omega
  exact ⟨he7,hf9,hk1⟩

private theorem strict_drop_six (a b c d e f L B : Nat) (F : List Nat) :
    (window (a::b::c::d::e::f::F) 0 1 [L] [B] []).drop 6 =
      window F ((f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10) 1 [L]
        [(f+exitCarry F.reverse 1)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

/-- The maximal middle coefficient17 and a high actual output tail enter
the same checked finite dual carry latch used by FourthStrict. -/
theorem phase74_prefix68127917_no_high_exit (P T : List Nat)
    (hT : exitCarry T.reverse 0=1)
    (h : Accept closingEven P (6::8::12::7::9::17::T)) : False := by
  obtain ⟨a,b,c,d,e,f,F,hP,hc,hd,he,hs⟩ :=
    phase74_prefix681279_source P T 17 h
  have ha : a≤18 := h.1 a (by rw [hP]; simp)
  have hb : b≤18 := h.1 b (by rw [hP]; simp)
  have hf : f≤18 := h.1 f (by rw [hP]; simp)
  have bF : bounded F := fun x hx => h.1 x (by rw [hP]; simp [hx])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun x hx => bF x (List.mem_reverse.mp hx))
  obtain ⟨he7,hf9,hk1⟩ := upper_seventeen_forces_latch
    c d e f (exitCarry F.reverse 1) hc hd he hf hk hs.symm
  have hab : (b+a/10)/10≤1 := by omega
  have hlowc : (c+(b+a/10)/10)/10=c/10 := by
    rcases hc with hc|hc <;> omega
  have hc_bound : c≤14 := by omega
  have hd_bound : d≤11 := by omega
  have hdc : (d+c/10)/10≤1 := by omega
  have hlowe : (e+(d+c/10)/10)/10=0 := by omega
  let L : Nat := if exitCarry (a::b::c::d::e::f::F) 0=0 then 0 else 1
  let B : Nat := if exitCarry (a::b::c::d::e::f::F).reverse 1=0 then 5 else 6
  have hwin : window (a::b::c::d::e::f::F) 0 1 [L] [B] [] =
      (6::8::12::7::9::17::T)++[2] := by
    have hw := h.2.2.1
    rw [hP] at hw
    by_cases hl : exitCarry (a::b::c::d::e::f::F) 0=0 <;>
      by_cases hg : exitCarry (a::b::c::d::e::f::F).reverse 1=0
    all_goals simpa only [L,B,frameWindow,closingEven,hl,hg,
      if_pos,if_neg,List.nil_append] using hw
  have hdrop := congrArg (fun W : List Nat => W.drop 6) hwin
  change (window (a::b::c::d::e::f::F) 0 1 [L] [B] []).drop 6 =
    ((6::8::12::7::9::17::T)++[2]).drop 6 at hdrop
  rw [strict_drop_six] at hdrop
  simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
  rw [hlowc,hlowe,hf9,hk1] at hdrop
  simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hdrop
  apply dual_nine_latch_impossible F L (by dsimp [L]; split <;> omega) bF hk1
  rw [hdrop]
  simpa [List.reverse_append,exit_append,exitCarry] using hT

/-- Both actual incoming edges exclude every finite tail after17416915. -/
theorem literal_closing_no_prefix17416915 (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::16::9::15::T)) : False := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17416_cut Z (9::15::T) h75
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
    have wE : 15::T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wD.2
    cases E with
    | nil => simp [exitCarry] at hgE
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      have hf := phase74_prefix681279_next_upper P F f h74
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      have hf17 : f=17 := by omega
      have hgF : exitCarry F.reverse 0=1 := by omega
      subst f
      exact phase74_prefix68127917_no_high_exit P F hgF h74

/-- Every independent original lap root uses its own two actual incoming words. -/
theorem first228_no_prefix17416915 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,16,9,15]++T) : False := by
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
  exact literal_closing_no_prefix17416915 (Q s) (Q (s+1)) T h74 h75

/-- The new whole-prefix exclusion sharpens the same actual fifth interval. -/
theorem first228_prefix174169_strict_fifth_interval (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,16,9]++T) :
    ∃ x X, T=x::X ∧ 10≤x ∧ x≤14 := by
  obtain ⟨x,X,hT,hlo,hup⟩ := first228_prefix174169_fifth_sharp Q h k T hroot
  have hx15 : x≠15 := by
    intro hx
    exact first228_no_prefix17416915 Q h k X (by simpa [hT,hx] using hroot)
  exact ⟨x,X,hT,hlo,by omega⟩

#print axioms phase74_prefix68127917_no_high_exit
#print axioms literal_closing_no_prefix17416915
#print axioms first228_no_prefix17416915
#print axioms first228_prefix174169_strict_fifth_interval
end N228ClosingPrefix17416
