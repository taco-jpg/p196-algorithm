import P196.N228ClosingPrefix17415.FourthThirteen

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- A coupled scalar consequence of three consecutive coefficients of the
same actual even window. No prefix transition graph is evaluated here. -/
private theorem source_fourth_scalar (c d q : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (hq : q≤1)
    (h : (d+c/10)%10+(c+(d+q)/10)%10=7) :
    d=2 ∨ d=11 := by
  have h5 : ∀ (x : Fin 19) (y : Fin 2),
      (x.val+5/10)%10+(5+(x.val+y.val)/10)%10=7 →
        x.val=2 ∨ x.val=11 := by decide +kernel
  have h14 : ∀ (x : Fin 19) (y : Fin 2),
      (x.val+14/10)%10+(14+(x.val+y.val)/10)%10=7 →
        x.val=2 ∨ x.val=11 := by decide +kernel
  rcases hc with rfl|rfl
  · exact h5 ⟨d,by omega⟩ ⟨q,by omega⟩ h
  · exact h14 ⟨d,by omega⟩ ⟨q,by omega⟩ h

private theorem source_fifth_scalar (e p l : Nat)
    (he : e≤18) (hp : p≤1) (hl : l≤1)
    (h : (e+l)%10+(2+9*l+(e+p)/10)%10=2) :
    e=0 ∨ (e=9 ∧ l=1 ∧ p=1) := by
  have cert : ∀ (x : Fin 19) (y z : Fin 2),
      (x.val+z.val)%10+(2+9*z.val+(x.val+y.val)/10)%10=2 →
        x.val=0 ∨ (x.val=9 ∧ z.val=1 ∧ y.val=1) := by
    decide +kernel
  exact cert ⟨e,by omega⟩ ⟨p,by omega⟩ ⟨l,by omega⟩ h

private theorem source_sixth_zero_scalar (f k : Nat)
    (hf : f≤18) (hk : k≤1)
    (h : f%10+((f+k)/10)%10=9) :
    (f=9 ∧ k=0) ∨ f=18 := by
  have cert : ∀ (x : Fin 19) (y : Fin 2),
      x.val%10+((x.val+y.val)/10)%10=9 →
        (x.val=9 ∧ y.val=0) ∨ x.val=18 := by decide +kernel
  exact cert ⟨f,by omega⟩ ⟨k,by omega⟩ h

private theorem source_sixth_nine_scalar (f k : Nat)
    (hf : f≤18) (hk : k≤1) (hp : (f+k)/10=1)
    (h : (f+1)%10=9) : f=18 := by
  have cert : ∀ (x : Fin 19) (y : Fin 2),
      (x.val+y.val)/10=1 → (x.val+1)%10=9 → x.val=18 := by
    decide +kernel
  exact cert ⟨f,by omega⟩ ⟨k,by omega⟩ hp h

private theorem source_sixth (c d e f k : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hu : (d+c/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=7)
    (hv : (e+(d+c/10)/10)%10+(d+(e+(f+k)/10)/10)%10=2)
    (hw : (f+(e+(d+c/10)/10)/10)%10+(e+(f+k)/10)%10=9) :
    (f=9 ∧ k=0) ∨ f=18 := by
  have hp : (f+k)/10≤1 := by omega
  have hq : (e+(f+k)/10)/10≤1 := by omega
  have hdcase := source_fourth_scalar c d ((e+(f+k)/10)/10) hc hd hq hu
  have hl : (d+c/10)/10≤1 := by
    rcases hc with rfl|rfl <;> omega
  have hdform : d=2+9*((d+c/10)/10) := by
    rcases hc with rfl|rfl <;> rcases hdcase with rfl|rfl <;> decide
  have hecase := source_fifth_scalar e ((f+k)/10) ((d+c/10)/10)
    he hp hl (by rw [← hdform]; exact hv)
  rcases hecase with he0|⟨he9,hl1,hp1⟩
  · have hecarry : (e+(d+c/10)/10)/10=0 := by omega
    have hz : f%10+((f+k)/10)%10=9 := by
      rw [hecarry,he0] at hw
      simpa only [Nat.add_zero,Nat.zero_add] using hw
    exact source_sixth_zero_scalar f k hf hk hz
  · have hz : (f+1)%10=9 := by
      rw [he9,hl1,hp1] at hw
      simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hw
    exact Or.inr (source_sixth_nine_scalar f k hf hk hp1 hz)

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

private theorem drop_six_window (a b c d e f L B : Nat) (F : List Nat) :
    (window (a::b::c::d::e::f::F) 0 1 [L] [B] []).drop 6 =
      window F ((f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10) 1 [L]
        [(f+exitCarry F.reverse 1)%10] [] := by
  simp only [N152CarrySeparation.NeutralEvenBarrier.window_cons,
    List.drop_succ_cons,List.drop_zero,Nat.add_zero]

/-- The actual even right border excludes a terminal middle prefix6812729.
Every longer accepted middle word has its next coefficient at least eight. -/
theorem phase74_prefix6812729_has_next (P T : List Nat)
    (h : Accept closingEven P (6::8::12::7::2::9::T)) :
    ∃ s U, T=s::U ∧ 8≤s := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (7::2::9::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::12::7::2::9::T) (by decide) h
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
          []++(6::8::12::7::2::9::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse 1) = [6,8,12,7,2,9] := by
          simpa [closingEven] using hp.symm
        have hform := six_prefix_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [7,2,9] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        have hsource := source_sixth c d e f (exitCarry F.reverse 1)
          hc hd he hf hk hform.1.symm hform.2.1.symm hform.2.2.1.symm
        let L : Nat := if exitCarry (a::b::c::d::e::f::F) 0=0 then 0 else 1
        let B : Nat := if exitCarry (a::b::c::d::e::f::F).reverse 1=0 then 5 else 6
        have hwin : window (a::b::c::d::e::f::F) 0 1 [L] [B] [] =
            (6::8::12::7::2::9::T)++[2] := by
          have hw := h.2.2.1
          by_cases hl : exitCarry (a::b::c::d::e::f::F) 0=0 <;>
            by_cases hg : exitCarry (a::b::c::d::e::f::F).reverse 1=0
          all_goals simpa only [L,B,frameWindow,closingEven,hl,hg,
            if_pos,if_neg,List.nil_append] using hw
        have hdrop := congrArg (fun W : List Nat => W.drop 6) hwin
        change (window (a::b::c::d::e::f::F) 0 1 [L] [B] []).drop 6 =
          ((6::8::12::7::2::9::T)++[2]).drop 6 at hdrop
        rw [drop_six_window] at hdrop
        simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hdrop
        cases F with
        | nil =>
          have hT : T=[] := by
            apply List.length_eq_zero.mp
            simp only [List.length_cons,List.length_nil] at hlen
            omega
          subst T
          rcases hsource with ⟨_,hk0⟩|hf18
          · simp [exitCarry] at hk0
          · rw [hf18] at hdrop
            simp [window,digits,exitCarry] at hdrop
        | cons g G =>
          cases T with
          | nil => simp at hlen
          | cons s U =>
            have hprev : 8≤(f+exitCarry (g::G).reverse 1)%10 := by
              rcases hsource with ⟨hf9,hk0⟩|hf18
              · rw [hf9,hk0]
                decide
              · rw [hf18]
                omega
            rw [N152CarrySeparation.NeutralEvenBarrier.window_cons] at hdrop
            simp only [List.cons_append,List.cons.injEq] at hdrop
            exact ⟨s,U,rfl,by omega⟩

/-- Both incoming edges use the same physical middle word. In particular
the short terminal case is not replaced by a hypothetical sixth cell. -/
theorem literal_closing_prefix17415418_sixth (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::15::4::18::T)) :
    ∃ s U, T=s::U ∧ 16≤s := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17415_cut Z (4::18::T) h75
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
    have hgE : exitCarry E.reverse 0=0 := by omega
    subst e
    have wE : 18::T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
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
      have hf : f=9 := by omega
      have hgF : exitCarry F.reverse 0=0 := by omega
      subst f
      have wF : T=NeutralRunInverse.aligned F 0 0++[4+exitCarry F 0] := by
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wE.2
      obtain ⟨g,G,rfl,hg8⟩ := phase74_prefix6812729_has_next P F h74
      have bg := bF g (by simp)
      have bG : bounded G := fun x hx => bF x (by simp [hx])
      have hG := exit_bound G.reverse 0 (by decide) (by simpa [bounded] using bG)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgF
      rw [aligned_cons] at wF
      simp only [List.cons_append] at wF
      cases T with
      | nil => simp at wF
      | cons s U =>
        simp only [List.cons.injEq] at wF
        exact ⟨s,U,rfl,by omega⟩

/-- Every independent original root17415418 has a physical sixth coefficient
between16 and18. The upper bound comes from its actual outgoing Accept. -/
theorem first228_prefix17415418_sixth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,15,4,18]++T) :
    ∃ s U, T=s::U ∧ 16≤s ∧ s≤18 := by
  have hl := (literal_first228_iff_original Q).mpr h
  let i : Nat := (76*k.val+226)%228
  have hi : i<228 := Nat.mod_lt _ (by decide)
  have hi1 : i+1<228 := by dsimp [i]; omega
  have hm : i%76=74 := by dsimp [i]; omega
  have hm1 : (i+1)%76=75 := by dsimp [i]; omega
  have hz : (i+2)%228=76*k.val := by dsimp [i]; omega
  have he0 := hl i hi
  have he1 := hl (i+1) hi1
  have h74 : Accept closingEven (Q i) (Q (i+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hi1] using he0
  have h75 : Accept closingOdd (Q (i+1)) (Q (76*k.val)) := by
    have ha : i+1+1=i+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hi1,ha,hz] using he1
  rw [hroot] at h75
  obtain ⟨s,U,hT,hs⟩ := literal_closing_prefix17415418_sixth
    (Q i) (Q (i+1)) T h74 h75
  have hr : 76*k.val<228 := by omega
  have hout := hl (76*k.val) hr
  have b : bounded (Q (76*k.val)) := by
    simpa only [Nat.mod_eq_of_lt hr] using hout.1
  have hupper : s≤18 := b s (by simp [hroot,hT])
  exact ⟨s,U,hT,hs,hupper⟩

#print axioms phase74_prefix6812729_has_next
#print axioms literal_closing_prefix17415418_sixth
#print axioms first228_prefix17415418_sixth
end N228ClosingPrefix17415
