import P196.N228ClosingPrefix173Sixth.Checks

namespace N228ClosingPrefix173Sixth
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix173
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

/-- The final physical column uses the actual incoming carry1 and border2. -/
theorem terminal_checked :
    ∀ i : Fin 4, ∀ f : Fin 19, ∀ l : Fin 2,
      let e := sourceFifth i
      let p := (f.val+1)/10
      let low := (f.val+(e+l.val)/10)/10
      let s := (f.val+(e+l.val)/10)%10+(e+p)%10
      low+(f.val+1)%10=2 →
      (i.val=0 ∨ (i.val=1 ∧ p=1 ∧ l.val=1) → s=1) ∧
      (i.val=2 ∨ i.val=3 → s=2) := by
  decide +kernel

theorem terminal_bounds (e f l : Nat) (hf : f≤18) (hl : l≤1)
    (hb : (f+(e+l)/10)/10+(f+1)%10=2) :
    let p := (f+1)/10
    let s := (f+(e+l)/10)%10+(e+p)%10
    (e=0 ∨ (e=9 ∧ p=1 ∧ l=1) → s=1) ∧
    (e=1 ∨ e=10 → s=2) := by
  dsimp only
  constructor
  · intro he
    rcases he with rfl | ⟨rfl,hp,hl1⟩
    · exact (terminal_checked ⟨0,by decide⟩ ⟨f,by omega⟩
        ⟨l,by omega⟩ hb).1 (Or.inl rfl)
    · exact (terminal_checked ⟨1,by decide⟩ ⟨f,by omega⟩
        ⟨l,by omega⟩ hb).1 (Or.inr ⟨rfl,hp,hl1⟩)
  · intro he
    rcases he with rfl | rfl
    · exact (terminal_checked ⟨2,by decide⟩ ⟨f,by omega⟩
        ⟨l,by omega⟩ hb).2 (Or.inl rfl)
    · exact (terminal_checked ⟨3,by decide⟩ ⟨f,by omega⟩
        ⟨l,by omega⟩ hb).2 (Or.inr rfl)

private theorem six_full_tail_formula (a b c d e f : Nat) :
    (frameWindow closingEven [a,b,c,d,e,f]).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+1)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+1)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+1)/10)%10,
       (if (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10)/10=0
        then 0 else 1)+(f+1)%10] := by
  by_cases hh : (a+(b+(c+(d+(e+(f+1)/10)/10)/10)/10)/10)/10=0
  all_goals by_cases hl :
    (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10=0
  all_goals simp [frameWindow,window,closingEven,digits,exitCarry,hh,hl]

/-- At physical width6 the final accepted border fixes the sixth output. -/
theorem phase74_six_cell681110_last (P : List Nat) (v s : Nat)
    (h : Accept closingEven P [6,8,11,10,v,s]) :
    (v=6 → s=1) ∧ (v=7 → s=2) := by
  obtain ⟨a,b,c,A,rfl,hc⟩ := phase74_prefix6811_source P [10,v,s] h
  have hlen := accepted_length closingEven (a::b::c::A)
    [6,8,11,10,v,s] (by decide) h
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
        | cons g G =>
          simp only [List.length_cons,List.length_nil] at hlen
          omega
        | nil =>
          have ha : a≤18 := h.1 a (by simp)
          have hb : b≤18 := h.1 b (by simp)
          have hd : d≤18 := h.1 d (by simp)
          have he : e≤18 := h.1 e (by simp)
          have hf : f≤18 := h.1 f (by simp)
          have hab : (b+a/10)/10≤1 := by omega
          have hlow : (c+(b+a/10)/10)/10=c/10 := by
            rcases hc with hc|hc <;> omega
          have hld : (d+c/10)/10≤1 := by
            rcases hc with hc|hc <;> omega
          have hlo : (f+(e+(d+c/10)/10)/10)/10≤1 := by omega
          have hw := h.2.2.1
          change frameWindow closingEven [a,b,c,d,e,f] =
            [6,8,11,10,v,s,2] at hw
          have hform := six_full_tail_formula a b c d e f
          rw [hw,hlow] at hform
          change [10,v,s,2] =
            [(d+c/10)%10+(c+(d+(e+(f+1)/10)/10)/10)%10,
             (e+(d+c/10)/10)%10+(d+(e+(f+1)/10)/10)%10,
             (f+(e+(d+c/10)/10)/10)%10+(e+(f+1)/10)%10,
             (if (f+(e+(d+c/10)/10)/10)/10=0 then 0 else 1)+(f+1)%10]
            at hform
          simp only [List.cons.injEq] at hform
          have hborder : (f+(e+(d+c/10)/10)/10)/10+(f+1)%10=2 := by
            by_cases h0 : (f+(e+(d+c/10)/10)/10)/10=0
            · simpa [h0] using hform.2.2.2.1.symm
            · have h1 : (f+(e+(d+c/10)/10)/10)/10=1 := by omega
              simpa [h1] using hform.2.2.2.1.symm
          have hpre := preimages c d e ((f+1)/10)
            hc hd he (by omega) hform.1.symm
          dsimp only at hpre
          rw [←hform.2.1] at hpre
          have ht := terminal_bounds e f ((d+c/10)/10) hf hld hborder
          dsimp only at ht
          rw [←hform.2.2.1] at ht
          exact ⟨fun hv => ht.1 (hpre.1 hv),fun hv => ht.2 (hpre.2 hv)⟩

/-- Odd fourth coefficients with fifth at least5 cannot meet the final
    border at physical width5 or6. No separate width premise is imposed. -/
theorem literal_closing_prefix1731_width_seven
    (P Z T : List Nat) (w x : Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::3::1::w::x::T))
    (hw : w=13 ∨ w=15) (hx : 5≤x) : 7≤Z.length := by
  obtain ⟨D,rfl,bD,hcarry,wD⟩ :=
    literal_closing_prefix1731_cut P Z (w::x::T) h74 h75
  cases D with
  | nil =>
    simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    cases E with
    | nil =>
      have be : e≤18 := bD e (by simp)
      simp [NeutralRunInverse.aligned,digits,exitCarry] at wD hcarry
      rcases hw with hw|hw <;> omega
    | cons f F =>
      cases F with
      | nil =>
        have be : e≤18 := bD e (by simp)
        have bf : f≤18 := bD f (by simp)
        have hc : (e+f/10)/10=0 := by
          simpa [exitCarry] using hcarry
        have ww : w=(e+1)%10+(e+f/10)%10 := by
          have hh := congrArg (fun L : List Nat => L.headD 0) wD
          simpa [NeutralRunInverse.aligned,digits,exitCarry] using hh
        have hp := fourth_ports_checked ⟨e,by omega⟩ ⟨f/10,by omega⟩ hc
        dsimp only at hp
        rw [←ww] at hp
        have ht := phase74_six_cell681110_last P e f h74
        rcases hw with hw|hw
        · have he : e=6 := (hp.1 hw).1
          have hf : f=1 := ht.1 he
          subst e
          subst f
          simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
          omega
        · have he : e=7 := (hp.2 hw).1
          have hf : f=2 := ht.2 he
          subst e
          subst f
          simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
          omega
      | cons g G =>
        simp only [List.length_cons]
        omega

#print axioms terminal_checked
#print axioms phase74_six_cell681110_last
#print axioms literal_closing_prefix1731_width_seven
end N228ClosingPrefix173Sixth
