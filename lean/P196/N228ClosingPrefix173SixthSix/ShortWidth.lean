import P196.N228ClosingPrefix173SixthSix.Checks

namespace N228ClosingPrefix173SixthSix
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix173 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

def TerminalAllowed (w x y : Nat) : Prop :=
  (w=1 ∧ x=7 ∧ y=4) ∨ (w=11 ∧ x=17 ∧ y=4)

instance (w x y : Nat) : Decidable (TerminalAllowed w x y) :=
  inferInstanceAs (Decidable ((w=1 ∧ x=7 ∧ y=4) ∨ (w=11 ∧ x=17 ∧ y=4)))

private theorem zero_terminal_checked :
    ∀ i l : Fin 2, ∀ f : Fin 19,
      let e := if i.val=0 then 1 else 10
      let s := (f.val+(e+l.val)/10)%10+(e+(f.val+1)/10)%10
      (f.val+(e+l.val)/10)/10+(f.val+1)%10=2 →
      s/10=1 →
      TerminalAllowed 0 ((s+1)%10+s%10) (4+(s+1)/10) := by
  decide +kernel

private theorem one_terminal_checked :
    ∀ i l : Fin 2, ∀ f : Fin 19,
      let e := if i.val=0 then 2 else 11
      let s := (f.val+(e+l.val)/10)%10+(e+(f.val+1)/10)%10
      (f.val+(e+l.val)/10)/10+(f.val+1)%10=2 →
      s/10=0 →
      TerminalAllowed 1 ((s+1)%10+s%10) (4+(s+1)/10) := by
  decide +kernel

private theorem two_terminal_checked :
    ∀ i l : Fin 2, ∀ f : Fin 19,
      let e := if i.val=0 then 2 else 11
      let s := (f.val+(e+l.val)/10)%10+(e+(f.val+1)/10)%10
      (f.val+(e+l.val)/10)/10+(f.val+1)%10=2 →
      s/10=1 →
      TerminalAllowed 2 ((s+1)%10+s%10) (4+(s+1)/10) := by
  decide +kernel

private theorem ten_terminal_checked :
    ∀ i l : Fin 2, ∀ f : Fin 19,
      let e := if i.val=0 then 6 else 15
      let s := (f.val+(e+l.val)/10)%10+(e+(f.val+1)/10)%10
      (f.val+(e+l.val)/10)/10+(f.val+1)%10=2 →
      s/10=1 →
      TerminalAllowed 10 ((s+1)%10+s%10) (4+(s+1)/10) := by
  decide +kernel

private theorem eleven_terminal_checked :
    ∀ i l : Fin 2, ∀ f : Fin 19,
      let e := if i.val=0 then 7 else 16
      let s := (f.val+(e+l.val)/10)%10+(e+(f.val+1)/10)%10
      (f.val+(e+l.val)/10)/10+(f.val+1)%10=2 →
      s/10=0 →
      TerminalAllowed 11 ((s+1)%10+s%10) (4+(s+1)/10) := by
  decide +kernel

/-- The genuine even right border leaves only two relaxed terminal triples. -/
theorem terminal_six_relaxation (w e l f : Nat)
    (hw : w=0 ∨ w=1 ∨ w=2 ∨ w=10 ∨ w=11)
    (he : (w=0 → e=1 ∨ e=10) ∧ (w=1 → e=2 ∨ e=11) ∧
      (w=2 → e=2 ∨ e=11) ∧ (w=10 → e=6 ∨ e=15) ∧
      (w=11 → e=7 ∨ e=16))
    (hl : l≤1) (hf : f≤18) :
    let s := (f+(e+l)/10)%10+(e+(f+1)/10)%10
    (f+(e+l)/10)/10+(f+1)%10=2 →
    s/10=reversePort w →
    TerminalAllowed w ((s+1)%10+s%10) (4+(s+1)/10) := by
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · rcases he.1 rfl with rfl|rfl
    · exact zero_terminal_checked ⟨0,by decide⟩ ⟨l,by omega⟩ ⟨f,by omega⟩
    · exact zero_terminal_checked ⟨1,by decide⟩ ⟨l,by omega⟩ ⟨f,by omega⟩
  · rcases he.2.1 rfl with rfl|rfl
    · exact one_terminal_checked ⟨0,by decide⟩ ⟨l,by omega⟩ ⟨f,by omega⟩
    · exact one_terminal_checked ⟨1,by decide⟩ ⟨l,by omega⟩ ⟨f,by omega⟩
  · rcases he.2.2.1 rfl with rfl|rfl
    · exact two_terminal_checked ⟨0,by decide⟩ ⟨l,by omega⟩ ⟨f,by omega⟩
    · exact two_terminal_checked ⟨1,by decide⟩ ⟨l,by omega⟩ ⟨f,by omega⟩
  · rcases he.2.2.2.1 rfl with rfl|rfl
    · exact ten_terminal_checked ⟨0,by decide⟩ ⟨l,by omega⟩ ⟨f,by omega⟩
    · exact ten_terminal_checked ⟨1,by decide⟩ ⟨l,by omega⟩ ⟨f,by omega⟩
  · rcases he.2.2.2.2 rfl with rfl|rfl
    · exact eleven_terminal_checked ⟨0,by decide⟩ ⟨l,by omega⟩ ⟨f,by omega⟩
    · exact eleven_terminal_checked ⟨1,by decide⟩ ⟨l,by omega⟩ ⟨f,by omega⟩

private theorem terminal_six_formula (a b c d e f : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f] 1).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+1)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+1)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+1)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+(f+1)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

private theorem terminal_six_border (a b c d e f : Nat)
    (hl : (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10≤1) :
    (frameWindow closingEven [a,b,c,d,e,f]).getLastD 0 =
      (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10+(f+1)%10 := by
  have hcases : (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10=0 ∨
      (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10=1 := by omega
  rcases hcases with hl0|hl1 <;>
    by_cases hg : (a+(b+(c+(d+(e+(f+1)/10)/10)/10)/10)/10)/10=0
  all_goals simp [frameWindow,window,closingEven,digits,exitCarry, *]

/-- Complete width6 uses the actual terminal carry1 and right border2. -/
theorem phase74_six_cell_source_terminal (P : List Nat) (v s : Nat)
    (h : Accept closingEven P [6,8,11,12,v,s]) :
    ∃ e l f, e≤18 ∧ l≤1 ∧ f≤18 ∧
      ((v=9 → e=1 ∨ e=10) ∧ (v=10 → e=2 ∨ e=11) ∧
       (v=14 → e=6 ∨ e=15) ∧ (v=15 → e=7 ∨ e=16)) ∧
      s=(f+(e+l)/10)%10+(e+(f+1)/10)%10 ∧
      (f+(e+l)/10)/10+(f+1)%10=2 := by
  obtain ⟨a,b,c,A,rfl,hc⟩ := phase74_prefix6811_source P [12,v,s] h
  have hlen := accepted_length closingEven (a::b::c::A)
    [6,8,11,12,v,s] (by decide) h
  cases A with
  | nil => simp at hlen
  | cons d D =>
    cases D with
    | nil => simp at hlen
    | cons e E =>
      cases E with
      | nil => simp at hlen
      | cons f F =>
        have hF : F=[] := by
          have hn : F.length=0 := by simpa using hlen.symm
          exact List.length_eq_zero.mp hn
        subst F
        have ha : a≤18 := h.1 a (by simp)
        have hb : b≤18 := h.1 b (by simp)
        have hd : d≤18 := h.1 d (by simp)
        have he : e≤18 := h.1 e (by simp)
        have hf : f≤18 := h.1 f (by simp)
        have hfc : (f+1)/10≤1 := by omega
        have hab : (b+a/10)/10≤1 := by omega
        have hlow : (c+(b+a/10)/10)/10=c/10 := by
          rcases hc with hc|hc <;> omega
        have hld : (d+c/10)/10≤1 := by
          rcases hc with hc|hc <;> omega
        have hlo := exit_bound [a,b,c,d,e,f] 0 (by decide) h.1
        change (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)/10≤1 at hlo
        have hw := h.2.2.1
        change frameWindow closingEven [a,b,c,d,e,f]=[6,8,11,12,v,s,2] at hw
        have hr := congrArg (fun L : List Nat => L.getLastD 0) hw
        dsimp only at hr
        rw [terminal_six_border a b c d e f hlo,hlow] at hr
        change (f+(e+(d+c/10)/10)/10)/10+(f+1)%10=2 at hr
        have hp := take_window_prefix closingEven [a,b,c,d,e,f] []
        rw [List.append_nil,hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f] 1=[6,8,11,12,v,s] := by
          simpa [closingEven,exitCarry] using hp.symm
        have hform := terminal_six_formula a b c d e f
        rw [hp',hlow] at hform
        change [12,v,s] =
          [(d+c/10)%10+(c+(d+(e+(f+1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+1)/10)%10] at hform
        simp only [List.cons.injEq] at hform
        have hpre := sixth_source_preimages c d e ((f+1)/10)
          hc hd he hfc hform.1.symm
        dsimp only at hpre
        rw [←hform.2.1] at hpre
        exact ⟨e,(d+c/10)/10,f,he,hld,hf,hpre,hform.2.2.1,hr⟩

/-- A complete six-cell root has one of two explicit terminal triples. -/
theorem literal_closing_prefix1736_width_six (P Z : List Nat) (w x y : Nat)
    (hw : w=0 ∨ w=1 ∨ w=2 ∨ w=10 ∨ w=11)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z [17,3,6,w,x,y]) :
    TerminalAllowed w x y := by
  have hlen := accepted_length closingOdd Z [17,3,6,w,x,y] (by decide) h75
  obtain ⟨D,rfl,bD,hcarry,wD⟩ :=
    literal_closing_prefix1736_cut P Z [w,x,y] h74 h75
  cases D with
  | nil => simp at hlen
  | cons v E =>
    cases E with
    | nil => simp at hlen
    | cons s F =>
      have hF : F=[] := by
        have hn : F.length=0 := by simpa using hlen.symm
        exact List.length_eq_zero.mp hn
      subst F
      have bv : v≤18 := bD v (by simp)
      have bs : s≤18 := bD s (by simp)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hcarry
      change (v+s/10)/10=1 at hcarry
      rw [aligned_cons] at wD
      simp only [List.cons_append,List.cons.injEq] at wD
      have hwOut : w=(v+1)%10+(v+s/10)%10 := wD.1
      have hports := sixth_fourth_ports v (s/10) bv (by omega) hcarry
      dsimp only at hports
      rw [←hwOut] at hports
      have hlow : (v+1)/10=1 := by
        rcases hw with rfl|rfl|rfl|rfl|rfl
        · have hv := (hports.1 rfl).1; omega
        · have hv := (hports.2.1 rfl).1; omega
        · have hv := (hports.2.2.1 rfl).1; omega
        · have hv := (hports.2.2.2.1 rfl).1; omega
        · have hv := (hports.2.2.2.2 rfl).1; omega
      have hreverse : s/10=reversePort w := by
        rcases hw with rfl|rfl|rfl|rfl|rfl
        · simpa [reversePort] using (hports.1 rfl).2
        · simpa [reversePort] using (hports.2.1 rfl).2
        · simpa [reversePort] using (hports.2.2.1 rfl).2
        · simpa [reversePort] using (hports.2.2.2.1 rfl).2
        · simpa [reversePort] using (hports.2.2.2.2 rfl).2
      have wE : [x,y]=NeutralRunInverse.aligned [s] 1 0++[4+exitCarry [s] 1] := by
        simpa only [exitCarry,hlow] using wD.2
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      have hx : x=(s+1)%10+s%10 := by simpa [exitCarry] using wE.1
      have hy : y=4+(s+1)/10 := by
        simpa [NeutralRunInverse.aligned,digits,exitCarry] using wE.2
      obtain ⟨e,l,f,he,hl,hf,hpre,hs,hborder⟩ :=
        phase74_six_cell_source_terminal P v s h74
      have heRules :
          (w=0 → e=1 ∨ e=10) ∧ (w=1 → e=2 ∨ e=11) ∧
          (w=2 → e=2 ∨ e=11) ∧ (w=10 → e=6 ∨ e=15) ∧
          (w=11 → e=7 ∨ e=16) :=
        ⟨fun h => hpre.1 (hports.1 h).1,
         fun h => hpre.2.1 (hports.2.1 h).1,
         fun h => hpre.2.1 (hports.2.2.1 h).1,
         fun h => hpre.2.2.1 (hports.2.2.2.1 h).1,
         fun h => hpre.2.2.2 (hports.2.2.2.2 h).1⟩
      have hc := terminal_six_relaxation w e l f hw heRules hl hf
      dsimp only at hc
      rw [←hs] at hc
      rw [hx,hy]
      exact hc hborder hreverse

#print axioms terminal_six_relaxation
#print axioms phase74_six_cell_source_terminal
#print axioms literal_closing_prefix1736_width_six
end N228ClosingPrefix173SixthSix
