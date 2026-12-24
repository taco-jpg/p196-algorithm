import P196.N228ClosingPrefix173.MinimumWidth

namespace N228ClosingPrefix173
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private def fifthSourceThird (i : Fin 2) : Nat :=
  if i.val=0 then 4 else 13

private theorem fifth_preimages_checked :
    ∀ i : Fin 2, ∀ d e : Fin 19, ∀ p : Fin 2,
      let c := fifthSourceThird i
      let u := (d.val+c/10)%10+(c+(d.val+(e.val+p.val)/10)/10)%10
      let v := (e.val+(d.val+c/10)/10)%10+(d.val+(e.val+p.val)/10)%10
      u=12 →
      (v=9 → e.val=1 ∨ e.val=10) ∧
      (v=10 → e.val=2 ∨ e.val=11) ∧
      (v=14 → e.val=6 ∨ e.val=15) ∧
      (v=15 → e.val=7 ∨ e.val=16) := by
  decide +kernel

private theorem fifth_preimages (c d e p : Nat)
    (hc : c=4 ∨ c=13) (hd : d≤18) (he : e≤18) (hp : p≤1)
    (hu : (d+c/10)%10+(c+(d+(e+p)/10)/10)%10=12) :
    let v := (e+(d+c/10)/10)%10+(d+(e+p)/10)%10
    (v=9 → e=1 ∨ e=10) ∧ (v=10 → e=2 ∨ e=11) ∧
    (v=14 → e=6 ∨ e=15) ∧ (v=15 → e=7 ∨ e=16) := by
  rcases hc with rfl|rfl
  · exact fifth_preimages_checked ⟨0,by decide⟩ ⟨d,by omega⟩
      ⟨e,by omega⟩ ⟨p,by omega⟩ hu
  · exact fifth_preimages_checked ⟨1,by decide⟩ ⟨d,by omega⟩
      ⟨e,by omega⟩ ⟨p,by omega⟩ hu

private theorem fifth_next_checked :
    ∀ e f : Fin 19, ∀ l k : Fin 2,
      let s := (f.val+(e.val+l.val)/10)%10+(e.val+(f.val+k.val)/10)%10
      ((e.val=1 ∨ e.val=10) → s≤11) ∧
      ((e.val=2 ∨ e.val=11) → 1≤s ∧ s≤12) ∧
      ((e.val=6 ∨ e.val=15) → s≤16) ∧
      ((e.val=7 ∨ e.val=16) → 6≤s) := by
  decide +kernel

private theorem fifth_six_formula (a b c d e f k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

/-- The same phase74 source determines both adjacent middle coefficients
and the suffix carry entering its sixth physical coefficient. -/
theorem phase74_prefix681112_next_bounds (P T : List Nat) (v s : Nat)
    (h : Accept closingEven P (6::8::11::12::v::s::T)) :
    (v=9 → s≤11) ∧ (v=10 → 1≤s ∧ s≤12) ∧
    (v=14 → s≤16) ∧ (v=15 → 6≤s) := by
  obtain ⟨a,b,c,A,rfl,hc⟩ := phase74_prefix6811_source P (12::v::s::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::11::12::v::s::T) (by decide) h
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
          []++(6::8::11::12::v::s::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse 1) = [6,8,11,12,v,s] := by
          simpa [closingEven] using hp.symm
        have hform := fifth_six_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [12,v,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        have hpre := fifth_preimages c d e ((f+exitCarry F.reverse 1)/10)
          hc hd he (by omega) hform.1.symm
        dsimp only at hpre
        rw [←hform.2.1] at hpre
        have hnext := fifth_next_checked ⟨e,by omega⟩ ⟨f,by omega⟩
          ⟨(d+c/10)/10,by omega⟩ ⟨exitCarry F.reverse 1,by omega⟩
        dsimp only at hnext
        rw [←hform.2.2.1] at hnext
        exact ⟨fun hv => hnext.1 (hpre.1 hv),
          fun hv => hnext.2.1 (hpre.2.1 hv),
          fun hv => hnext.2.2.1 (hpre.2.2.1 hv),
          fun hv => hnext.2.2.2 (hpre.2.2.2 hv)⟩

private theorem fifth_five_formula (a b c d e k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+(c+(d+(e+k)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+(d+(e+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

private theorem fifth_five_border (a b c d e : Nat)
    (hl : (e+(d+(c+(b+a/10)/10)/10)/10)/10≤1) :
    (frameWindow closingEven [a,b,c,d,e]).getLastD 0 =
      (e+(d+(c+(b+a/10)/10)/10)/10)/10+(e+1)%10 := by
  have hcases : (e+(d+(c+(b+a/10)/10)/10)/10)/10=0 ∨
      (e+(d+(c+(b+a/10)/10)/10)/10)/10=1 := by omega
  rcases hcases with hl0|hl1 <;>
    by_cases hg : (a+(b+(c+(d+(e+1)/10)/10)/10)/10)/10=0
  all_goals simp [frameWindow,window,closingEven,digits,exitCarry, *]

private theorem fifth_five_last_checked :
    ∀ i : Fin 2, ∀ d e : Fin 19,
      let c := fifthSourceThird i
      (d.val+c/10)%10+(c+(d.val+(e.val+1)/10)/10)%10=12 →
      (e.val+(d.val+c/10)/10)/10+(e.val+1)%10=2 →
      (e.val+(d.val+c/10)/10)%10+(d.val+(e.val+1)/10)%10=9 := by
  decide +kernel

/-- The genuine even right border is essential in this five-cell case. -/
theorem phase74_five_cell681112_last (P : List Nat) (v : Nat)
    (h : Accept closingEven P [6,8,11,12,v]) : v=9 := by
  obtain ⟨a,b,c,A,rfl,hc⟩ := phase74_prefix6811_source P [12,v] h
  have hlen := accepted_length closingEven (a::b::c::A)
    [6,8,11,12,v] (by decide) h
  cases A with
  | nil => simp at hlen
  | cons d D =>
    cases D with
    | nil => simp at hlen
    | cons e E =>
      have hE : E=[] := by
        have hn : E.length=0 := by simpa using hlen.symm
        exact List.length_eq_zero.mp hn
      subst E
      have ha : a≤18 := h.1 a (by simp)
      have hb : b≤18 := h.1 b (by simp)
      have hd : d≤18 := h.1 d (by simp)
      have he : e≤18 := h.1 e (by simp)
      have hab : (b+a/10)/10≤1 := by omega
      have hlow : (c+(b+a/10)/10)/10=c/10 := by
        rcases hc with hc|hc <;> omega
      have hlo := exit_bound [a,b,c,d,e] 0 (by decide) h.1
      change (e+(d+(c+(b+a/10)/10)/10)/10)/10≤1 at hlo
      have hw := h.2.2.1
      change frameWindow closingEven [a,b,c,d,e]=[6,8,11,12,v,2] at hw
      have hr := congrArg (fun L : List Nat => L.getLastD 0) hw
      dsimp only at hr
      rw [fifth_five_border a b c d e hlo,hlow] at hr
      change (e+(d+c/10)/10)/10+(e+1)%10=2 at hr
      have hp := take_window_prefix closingEven [a,b,c,d,e] []
      rw [List.append_nil,hw] at hp
      have hp' : prefixFrame closingEven [a,b,c,d,e] 1=[6,8,11,12,v] := by
        simpa [closingEven,exitCarry] using hp.symm
      have hform := fifth_five_formula a b c d e 1
      rw [hp',hlow] at hform
      change [12,v]=[(d+c/10)%10+(c+(d+(e+1)/10)/10)%10,
        (e+(d+c/10)/10)%10+(d+(e+1)/10)%10] at hform
      simp only [List.cons.injEq] at hform
      refine hform.2.1.trans ?_
      rcases hc with rfl|rfl
      · exact fifth_five_last_checked ⟨0,by decide⟩ ⟨d,by omega⟩
          ⟨e,by omega⟩ hform.1.symm hr
      · exact fifth_five_last_checked ⟨1,by decide⟩ ⟨d,by omega⟩
          ⟨e,by omega⟩ hform.1.symm hr

private theorem third_six_ports_checked :
    ∀ d : Fin 15, ∀ h : Fin 2,
      (d.val+h.val)/10=1 →
      (d.val+1)%10+(d.val+h.val)%10=6 →
      d.val=12 ∧ h.val=1 := by
  decide +kernel

/-- The third output6 fixes the actual shared fourth middle coefficient12
and its actual remaining reverse carry1. -/
theorem literal_closing_prefix1736_cut (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::3::6::T)) :
    ∃ D, Z=6::8::11::12::D ∧ bounded D ∧
      exitCarry D.reverse 0=1 ∧
      T=NeutralRunInverse.aligned D 1 0++[4+exitCarry D 1] := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (17::3::6::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun y hy => b y (by simp [hy])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=8 := by omega
    have hg : exitCarry A.reverse 0=1 := by omega
    subst a
    have wt : 3::6::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil => simp [exitCarry] at hg
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun y hy => bA y (by simp [hy])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=11 := by omega
      have hgC : exitCarry C.reverse 0=1 := by omega
      subst c
      have wT : 6::T=NeutralRunInverse.aligned C 1 0++[4+exitCarry C 1] := by
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2
      cases C with
      | nil => simp [exitCarry] at hgC
      | cons d D =>
        have bd : d≤14 := phase74_prefix6811_fourth_bound P D d h74
        have bD : bounded D := fun y hy => bC y (by simp [hy])
        have hD := exit_bound D.reverse 0 (by decide) (by simpa [bounded] using bD)
        rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgC
        rw [aligned_cons] at wT
        simp only [List.cons_append,List.cons.injEq] at wT
        obtain ⟨hd,hcarry⟩ := third_six_ports_checked ⟨d,by omega⟩
          ⟨exitCarry D.reverse 0,by omega⟩ hgC wT.1.symm
        change d=12 at hd
        subst d
        refine ⟨D,rfl,bD,hcarry,?_⟩
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wT.2

/-- Five cells would put9 at the middle word's right end, whose reverse
carry0 contradicts the carry1 required by the same odd closing edge. -/
theorem literal_closing_prefix1736_minimum_width (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::3::6::T)) :
    6≤(17::3::6::T).length := by
  have hlen := accepted_length closingOdd Z (17::3::6::T) (by decide) h75
  obtain ⟨D,rfl,bD,hcarry,_⟩ := literal_closing_prefix1736_cut P Z T h74 h75
  cases D with
  | nil => simp [exitCarry] at hcarry
  | cons e E =>
    cases E with
    | nil =>
      have he := phase74_five_cell681112_last P e h74
      subst e
      simp [exitCarry] at hcarry
    | cons f F =>
      simp only [List.length_cons] at hlen ⊢
      omega

private theorem fourth_six_ports_checked :
    ∀ e : Fin 19, ∀ h : Fin 2, (e.val+h.val)/10=1 →
      let w := (e.val+1)%10+(e.val+h.val)%10
      (w=0 → e.val=9 ∧ h.val=1) ∧
      (w=1 → e.val=10 ∧ h.val=0) ∧
      (w=2 → e.val=10 ∧ h.val=1) ∧
      (w=10 → e.val=14 ∧ h.val=1) ∧
      (w=11 → e.val=15 ∧ h.val=0) := by
  decide +kernel

private theorem fifth_output_checked :
    ∀ s : Fin 19, ∀ h : Fin 2,
      let x := (s.val+1)%10+(s.val+h.val)%10
      ((s.val+h.val)/10=1 → s.val≤11 → x≤4) ∧
      ((s.val+h.val)/10=0 → 1≤s.val → 3≤x) ∧
      ((s.val+h.val)/10=1 → s.val≤12 → x≤6) ∧
      ((s.val+h.val)/10=1 → s.val≤16 → x≤14) ∧
      ((s.val+h.val)/10=0 → 6≤s.val → x=9 ∨ 13≤x) := by
  decide +kernel

/-- Five explicit fourth-coefficient implications use only the two actual
incoming edges. No opening classifier or repeated-lap premise is used. -/
theorem literal_closing_prefix1736_fifth (P Z T : List Nat) (w x : Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::3::6::w::x::T)) :
    (w=0 → x≤4) ∧ (w=1 → 3≤x) ∧ (w=2 → x≤6) ∧
    (w=10 → x≤14) ∧ (w=11 → x=9 ∨ 13≤x) := by
  obtain ⟨D,rfl,bD,hcarry,wD⟩ :=
    literal_closing_prefix1736_cut P Z (w::x::T) h74 h75
  cases D with
  | nil => simp [exitCarry] at hcarry
  | cons e E =>
    have be : e≤18 := bD e (by simp)
    have bE : bounded E := fun y hy => bD y (by simp [hy])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hcarry
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have hports := fourth_six_ports_checked ⟨e,by omega⟩
      ⟨exitCarry E.reverse 0,by omega⟩ hcarry
    dsimp only at hports
    rw [←wD.1] at hports
    have wE : x::T=NeutralRunInverse.aligned E ((e+1)/10) 0++
        [4+exitCarry E ((e+1)/10)] := by
      simpa only [exitCarry] using wD.2
    cases E with
    | nil =>
      have he := phase74_five_cell681112_last P e h74
      subst e
      simp [exitCarry] at hcarry
    | cons f F =>
      have bf : f≤18 := bE f (by simp)
      have bF : bounded F := fun y hy => bE y (by simp [hy])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      have hbounds := phase74_prefix681112_next_bounds P F e f h74
      simp only [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hports
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      have hx := wE.1
      refine ⟨?_,?_,?_,?_,?_⟩
      · intro hw
        obtain ⟨he,hrev⟩ := hports.1 hw
        subst e
        simp only [Nat.reduceAdd,Nat.reduceDiv] at hx
        rw [hx]
        exact (fifth_output_checked ⟨f,by omega⟩
          ⟨exitCarry F.reverse 0,by omega⟩).1 hrev (hbounds.1 rfl)
      · intro hw
        obtain ⟨he,hrev⟩ := hports.2.1 hw
        subst e
        simp only [Nat.reduceAdd,Nat.reduceDiv] at hx
        rw [hx]
        exact (fifth_output_checked ⟨f,by omega⟩
          ⟨exitCarry F.reverse 0,by omega⟩).2.1 hrev (hbounds.2.1 rfl).1
      · intro hw
        obtain ⟨he,hrev⟩ := hports.2.2.1 hw
        subst e
        simp only [Nat.reduceAdd,Nat.reduceDiv] at hx
        rw [hx]
        exact (fifth_output_checked ⟨f,by omega⟩
          ⟨exitCarry F.reverse 0,by omega⟩).2.2.1 hrev (hbounds.2.1 rfl).2
      · intro hw
        obtain ⟨he,hrev⟩ := hports.2.2.2.1 hw
        subst e
        simp only [Nat.reduceAdd,Nat.reduceDiv] at hx
        rw [hx]
        exact (fifth_output_checked ⟨f,by omega⟩
          ⟨exitCarry F.reverse 0,by omega⟩).2.2.2.1 hrev (hbounds.2.2.1 rfl)
      · intro hw
        obtain ⟨he,hrev⟩ := hports.2.2.2.2 hw
        subst e
        simp only [Nat.reduceAdd,Nat.reduceDiv] at hx
        rw [hx]
        exact (fifth_output_checked ⟨f,by omega⟩
          ⟨exitCarry F.reverse 0,by omega⟩).2.2.2.2 hrev (hbounds.2.2.2 rfl)

private theorem fifth_actual_pair (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    ∃ P Z, Accept closingEven P Z ∧ Accept closingOdd Z (Q (76*k.val)) := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  refine ⟨Q s,Q (s+1),?_,?_⟩
  · simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  · have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz] using he1

/-- The incoming edges226/227,74/75,150/151 are used separately. -/
theorem first228_prefix1736_minimum_width (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=17::3::6::T) :
    6≤(Q (76*k.val)).length := by
  obtain ⟨P,Z,h74,h75⟩ := fifth_actual_pair Q h k
  rw [hroot] at h75 ⊢
  exact literal_closing_prefix1736_minimum_width P Z T h74 h75

/-- Conditional fifth-cell restrictions require no width or mass premise.
The fourth coefficient is explicit; the pending nine-pair classifier is
not imported or assumed. All remaining coefficients are arbitrary. -/
theorem first228_prefix1736_fifth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (w x : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,6,w,x]++T) :
    (w=0 → x≤4) ∧ (w=1 → 3≤x) ∧ (w=2 → x≤6) ∧
    (w=10 → x≤14) ∧ (w=11 → x=9 ∨ 13≤x) := by
  obtain ⟨P,Z,h74,h75⟩ := fifth_actual_pair Q h k
  rw [hroot] at h75
  exact literal_closing_prefix1736_fifth P Z T w x h74 h75

#print axioms phase74_prefix681112_next_bounds
#print axioms phase74_five_cell681112_last
#print axioms literal_closing_prefix1736_cut
#print axioms literal_closing_prefix1736_minimum_width
#print axioms literal_closing_prefix1736_fifth
#print axioms first228_prefix1736_minimum_width
#print axioms first228_prefix1736_fifth

/-- Public reuse of the already checked adjacent preimage theorem. -/
theorem sixth_source_preimages (c d e p : Nat)
    (hc : c=4 ∨ c=13) (hd : d≤18) (he : e≤18) (hp : p≤1)
    (hu : (d+c/10)%10+(c+(d+(e+p)/10)/10)%10=12) :
    let v := (e+(d+c/10)/10)%10+(d+(e+p)/10)%10
    (v=9 → e=1 ∨ e=10) ∧ (v=10 → e=2 ∨ e=11) ∧
    (v=14 → e=6 ∨ e=15) ∧ (v=15 → e=7 ∨ e=16) :=
  fifth_preimages c d e p hc hd he hp hu

/-- Public reuse of the same actual reverse-carry ports. -/
theorem sixth_fourth_ports (e h : Nat) (he : e≤18) (hh : h≤1)
    (hcarry : (e+h)/10=1) :
    let w := (e+1)%10+(e+h)%10
    (w=0 → e=9 ∧ h=1) ∧ (w=1 → e=10 ∧ h=0) ∧
    (w=2 → e=10 ∧ h=1) ∧ (w=10 → e=14 ∧ h=1) ∧
    (w=11 → e=15 ∧ h=0) :=
  fourth_six_ports_checked ⟨e,by omega⟩ ⟨h,by omega⟩ hcarry

/-- Incoming pairs are taken independently at each original root. -/
theorem sixth_six_actual_pair (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    ∃ P Z, Accept closingEven P Z ∧ Accept closingOdd Z (Q (76*k.val)) :=
  fifth_actual_pair Q h k

#print axioms sixth_source_preimages
#print axioms sixth_fourth_ports
#print axioms sixth_six_actual_pair
end N228ClosingPrefix173
