import P196.N228ClosingPrefix173.MinimumWidth

namespace N228ClosingPrefix173
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private def oneSourceThird (i : Fin 2) : Nat :=
  if i.val=0 then 4 else 13

private theorem one_preimages_checked :
    ∀ i : Fin 2, ∀ d e : Fin 19, ∀ p : Fin 2,
      let c := oneSourceThird i
      let u := (d.val+c/10)%10+(c+(d.val+(e.val+p.val)/10)/10)%10
      let v := (e.val+(d.val+c/10)/10)%10+(d.val+(e.val+p.val)/10)%10
      u=10 →
      (v=6 → e.val=0 ∨ (e.val=9 ∧ p.val=1)) ∧
      (v=7 → e.val=1 ∨ e.val=10) := by
  decide +kernel

private theorem one_preimages (c d e p : Nat)
    (hc : c=4 ∨ c=13) (hd : d≤18) (he : e≤18) (hp : p≤1)
    (hu : (d+c/10)%10+(c+(d+(e+p)/10)/10)%10=10) :
    let v := (e+(d+c/10)/10)%10+(d+(e+p)/10)%10
    (v=6 → e=0 ∨ (e=9 ∧ p=1)) ∧ (v=7 → e=1 ∨ e=10) := by
  rcases hc with rfl|rfl
  · exact one_preimages_checked ⟨0,by decide⟩ ⟨d,by omega⟩
      ⟨e,by omega⟩ ⟨p,by omega⟩ hu
  · exact one_preimages_checked ⟨1,by decide⟩ ⟨d,by omega⟩
      ⟨e,by omega⟩ ⟨p,by omega⟩ hu

private theorem one_next_bounds (e f l p : Nat) (hp : p≤1) :
    let s := (f+(e+l)/10)%10+(e+p)%10
    ((e=0 ∨ (e=9 ∧ p=1)) → s≤10) ∧
    ((e=1 ∨ e=10) → s≤11) := by
  have hm : (f+(e+l)/10)%10≤9 := by omega
  dsimp only
  constructor
  · intro he
    rcases he with he | ⟨he,hp1⟩
    · subst e
      omega
    · subst e
      subst p
      omega
  · intro he
    rcases he with he|he <;> subst e <;> omega

private theorem one_six_formula (a b c d e f k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

/-- The same phase74 source supplies both adjacent coefficients and its actual reverse suffix carry. -/
theorem phase74_prefix681110_next_bounds (P T : List Nat) (v s : Nat)
    (h : Accept closingEven P (6::8::11::10::v::s::T)) :
    (v=6 → s≤10) ∧ (v=7 → s≤11) := by
  obtain ⟨a,b,c,A,rfl,hc⟩ := phase74_prefix6811_source P (10::v::s::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::11::10::v::s::T) (by decide) h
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
          []++(6::8::11::10::v::s::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse 1) = [6,8,11,10,v,s] := by
          simpa [closingEven] using hp.symm
        have hform := one_six_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [10,v,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        have hpre := one_preimages c d e ((f+exitCarry F.reverse 1)/10)
          hc hd he (by omega) hform.1.symm
        dsimp only at hpre
        rw [←hform.2.1] at hpre
        have hnext := one_next_bounds e f ((d+c/10)/10)
          ((f+exitCarry F.reverse 1)/10) (by omega)
        dsimp only at hnext
        rw [←hform.2.2.1] at hnext
        exact ⟨fun hv => hnext.1 (hpre.1 hv),
          fun hv => hnext.2 (hpre.2 hv)⟩

private theorem third_one_ports_checked :
    ∀ d : Fin 15, ∀ h : Fin 2,
      (d.val+h.val)/10=1 →
      (d.val+1)%10+(d.val+h.val)%10=1 →
      d.val=10 ∧ h.val=0 := by
  decide +kernel

/-- The third output1 fixes the actual fourth middle coefficient10
and its remaining reverse carry0. -/
theorem literal_closing_prefix1731_cut (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::3::1::T)) :
    ∃ D, Z=6::8::11::10::D ∧ bounded D ∧
      exitCarry D.reverse 0=0 ∧
      T=NeutralRunInverse.aligned D 1 0++[4+exitCarry D 1] := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (17::3::1::T) h75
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
    have wt : 3::1::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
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
      have wT : 1::T=NeutralRunInverse.aligned C 1 0++[4+exitCarry C 1] := by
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
        obtain ⟨hd,hcarry⟩ := third_one_ports_checked ⟨d,by omega⟩
          ⟨exitCarry D.reverse 0,by omega⟩ hgC wT.1.symm
        change d=10 at hd
        subst d
        refine ⟨D,rfl,bD,hcarry,?_⟩
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wT.2

private theorem fourth_one_ports_checked :
    ∀ e : Fin 19, ∀ h : Fin 2, (e.val+h.val)/10=0 →
      let w := (e.val+1)%10+(e.val+h.val)%10
      (w=14 → e.val=6 ∧ h.val=1) ∧
      (w=16 → e.val=7 ∧ h.val=1) := by
  decide +kernel

private theorem one_fifth_output_checked :
    ∀ s : Fin 19, ∀ h : Fin 2,
      (s.val+h.val)/10=1 →
      let x := s.val%10+(s.val+h.val)%10
      (s.val≤10 → x=0 ∨ x=1 ∨ x=9) ∧
      (s.val≤11 → x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=9) := by
  decide +kernel

/-- Closing-only fifth-cell alphabets. The actual carry1 into the
sixth middle coefficient is retained; opening restrictions are separate. -/
theorem literal_closing_prefix1731_fifth (P Z T : List Nat) (w x : Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::3::1::w::x::T)) :
    (w=14 → x=0 ∨ x=1 ∨ x=9) ∧
    (w=16 → x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=9) := by
  obtain ⟨D,rfl,bD,hcarry,wD⟩ :=
    literal_closing_prefix1731_cut P Z (w::x::T) h74 h75
  cases D with
  | nil =>
    simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    have be : e≤18 := bD e (by simp)
    have bE : bounded E := fun y hy => bD y (by simp [hy])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hcarry
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have hports := fourth_one_ports_checked ⟨e,by omega⟩
      ⟨exitCarry E.reverse 0,by omega⟩ hcarry
    dsimp only at hports
    rw [←wD.1] at hports
    have wE : x::T=NeutralRunInverse.aligned E ((e+1)/10) 0++
        [4+exitCarry E ((e+1)/10)] := by
      simpa only [exitCarry] using wD.2
    cases E with
    | nil =>
      constructor
      · intro hw
        have hr := (hports.1 hw).2
        simp [exitCarry] at hr
      · intro hw
        have hr := (hports.2 hw).2
        simp [exitCarry] at hr
    | cons f F =>
      have bf : f≤18 := bE f (by simp)
      have bF : bounded F := fun y hy => bE y (by simp [hy])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      have hbounds := phase74_prefix681110_next_bounds P F e f h74
      simp only [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hports
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      have hx := wE.1
      constructor
      · intro hw
        obtain ⟨he,hrev⟩ := hports.1 hw
        subst e
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at hx
        rw [hx]
        exact (one_fifth_output_checked ⟨f,by omega⟩
          ⟨exitCarry F.reverse 0,by omega⟩ hrev).1 (hbounds.1 rfl)
      · intro hw
        obtain ⟨he,hrev⟩ := hports.2 hw
        subst e
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at hx
        rw [hx]
        exact (one_fifth_output_checked ⟨f,by omega⟩
          ⟨exitCarry F.reverse 0,by omega⟩ hrev).2 (hbounds.2 rfl)

private theorem one_actual_pair (Q : Nat → List Nat)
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

/-- The same two original incoming edges are used separately at all three
lap roots. No opening classifier or mass premise is assumed. -/
theorem first228_prefix1731_fifth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (w x : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,1,w,x]++T) :
    (w=14 → x=0 ∨ x=1 ∨ x=9) ∧
    (w=16 → x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=9) := by
  obtain ⟨P,Z,h74,h75⟩ := one_actual_pair Q h k
  rw [hroot] at h75
  exact literal_closing_prefix1731_fifth P Z T w x h74 h75

/-- Existing minimum width5 exposes a genuine fifth physical cell. -/
theorem first228_prefix17314_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,1,14]++T) :
    ∃ x U, T=x::U ∧ (x=0 ∨ x=1 ∨ x=9) := by
  have hw := first228_prefix173_minimum_width Q h k (1::14::T) hroot
  cases T with
  | nil => simp [hroot] at hw
  | cons x U =>
    exact ⟨x,U,rfl,(first228_prefix1731_fifth Q h k 14 x U hroot).1 rfl⟩

theorem first228_prefix17316_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,3,1,16]++T) :
    ∃ x U, T=x::U ∧ (x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=9) := by
  have hw := first228_prefix173_minimum_width Q h k (1::16::T) hroot
  cases T with
  | nil => simp [hroot] at hw
  | cons x U =>
    exact ⟨x,U,rfl,(first228_prefix1731_fifth Q h k 16 x U hroot).2 rfl⟩

/-- These literal controls retain every guard and physical border.
They are two-edge examples, not First228 witnesses. -/
theorem closing_fourteen_zero_control :
    Accept closingEven [1,7,4,6,0,9,9,10,1] [6,8,11,10,6,10,9,0,2] ∧
    Accept closingOdd [6,8,11,10,6,10,9,0,2] [17,3,1,14,0,9,1,4,4] := by
  constructor <;>
    simp [Accept,bounded,frameWindow,window,closingEven,closingOdd,digits,exitCarry]

theorem closing_sixteen_two_control :
    Accept closingEven [1,7,4,6,1,9,9,10,1] [6,8,11,10,7,11,9,0,2] ∧
    Accept closingOdd [6,8,11,10,7,11,9,0,2] [17,3,1,16,2,9,1,4,4] := by
  constructor <;>
    simp [Accept,bounded,frameWindow,window,closingEven,closingOdd,digits,exitCarry]

#print axioms phase74_prefix681110_next_bounds
#print axioms literal_closing_prefix1731_cut
#print axioms literal_closing_prefix1731_fifth
#print axioms first228_prefix1731_fifth
#print axioms first228_prefix17314_shape
#print axioms first228_prefix17316_shape
#print axioms closing_fourteen_zero_control
#print axioms closing_sixteen_two_control
end N228ClosingPrefix173
