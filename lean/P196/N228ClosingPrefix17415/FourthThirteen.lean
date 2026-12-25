import P196.N228ClosingPrefix174.First228

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem preimages_checked :
    ∀ i : Fin 2, ∀ d e : Fin 19, ∀ p : Fin 2,
      let c := if i.val=0 then 5 else 14
      let u := (d.val+c/10)%10+(c+(d.val+(e.val+p.val)/10)/10)%10
      let v := (e.val+(d.val+c/10)/10)%10+(d.val+(e.val+p.val)/10)%10
      u=7 → v=6 → e.val=4 ∨ e.val=13 := by
  decide +kernel

private theorem preimages (c d e p : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hp : p≤1)
    (hu : (d+c/10)%10+(c+(d+(e+p)/10)/10)%10=7)
    (hv : (e+(d+c/10)/10)%10+(d+(e+p)/10)%10=6) :
    e=4 ∨ e=13 := by
  rcases hc with rfl|rfl
  · exact preimages_checked ⟨0,by decide⟩ ⟨d,by omega⟩
      ⟨e,by omega⟩ ⟨p,by omega⟩ hu hv
  · exact preimages_checked ⟨1,by decide⟩ ⟨d,by omega⟩
      ⟨e,by omega⟩ ⟨p,by omega⟩ hu hv

private theorem next_upper (e f l k : Nat)
    (he : e=4 ∨ e=13) (hf : f≤18) (hk : k≤1) :
    (f+(e+l)/10)%10+(e+(f+k)/10)%10≤14 := by
  have hq : (f+k)/10≤1 := by omega
  have hr : (f+(e+l)/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases he with rfl|rfl <;> omega

private theorem even_six_formula (a b c d e f k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e,f] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+(f+k)/10)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+(f+k)/10)/10)%10,
       (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+
          (e+(f+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

/-- This bound concerns one actual phase74 source and its actual suffix carry. -/
theorem phase74_prefix681276_next_upper (P T : List Nat) (s : Nat)
    (h : Accept closingEven P (6::8::12::7::6::s::T)) : s≤14 := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (7::6::s::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::12::7::6::s::T) (by decide) h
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
          []++(6::8::12::7::6::s::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse 1) = [6,8,12,7,6,s] := by
          simpa [closingEven] using hp.symm
        have hform := even_six_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [7,6,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        have hpre := preimages c d e ((f+exitCarry F.reverse 1)/10)
          hc hd he (by omega) hform.1.symm hform.2.1.symm
        have hnext := next_upper e f ((d+c/10)/10)
          (exitCarry F.reverse 1) hpre hf hk
        rw [←hform.2.2.1] at hnext
        exact hnext

theorem phase75_prefix17415_cut (Z T : List Nat)
    (h75 : Accept closingOdd Z (17::4::15::T)) :
    ∃ D, Z=6::8::12::7::D ∧ bounded D ∧ exitCarry D.reverse 0=0 ∧
      T=NeutralRunInverse.aligned D 0 0++[4+exitCarry D 0] := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (17::4::15::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun x hx => b x (by simp [hx])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=8 := by omega
    have hg : exitCarry A.reverse 0=1 := by omega
    subst a
    have wt : 4::15::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil => simp [exitCarry] at hg
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun x hx => bA x (by simp [hx])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=12 := by omega
      have hgC : exitCarry C.reverse 0=0 := by omega
      subst c
      have wT : 15::T=NeutralRunInverse.aligned C 1 0++[4+exitCarry C 1] := by
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2
      cases C with
      | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wT
      | cons d D =>
        have bd := bC d (by simp)
        have bD : bounded D := fun x hx => bC x (by simp [hx])
        have hD := exit_bound D.reverse 0 (by decide) (by simpa [bounded] using bD)
        rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgC
        rw [aligned_cons] at wT
        simp only [List.cons_append,List.cons.injEq] at wT
        have hd : d=7 := by omega
        have hgD : exitCarry D.reverse 0=0 := by omega
        subst d
        refine ⟨D,rfl,bD,hgD,?_⟩
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wT.2

/-- Closing edges force a physical fifth coefficient after17,4,15,13,
and bound it by nine, including every finite suffix and short-word case. -/
theorem literal_closing_prefix1741513_shape (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::15::13::T)) :
    ∃ w U, T=w::U ∧ w≤9 := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17415_cut Z (13::T) h75
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=6 := by omega
    have hgE : exitCarry E.reverse 0=1 := by omega
    subst e
    have wE : T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wD.2
    cases E with
    | nil => simp [exitCarry] at hgE
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      have hnext := phase74_prefix681276_next_upper P F f h74
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append] at wE
      cases T with
      | nil => simp at wE
      | cons w U =>
        simp only [List.cons.injEq] at wE
        exact ⟨w,U,rfl,by omega⟩

theorem first228_prefix1741513_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,15,13]++T) :
    ∃ w U, T=w::U ∧ w≤9 := by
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
  exact literal_closing_prefix1741513_shape (Q s) (Q (s+1)) T h74 h75

#print axioms phase74_prefix681276_next_upper
#print axioms phase75_prefix17415_cut
#print axioms literal_closing_prefix1741513_shape
#print axioms first228_prefix1741513_shape
end N228ClosingPrefix17415
