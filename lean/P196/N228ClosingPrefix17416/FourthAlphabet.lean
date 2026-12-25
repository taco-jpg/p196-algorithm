import P196.N228ClosingPrefix174.First228

namespace N228ClosingPrefix17416
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem fourth_preimage_checked :
    ∀ s : Fin 2, ∀ d : Fin 19, ∀ p : Fin 2,
    let c : Nat := if s.val=0 then 5 else 14
    (d.val+c/10)%10+(c+(d.val+p.val)/10)%10=7 →
      d.val=2 ∨ d.val=11 := by
  decide +kernel

private theorem fourth_preimage (c d p : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (hp : p≤1)
    (hu : (d+c/10)%10+(c+(d+p)/10)%10=7) : d=2 ∨ d=11 := by
  rcases hc with rfl|rfl
  · exact fourth_preimage_checked ⟨0,by decide⟩ ⟨d,by omega⟩ ⟨p,by omega⟩ hu
  · exact fourth_preimage_checked ⟨1,by decide⟩ ⟨d,by omega⟩ ⟨p,by omega⟩ hu

private theorem following_upper (d e l p : Nat)
    (hd : d=2 ∨ d=11) (he : e≤18) (hp : p≤1) :
    (e+l)%10+(d+(e+p)/10)%10≤12 := by
  have hr : (e+l)%10<10 := Nat.mod_lt _ (by decide)
  have hq : (e+p)/10≤1 := by omega
  rcases hd with rfl|rfl <;> omega

private theorem even_five_formula (a b c d e k : Nat) :
    (prefixFrame closingEven [a,b,c,d,e] k).drop 3 =
      [(d+(c+(b+a/10)/10)/10)%10+
          (c+(d+(e+k)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+
          (d+(e+k)/10)%10] := by
  by_cases hg : (a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

/-- The bound uses the same actual phase74 source and its own suffix carry. -/
theorem phase74_prefix68127_next_upper (P T : List Nat) (s : Nat)
    (h : Accept closingEven P (6::8::12::7::s::T)) : s≤12 := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (7::s::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::12::7::s::T) (by decide) h
  cases A with
  | nil => simp at hlen
  | cons d D =>
    cases D with
    | nil => simp at hlen
    | cons e E =>
      have ha : a≤18 := h.1 a (by simp)
      have hb : b≤18 := h.1 b (by simp)
      have hd : d≤18 := h.1 d (by simp)
      have he : e≤18 := h.1 e (by simp)
      have hk : exitCarry E.reverse 1≤1 := exit_bound _ 1 (by decide)
        (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
      have hab : (b+a/10)/10≤1 := by omega
      have hlow : (c+(b+a/10)/10)/10=c/10 := by
        rcases hc with hc|hc <;> omega
      have hp := take_window_prefix closingEven [a,b,c,d,e] E
      have hw := h.2.2.1
      change frameWindow closingEven ([a,b,c,d,e]++E) =
        []++(6::8::12::7::s::T)++[2] at hw
      rw [hw] at hp
      have hp' : prefixFrame closingEven [a,b,c,d,e]
          (exitCarry E.reverse 1) = [6,8,12,7,s] := by
        simpa [closingEven] using hp.symm
      have hform := even_five_formula a b c d e (exitCarry E.reverse 1)
      rw [hp',hlow] at hform
      change [7,s] =
        [(d+c/10)%10+(c+(d+(e+exitCarry E.reverse 1)/10)/10)%10,
         (e+(d+c/10)/10)%10+(d+(e+exitCarry E.reverse 1)/10)%10]
        at hform
      simp only [List.cons.injEq] at hform
      have hpre := fourth_preimage c d ((e+exitCarry E.reverse 1)/10)
        hc hd (by omega) hform.1.symm
      have hnext := following_upper d e ((d+c/10)/10)
        (exitCarry E.reverse 1) hpre he hk
      rw [←hform.2.1] at hnext
      exact hnext

/-- Unlike the third15 cut, the actual suffix here has reverse carry one. -/
theorem phase75_prefix17416_cut (Z T : List Nat)
    (h75 : Accept closingOdd Z (17::4::16::T)) :
    ∃ D, Z=6::8::12::7::D ∧ bounded D ∧ exitCarry D.reverse 0=1 ∧
      T=NeutralRunInverse.aligned D 0 0++[4+exitCarry D 0] := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (17::4::16::T) h75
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
    have wt : 4::16::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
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
      have wT : 16::T=NeutralRunInverse.aligned C 1 0++[4+exitCarry C 1] := by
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
        have hgD : exitCarry D.reverse 0=1 := by omega
        subst d
        refine ⟨D,rfl,bD,hgD,?_⟩
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wT.2

/-- A physical fourth exists and is at most five or exactly nine.
This retains all finite tails and adds no width hypothesis. -/
theorem literal_closing_prefix17416_fourth (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::16::T)) :
    ∃ w U, T=w::U ∧ (w≤5 ∨ w=9) := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17416_cut Z T h75
  cases D with
  | nil => simp [exitCarry] at gD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    have he := phase74_prefix68127_next_upper P E e h74
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append] at wD
    cases T with
    | nil => simp at wD
    | cons w U =>
      simp only [List.cons.injEq] at wD
      refine ⟨w,U,rfl,?_⟩
      omega

theorem first228_prefix17416_fourth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,16]++T) :
    ∃ w U, T=w::U ∧ (w≤5 ∨ w=9) := by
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
  exact literal_closing_prefix17416_fourth (Q s) (Q (s+1)) T h74 h75

#print axioms phase74_prefix68127_next_upper
#print axioms phase75_prefix17416_cut
#print axioms literal_closing_prefix17416_fourth
#print axioms first228_prefix17416_fourth
end N228ClosingPrefix17416
