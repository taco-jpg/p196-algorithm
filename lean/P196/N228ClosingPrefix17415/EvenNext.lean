import P196.N228ClosingPrefix17415.FourthThirteen

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private def evenSourceThird (i : Fin 2) : Nat :=
  if i.val=0 then 5 else 14

private theorem even_preimages_checked :
    ∀ i : Fin 2, ∀ d e : Fin 19, ∀ p : Fin 2,
      let c := evenSourceThird i
      let u := (d.val+c/10)%10+(c+(d.val+(e.val+p.val)/10)/10)%10
      let v := (e.val+(d.val+c/10)/10)%10+(d.val+(e.val+p.val)/10)%10
      u=7 → 2≤v → v≤9 → e.val+2=v ∨ e.val=v+7 := by
  decide +kernel

private theorem even_preimages (c d e p : Nat)
    (hc : c=5 ∨ c=14) (hd : d≤18) (he : e≤18) (hp : p≤1)
    (hu : (d+c/10)%10+(c+(d+(e+p)/10)/10)%10=7) :
    let v := (e+(d+c/10)/10)%10+(d+(e+p)/10)%10
    2≤v → v≤9 → e+2=v ∨ e=v+7 := by
  rcases hc with rfl|rfl
  · exact even_preimages_checked ⟨0,by decide⟩ ⟨d,by omega⟩
      ⟨e,by omega⟩ ⟨p,by omega⟩ hu
  · exact even_preimages_checked ⟨1,by decide⟩ ⟨d,by omega⟩
      ⟨e,by omega⟩ ⟨p,by omega⟩ hu

private theorem next_lower (e f l k v : Nat)
    (he : e≤18) (hf : f≤18) (hl : l≤1) (hk : k≤1)
    (hv : 2≤v) (hv9 : v≤9) (hp : e+2=v ∨ e=v+7) :
    v≤(f+(e+l)/10)%10+(e+(f+k)/10)%10+3 := by
  have hq : (f+k)/10≤1 := by omega
  have hr : v≤(e+(f+k)/10)%10+3 := by
    rcases hp with hp|hp <;> omega
  omega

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

/-- The adjacent middle coefficients share the same physical source and suffix carry. -/
theorem phase74_prefix68127_next_lower (P T : List Nat) (v s : Nat)
    (hv : 2≤v) (hv9 : v≤9)
    (h : Accept closingEven P (6::8::12::7::v::s::T)) : v≤s+3 := by
  obtain ⟨a,b,c,A,rfl,_,_,hc⟩ := phase74_prefix6812_source P (7::v::s::T) h
  have hlen := accepted_length closingEven (a::b::c::A)
    (6::8::12::7::v::s::T) (by decide) h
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
          []++(6::8::12::7::v::s::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,c,d,e,f]
            (exitCarry F.reverse 1) = [6,8,12,7,v,s] := by
          simpa [closingEven] using hp.symm
        have hform := even_six_formula a b c d e f (exitCarry F.reverse 1)
        rw [hp',hlow] at hform
        change [7,v,s] =
          [(d+c/10)%10+(c+(d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)%10,
           (e+(d+c/10)/10)%10+(d+(e+(f+exitCarry F.reverse 1)/10)/10)%10,
           (f+(e+(d+c/10)/10)/10)%10+(e+(f+exitCarry F.reverse 1)/10)%10]
          at hform
        simp only [List.cons.injEq] at hform
        have hpre := even_preimages c d e ((f+exitCarry F.reverse 1)/10)
          hc hd he (by omega) hform.1.symm
        dsimp only at hpre
        rw [←hform.2.1] at hpre
        have hnext := next_lower e f ((d+c/10)/10) (exitCarry F.reverse 1) v
          he hf hld hk hv hv9 (hpre hv hv9)
        rw [←hform.2.2.1] at hnext
        exact hnext

/-- An even fourth returned coefficient retains a zero reverse carry
in the same middle word. The terminal fifth value four is handled explicitly. -/
theorem literal_closing_prefix17415_even_next (P Z T : List Nat) (v w : Nat)
    (hv : 2≤v) (hv9 : v≤9) (hw : w≠4)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::15::(2*v)::w::T)) :
    2*v≤w+6 := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17415_cut Z ((2*v)::w::T) h75
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=v := by omega
    have hgE : exitCarry E.reverse 0=0 := by omega
    subst e
    have hvdiv : v/10=0 := by omega
    have wE : w::T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
      simpa only [exitCarry,Nat.add_zero,hvdiv] using wD.2
    cases E with
    | nil =>
      have hw4 : w=4 := by
        simpa [NeutralRunInverse.aligned,digits,exitCarry] using
          congrArg (fun A : List Nat => A.headD 0) wE
      exact False.elim (hw hw4)
    | cons f F =>
      have bf := bE f (by simp)
      have bF : bounded F := fun x hx => bE x (by simp [hx])
      have hF := exit_bound F.reverse 0 (by decide) (by simpa [bounded] using bF)
      have hnext := phase74_prefix68127_next_lower P F v f hv hv9 h74
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgE
      rw [aligned_cons] at wE
      simp only [List.cons_append,List.cons.injEq] at wE
      omega

theorem first228_prefix17415_even_next (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (v w : Nat) (T : List Nat)
    (hv : 2≤v) (hv9 : v≤9) (hw : w≠4)
    (hroot : Q (76*k.val)=[17,4,15,2*v,w]++T) : 2*v≤w+6 := by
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
  exact literal_closing_prefix17415_even_next (Q s) (Q (s+1)) T v w hv hv9 hw h74 h75

#print axioms phase74_prefix68127_next_lower
#print axioms literal_closing_prefix17415_even_next
#print axioms first228_prefix17415_even_next
end N228ClosingPrefix17415
