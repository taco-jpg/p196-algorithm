import P196.N228ClosingPrefix17415.FourteenSuffix

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem phase75_prefix174151410_middle (Z T : List Nat)
    (h75 : Accept closingOdd Z (17::4::15::14::10::T)) :
    ∃ M, Z=6::8::12::7::7::5::M ∧ bounded M ∧
      exitCarry M.reverse 0=0 ∧
      T=NeutralRunInverse.aligned M 0 0++[4+exitCarry M 0] := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17415_cut Z (14::10::T) h75
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    have be := bD e (by simp)
    have bE : bounded E := fun x hx => bD x (by simp [hx])
    have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at gD
    rw [aligned_cons] at wD
    simp only [List.cons_append,List.cons.injEq] at wD
    have he : e=7 := by omega
    have hgE : exitCarry E.reverse 0=0 := by omega
    subst e
    have wE : 10::T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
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
      have hf : f=5 := by omega
      have hgF : exitCarry F.reverse 0=0 := by omega
      subst f
      refine ⟨F,rfl,bF,hgF,?_⟩
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wE.2

/-- The actual suffix has sixth and seventh coefficients. An even sixth
is less than the seventh plus2; an odd sixth forces the seventh at most17. -/
theorem literal_closing_prefix174151410_shape (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::15::14::10::T)) :
    ∃ w z U, T=w::z::U ∧ w≤18 ∧ z≤18 ∧
      (w%2=0 → w<z+2) ∧ (w%2=1 → z≤17) := by
  obtain ⟨M,rfl,bM,gM,wM⟩ := phase75_prefix174151410_middle Z T h75
  obtain ⟨A,F,_,_,hF⟩ := phase74_prefix6812775_suffix P M h74
  cases M with
  | nil => exact False.elim ((fourteen_ten_middle_nonempty F [] hF) rfl)
  | cons u V =>
    have bu := bM u (by simp)
    have bV : bounded V := fun x hx => bM x (by simp [hx])
    have hV := exit_bound V.reverse 0 (by decide) (by simpa [bounded] using bV)
    have hg : (u+exitCarry V.reverse 0)/10=0 := by
      simpa only [N152CarrySeparation.TerminalPrefixProduct.high_cons] using gM
    have hu9 : u≤9 := by omega
    have huDiv : u/10=0 := by omega
    cases V with
    | nil =>
      have hp := fourteen_ten_middle_pair F [u] u 2 [] hF rfl hu9
      have hu3 : u<3 := hp.2 (by rfl)
      have hT : T=[u%10+u%10,4] := by
        simpa [NeutralRunInverse.aligned,digits,exitCarry,huDiv] using wM
      refine ⟨u%10+u%10,4,[],hT,by omega,by decide,?_,?_⟩
      · intro _
        omega
      · intro _
        omega
    | cons v H =>
      have bv := bV v (by simp)
      have bH : bounded H := fun x hx => bV x (by simp [hx])
      let r : Nat := exitCarry H.reverse 0
      let k : Nat := exitCarry (v::H).reverse 0
      have hr : r≤1 := exit_bound H.reverse 0 (by decide)
        (by simpa [bounded] using bH)
      have hk : k≤1 := hV
      have hkr : k=(v+r)/10 := by
        dsimp [k,r]
        rw [N152CarrySeparation.TerminalPrefixProduct.high_cons]
      have hg0 : (u+k)/10=0 := hg
      let w : Nat := u%10+(u+k)%10
      let z : Nat := (v+u/10)%10+(v+r)%10
      let U := NeutralRunInverse.aligned H ((v+u/10)/10) 0++
        [4+exitCarry H ((v+u/10)/10)]
      have hT : T=w::z::U := by
        simpa only [w,z,U,k,r,aligned_cons,exitCarry,Nat.add_zero,
          List.cons_append] using wM
      have hw18 : w≤18 := by dsimp [w]; omega
      have hz18 : z≤18 := by
        have h1 := Nat.mod_lt (v+u/10) (by decide : 0<10)
        have h2 := Nat.mod_lt (v+r) (by decide : 0<10)
        dsimp [z]
        omega
      have hp := fourteen_ten_middle_pair F (u::v::H) u v (H++[2]) hF rfl hu9
      have hcarry : exitCarry (H++[2]).reverse 0=r := by
        simp [r,List.reverse_append,exit_append,exitCarry]
      refine ⟨w,z,U,hT,hw18,hz18,?_,?_⟩
      · intro heven
        have hk0 : k=0 := by dsimp [w] at heven; omega
        by_cases hr0 : r=0
        · have hstrict := hp.2 (hcarry.trans hr0)
          dsimp [w,z]
          omega
        · have hbound := hp.1
          dsimp [w,z]
          omega
      · intro hodd
        have hk1 : k=1 := by dsimp [w] at hodd; omega
        dsimp [z]
        omega

theorem first228_prefix174151410_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,15,14,10]++T) :
    ∃ w z U, T=w::z::U ∧ w≤18 ∧ z≤18 ∧
      (w%2=0 → w<z+2) ∧ (w%2=1 → z≤17) := by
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
  exact literal_closing_prefix174151410_shape (Q s) (Q (s+1)) T h74 h75

#print axioms phase75_prefix174151410_middle
#print axioms literal_closing_prefix174151410_shape
#print axioms first228_prefix174151410_shape
end N228ClosingPrefix17415
