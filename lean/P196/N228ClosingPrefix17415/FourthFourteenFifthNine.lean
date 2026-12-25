import P196.N228ClosingPrefix17415.FourteenSuffix

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem phase75_prefix17415149_middle (Z T : List Nat)
    (h75 : Accept closingOdd Z (17::4::15::14::9::T)) :
    ∃ M, Z=6::8::12::7::7::4::M ∧ bounded M ∧
      exitCarry M.reverse 0=1 ∧
      T=NeutralRunInverse.aligned M 0 0++[4+exitCarry M 0] := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17415_cut Z (14::9::T) h75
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
    have wE : 9::T=NeutralRunInverse.aligned E 0 0++[4+exitCarry E 0] := by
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
      have hf : f=4 := by omega
      have hgF : exitCarry F.reverse 0=1 := by omega
      subst f
      refine ⟨F,rfl,bF,hgF,?_⟩
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wE.2

/-- The same physical suffix has sixth at most17. If the sixth is even,
the seventh is9 or is strictly larger than the sixth. -/
theorem literal_closing_prefix17415149_shape (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::15::14::9::T)) :
    ∃ w z U, T=w::z::U ∧ w≤17 ∧ z≤18 ∧
      (w%2=0 → z=9 ∨ w<z) := by
  obtain ⟨M,rfl,bM,gM,wM⟩ := phase75_prefix17415149_middle Z T h75
  obtain ⟨A,F,L,_,_,bF,hF,hw⟩ := phase74_prefix6812774_suffix P M h74
  cases M with
  | nil => simp [exitCarry] at gM
  | cons u V =>
    have bu := bM u (by simp)
    have bV : bounded V := fun x hx => bM x (by simp [hx])
    cases V with
    | nil =>
      have huDiv : u/10=1 := by simpa [exitCarry] using gM
      have hu10 : 10≤u := by omega
      have hn := fourteen_nine_middle_next F L u [] bF hF hu10 hw
      have hu12 : u≤12 := by simpa using hn
      have hT : T=[u%10+u%10,5] := by
        simpa [NeutralRunInverse.aligned,digits,exitCarry,huDiv] using wM
      refine ⟨u%10+u%10,5,[],hT,by omega,by decide,?_⟩
      intro _
      right
      omega
    | cons v H =>
      have bv := bV v (by simp)
      have bH : bounded H := fun x hx => bV x (by simp [hx])
      let r : Nat := exitCarry H.reverse 0
      let k : Nat := exitCarry (v::H).reverse 0
      have hr : r≤1 := exit_bound H.reverse 0 (by decide)
        (by simpa [bounded] using bH)
      have hk : k≤1 := exit_bound (v::H).reverse 0 (by decide)
        (by
          intro x hx
          exact bV x (List.mem_reverse.mp hx))
      have hkr : k=(v+r)/10 := by
        dsimp [k,r]
        rw [N152CarrySeparation.TerminalPrefixProduct.high_cons]
      have hg : (u+k)/10=1 := by
        simpa only [k,N152CarrySeparation.TerminalPrefixProduct.high_cons] using gM
      let w : Nat := u%10+(u+k)%10
      let z : Nat := (v+u/10)%10+(v+r)%10
      let U := NeutralRunInverse.aligned H ((v+u/10)/10) 0++
        [4+exitCarry H ((v+u/10)/10)]
      have hT : T=w::z::U := by
        simpa only [w,z,U,k,r,aligned_cons,exitCarry,Nat.add_zero,
          List.cons_append] using wM
      have hw17 : w≤17 := by dsimp [w]; omega
      have hz18 : z≤18 := by
        have h1 := Nat.mod_lt (v+u/10) (by decide : 0<10)
        have h2 := Nat.mod_lt (v+r) (by decide : 0<10)
        dsimp [z]
        omega
      refine ⟨w,z,U,hT,hw17,hz18,?_⟩
      intro heven
      have hk0 : k=0 := by dsimp [w] at heven; omega
      have hu10 : 10≤u := by omega
      have huDiv : u/10=1 := by omega
      have hv9 : v≤9 := by omega
      have hn := fourteen_nine_middle_next F L u (v::H) bF hF hu10 hw
      have huv : u≤v+10 := by simpa using hn
      by_cases hv : v=9
      · left
        dsimp [z]
        omega
      · right
        dsimp [w,z]
        omega

theorem first228_prefix17415149_shape (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,15,14,9]++T) :
    ∃ w z U, T=w::z::U ∧ w≤17 ∧ z≤18 ∧
      (w%2=0 → z=9 ∨ w<z) := by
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
  exact literal_closing_prefix17415149_shape (Q s) (Q (s+1)) T h74 h75

#print axioms phase75_prefix17415149_middle
#print axioms literal_closing_prefix17415149_shape
#print axioms first228_prefix17415149_shape
end N228ClosingPrefix17415
