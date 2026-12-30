import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.ExtendedChain

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
open N228ClosingPrefix856EightEdges N228ClosingPrefix856TenEdges
open N228ClosingPrefix856TwelveEdges
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem table63 : tableFrame 63=f5 := rfl

private theorem phase63_head_data (P T : List Nat) (x : Nat)
    (h63 : Accept f5 P (x::T)) :
    ∃ a A, P=a::A ∧ bounded A ∧ a≤18 ∧
      exitCarry A.reverse 0≤1 ∧ (a+exitCarry A.reverse 0)/10=0 ∧
      (a+1)%10+(a+exitCarry A.reverse 0)%10=x := by
  obtain ⟨a,A,rfl⟩ : ∃ a A, P=a::A := by
    have hn := accepted_length f5 P (x::T) (by decide) h63
    cases P with
    | nil => simp at hn
    | cons a A => exact ⟨a,A,rfl⟩
  have ha : a≤18 := h63.1 a (by simp)
  have bA : bounded A := fun z hz => h63.1 z (by simp [hz])
  have hk : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hg := ((accept5 (a::A) (x::T)).mp h63).2.1
  rw [high_cons] at hg
  have hp := take_window_prefix f5 [a] A
  have hw := h63.2.2.1
  change frameWindow f5 ([a]++A)=[]++(x::T)++[10] at hw
  rw [hw] at hp
  have hp' : prefixFrame f5 [a] (exitCarry A.reverse 0)=[x] := by
    simpa [f5] using hp.symm
  have hf (k : Nat) : prefixFrame f5 [a] k =
      [(a+1)%10+(a+k)%10] := by
    simp [prefixFrame,f5,digits,exitCarry]
  rw [hf] at hp'
  simp only [List.cons.injEq] at hp'
  exact ⟨a,A,rfl,bA,ha,hk,hg,hp'.1⟩

private theorem phase63_nine_scalar (a k : Nat)
    (ha : a≤18) (hk : k≤1) (hgate : (a+k)/10=0)
    (h9 : (a+1)%10+(a+k)%10=9) :
    (a=4 ∧ k=0) ∨ (a=9 ∧ k=0) := by
  have ha9 : a≤9 := by omega
  by_cases he : a=9
  · exact Or.inr ⟨he,by omega⟩
  · have ha8 : a≤8 := by omega
    have hq : (a+1)/10=0 := by omega
    have hd1 := Nat.mod_add_div (a+1) 10
    have hd2 := Nat.mod_add_div (a+k) 10
    rw [hq] at hd1
    rw [hgate] at hd2
    exact Or.inl ⟨by omega,by omega⟩

private theorem phase63_eighteen_scalar (a k : Nat)
    (ha : a≤18) (hk : k≤1) (hgate : (a+k)/10=0)
    (h18 : (a+1)%10+(a+k)%10=18) :
    a=8 ∧ k=1 := by
  have ha9 : a≤9 := by omega
  by_cases he : a=9
  · have hk0 : k=0 := by omega
    subst a
    subst k
    simp at h18
  · have ha8 : a≤8 := by omega
    have hq : (a+1)/10=0 := by omega
    have hd1 := Nat.mod_add_div (a+1) 10
    have hd2 := Nat.mod_add_div (a+k) 10
    rw [hq] at hd1
    rw [hgate] at hd2
    exact ⟨by omega,by omega⟩

/-- The actual phase63 source of a phase64 head9 has head4 or9,
with reverse-input0 carry0 on its same physical remainder. -/
theorem phase63_head9_preimage (P T : List Nat)
    (h63 : Accept f5 P (9::T)) :
    ∃ A, bounded A ∧ exitCarry A.reverse 0=0 ∧
      (P=4::A ∨ P=9::A) := by
  obtain ⟨a,A,rfl,bA,ha,hk,hgate,h9⟩ := phase63_head_data P T 9 h63
  rcases phase63_nine_scalar a (exitCarry A.reverse 0) ha hk hgate h9 with
    ⟨rfl,hcarry⟩ | ⟨rfl,hcarry⟩
  · exact ⟨A,bA,hcarry,Or.inl rfl⟩
  · exact ⟨A,bA,hcarry,Or.inr rfl⟩

/-- The actual phase63 source of a phase64 head18 has head8 and
reverse-input0 carry1 on its same physical remainder. -/
theorem phase63_head18_preimage (P T : List Nat)
    (h63 : Accept f5 P (18::T)) :
    ∃ A, bounded A ∧ P=8::A ∧ exitCarry A.reverse 0=1 := by
  obtain ⟨a,A,rfl,bA,ha,hk,hgate,h18⟩ := phase63_head_data P T 18 h63
  obtain ⟨rfl,hcarry⟩ :=
    phase63_eighteen_scalar a (exitCarry A.reverse 0) ha hk hgate h18
  exact ⟨A,bA,rfl,hcarry⟩

/-- The whole leading pair8,5 retains correlated phase63 and64 alternatives
at each independent original root, including both physical suffix carries. -/
theorem first228_prefix85_phase63_sources (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::5::T) :
    ∃ A63 A64, bounded A63 ∧
      ((Q ((76*k.val+216)%228)=9::A64 ∧ exitCarry A64.reverse 1=0 ∧
        exitCarry A63.reverse 0=0 ∧
        (Q ((76*k.val+215)%228)=4::A63 ∨
         Q ((76*k.val+215)%228)=9::A63)) ∨
       (Q ((76*k.val+216)%228)=18::A64 ∧
        Q ((76*k.val+215)%228)=8::A63 ∧ exitCarry A63.reverse 0=1)) := by
  obtain ⟨A65,A66,h65,hcarry65,h66,h64⟩ :=
    first228_prefix85_phase64_65_66_sources Q h k T hroot
  let s : Nat := (76*k.val+215)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=63 := by dsimp [s]; omega
  have hr : (76*k.val+216)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he := hl s hs
  have h63' : Accept f5 (Q s) (Q (s+1)) := by
    simpa only [hm,table63,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he
  have h63 : Accept f5 (Q ((76*k.val+215)%228))
      (Q ((76*k.val+216)%228)) := by
    simpa only [hr] using h63'
  rcases h64 with ⟨A64,h64,hcarry64⟩ | ⟨A64,h64⟩
  · have ht : Accept f5 (Q ((76*k.val+215)%228)) (9::A64) := by
      simpa only [h64] using h63
    obtain ⟨A63,bA,hcarry,hcases⟩ :=
      phase63_head9_preimage (Q ((76*k.val+215)%228)) A64 ht
    exact ⟨A63,A64,bA,Or.inl ⟨h64,hcarry64,hcarry,hcases⟩⟩
  · have ht : Accept f5 (Q ((76*k.val+215)%228)) (18::A64) := by
      simpa only [h64] using h63
    obtain ⟨A63,bA,h63,hcarry⟩ :=
      phase63_head18_preimage (Q ((76*k.val+215)%228)) A64 ht
    exact ⟨A63,A64,bA,Or.inr ⟨h64,h63,hcarry⟩⟩

#print axioms phase63_head9_preimage
#print axioms phase63_head18_preimage
#print axioms first228_prefix85_phase63_sources
end N228ClosingPrefix85
