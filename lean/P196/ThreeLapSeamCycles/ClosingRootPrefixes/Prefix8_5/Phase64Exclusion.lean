import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.TwelveEdges.Core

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

private theorem phase64_pair_formula (a b k : Nat) :
    prefixFrame closing64 [a,b] k =
      [a%10+(if (a+(b+k)/10)/10=0 then 3 else 4),
       (b+a/10)%10+(a+(b+k)/10)%10] := by
  by_cases hq : (a+(b+k)/10)/10=0 <;>
    simp [prefixFrame,closing64,digits,exitCarry,hq]

private theorem phase64_three_formula (a b c k : Nat) :
    prefixFrame closing64 [a,b,c] k =
      [a%10+(if (a+(b+(c+k)/10)/10)/10=0 then 3 else 4),
       (b+a/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+a/10)/10)%10+(b+(c+k)/10)%10] := by
  by_cases hq : (a+(b+(c+k)/10)/10)/10=0 <;>
    simp [prefixFrame,closing64,digits,exitCarry,hq]

private theorem phase64_pair14_scalar (a b k : Nat)
    (ha : a=9 ∨ a=18) (hb : b≤18) (hk : k≤1)
    (h1 : a%10+(if (a+(b+k)/10)/10=0 then 3 else 4)=12)
    (h2 : (b+a/10)%10+(a+(b+k)/10)%10=14) :
    b=5 ∨ b=14 := by
  have hq : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  rcases ha with rfl | rfl <;> rcases hq with hq | hq
  · simp [hq] at h2
    left
    omega
  · simp [hq] at h1
  · simp [hq] at h2
    have hb9 : b≤9 := by omega
    have hd := Nat.mod_add_div (b+1) 10
    have hl : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
    rcases hl with hz | ho
    · rw [hz] at hd
      left
      omega
    · rw [ho] at hd
      omega
  · simp [hq] at h2
    have hl : (b+1)/10=1 := by omega
    have hd := Nat.mod_add_div (b+1) 10
    rw [hl] at hd
    right
    omega

/-- After the actual phase64 prefix12,14, the next output coefficient
is at most15. No prefix is substituted for the remaining physical word. -/
theorem phase64_prefix1214_third_bound (P T : List Nat) (x : Nat)
    (h64 : Accept closing64 P (12::14::x::T)) : x≤15 := by
  have hh : ∃ a A, P=a::A ∧ (a=9 ∨ a=18) := by
    rcases phase64_head12_preimage P (14::x::T) h64 with
      ⟨A,hP,hcarry⟩ | ⟨A,hP⟩
    · exact ⟨9,A,hP,Or.inl rfl⟩
    · exact ⟨18,A,hP,Or.inr rfl⟩
  obtain ⟨a,A,rfl,ha⟩ := hh
  obtain ⟨b,c,F,rfl⟩ : ∃ b c F, A=b::c::F := by
    have hn := accepted_length closing64 (a::A) (12::14::x::T) (by decide) h64
    cases A with
    | nil => simp at hn
    | cons b A =>
      cases A with
      | nil => simp at hn
      | cons c F => exact ⟨b,c,F,rfl⟩
  have hb : b≤18 := h64.1 b (by simp)
  have hc : c≤18 := h64.1 c (by simp)
  have bCF : bounded (c::F) := fun z hz =>
    h64.1 z (List.mem_cons_of_mem a (List.mem_cons_of_mem b hz))
  have bF : bounded F := fun z hz =>
    bCF z (List.mem_cons_of_mem c hz)
  have hk2 : exitCarry (c::F).reverse 1≤1 :=
    exit_bound (c::F).reverse 1 (by decide)
      (fun z hz => bCF z (List.mem_reverse.mp hz))
  have hk3 : exitCarry F.reverse 1≤1 :=
    exit_bound F.reverse 1 (by decide)
      (fun z hz => bF z (List.mem_reverse.mp hz))
  have hp2 := take_window_prefix closing64 [a,b] (c::F)
  have hw2 := h64.2.2.1
  change frameWindow closing64 ([a,b]++(c::F))=[]++(12::14::x::T)++[2] at hw2
  rw [hw2] at hp2
  have hp2' : prefixFrame closing64 [a,b]
      (exitCarry (c::F).reverse 1)=[12,14] := by
    simpa [closing64] using hp2.symm
  rw [phase64_pair_formula] at hp2'
  simp only [List.cons.injEq] at hp2'
  have hbcases := phase64_pair14_scalar a b (exitCarry (c::F).reverse 1)
    ha hb hk2 hp2'.1 hp2'.2.1
  have hp3 := take_window_prefix closing64 [a,b,c] F
  have hw3 := h64.2.2.1
  change frameWindow closing64 ([a,b,c]++F)=[]++(12::14::x::T)++[2] at hw3
  rw [hw3] at hp3
  have hp3' : prefixFrame closing64 [a,b,c]
      (exitCarry F.reverse 1)=[12,14,x] := by
    simpa [closing64] using hp3.symm
  rw [phase64_three_formula] at hp3'
  simp only [List.cons.injEq] at hp3'
  have h3 := hp3'.2.2.1
  have hq : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hr : (b+(c+exitCarry F.reverse 1)/10)%10≤6 := by
    rcases hbcases with hb5 | hb14
    · rw [hb5]
      have hh : 5+(c+exitCarry F.reverse 1)/10<10 := by omega
      rw [Nat.mod_eq_of_lt hh]
      omega
    · rw [hb14]
      have hh : (14+(c+exitCarry F.reverse 1)/10)/10=1 := by omega
      have hd := Nat.mod_add_div (14+(c+exitCarry F.reverse 1)/10) 10
      rw [hh] at hd
      omega
  have hl : (c+(b+a/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  omega

/-- The fourth correlated phase65 triple12,14,18 has no actual phase64 source. -/
theorem phase64_no_prefix121418 (P T : List Nat)
    (h64 : Accept closing64 P (12::14::18::T)) : False := by
  have hx := phase64_prefix1214_third_bound P T 18 h64
  omega

/-- The exclusion holds at the actual phase65 word for every independent lap,
without a width or root-prefix premise. -/
theorem first228_no_phase65_prefix121418 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (h65 : Q ((76*k.val+217)%228)=12::14::18::T) : False := by
  let s : Nat := (76*k.val+216)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=64 := by dsimp [s]; omega
  have hr : (76*k.val+217)%228=s+1 := by dsimp [s]; omega
  have ht : Q (s+1)=12::14::18::T := by
    simpa only [hr] using h65
  have hl := (literal_first228_iff_original Q).mpr h
  have he := hl s hs
  have h64 : Accept closing64 (Q s) (Q (s+1)) := by
    simpa only [hm,table64,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he
  apply phase64_no_prefix121418 (Q s) T
  simpa only [ht] using h64

#print axioms phase64_prefix1214_third_bound
#print axioms phase64_no_prefix121418
#print axioms first228_no_phase65_prefix121418
end N228ClosingPrefix85
