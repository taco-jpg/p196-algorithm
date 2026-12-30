import P196.ThreeLapSeamCycles.OpeningRootPrefixes.Prefix17_4_13_14.Phase12

namespace N228RootPrefix1741314
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem low_impossible (Q : Nat → List Nat)
    (h0 : HasPrefix low0 (Q 0))
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h1 := low0_transfer (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := low1_transfer (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := low2_transfer (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := low3_transfer (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := low4_transfer (Q 4) (Q 5) (hE 4 (by decide)) h4
  have h6 := N228RootPrefix174133.step5 (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := N228RootPrefix174133.step6 (Q 6) (Q 7) (hE 6 (by decide)) h6
  have h8 := N228RootPrefix174133.step7 (Q 7) (Q 8) (hE 7 (by decide)) h7
  have h9 := N228RootPrefix174133.step8 (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := N228RootPrefix174133.step9 (Q 9) (Q 10) (hE 9 (by decide)) h9
  have h11 := N228RootPrefix174133.step10 (Q 10) (Q 11) (hE 10 (by decide)) h10
  have h12 := N228RootPrefix174133.step11 (Q 11) (Q 12) (hE 11 (by decide)) h11
  have h12old : HasPrefix N228RootPrefix174132.prefixes12 (Q 12) := by
    simpa only [N228RootPrefix174133.prefixes12_eq_old] using h12
  have h13 := N228RootPrefix174132.step12 (Q 12) (Q 13) (hE 12 (by decide)) h12old
  have h14 := N228RootPrefix174132.step13 (Q 13) (Q 14) (hE 13 (by decide)) h13
  have h15 := N228RootPrefix174132.step14 (Q 14) (Q 15) (hE 14 (by decide)) h14
  have h16 := N228RootPrefix174132.step15 (Q 15) (Q 16) (hE 15 (by decide)) h15
  have h17 := N228RootPrefix174132.step16 (Q 16) (Q 17) (hE 16 (by decide)) h16
  have h18 := N228RootPrefix174132.step17 (Q 17) (Q 18) (hE 17 (by decide)) h17
  have h19 := N228RootPrefix174132.step18 (Q 18) (Q 19) (hE 18 (by decide)) h18
  have h20 := N228RootPrefix174132.step19 (Q 19) (Q 20) (hE 19 (by decide)) h19
  have h21 := N228RootPrefix174132.step20 (Q 20) (Q 21) (hE 20 (by decide)) h20
  have h22 := N228RootPrefix174132.step21 (Q 21) (Q 22) (hE 21 (by decide)) h21
  have h23 := N228RootPrefix174132.step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨S,hS,_,_⟩ := h23
  exact List.not_mem_nil hS

theorem middle_impossible (Q : Nat → List Nat)
    (h0 : HasPrefix middle0 (Q 0))
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h1 := middle0_transfer (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := middle1_transfer (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := middle2_transfer (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := middle3_transfer (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := middle4_transfer (Q 4) (Q 5) (hE 4 (by decide)) h4
  have h6 := middle5_transfer (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := middle6_transfer (Q 6) (Q 7) (hE 6 (by decide)) h6
  have h8 := middle7_transfer (Q 7) (Q 8) (hE 7 (by decide)) h7
  have h9 := middle8_transfer (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := middle9_transfer (Q 9) (Q 10) (hE 9 (by decide)) h9
  have h11 := middle10_transfer (Q 10) (Q 11) (hE 10 (by decide)) h10
  have h12 := middle11_transfer (Q 11) (Q 12) (hE 11 (by decide)) h11
  have h13 := N228RootPrefix1741359.step12 (Q 12) (Q 13) (hE 12 (by decide)) h12
  have h14 := N228RootPrefix1741359.step13 (Q 13) (Q 14) (hE 13 (by decide)) h13
  have h15 := N228RootPrefix1741359.step14 (Q 14) (Q 15) (hE 14 (by decide)) h14
  have h16 := N228RootPrefix1741359.step15 (Q 15) (Q 16) (hE 15 (by decide)) h15
  have h17 := N228RootPrefix1741359.step16 (Q 16) (Q 17) (hE 16 (by decide)) h16
  have h18 := N228RootPrefix1741359.step17 (Q 17) (Q 18) (hE 17 (by decide)) h17
  have h19 := N228RootPrefix1741359.step18 (Q 18) (Q 19) (hE 18 (by decide)) h18
  have h20 := N228RootPrefix1741359.step19 (Q 19) (Q 20) (hE 19 (by decide)) h19
  have h21 := N228RootPrefix174132.step20 (Q 20) (Q 21) (hE 20 (by decide)) h20
  have h22 := N228RootPrefix174132.step21 (Q 21) (Q 22) (hE 21 (by decide)) h21
  have h23 := N228RootPrefix174132.step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨S,hS,_,_⟩ := h23
  exact List.not_mem_nil hS

theorem high_impossible (Q : Nat → List Nat)
    (h0 : HasPrefix high0 (Q 0))
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h1 := high0_transfer (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := high1_transfer (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := high2_transfer (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := high3_transfer (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := high4_transfer (Q 4) (Q 5) (hE 4 (by decide)) h4
  have h6 := high5_transfer (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := high6_transfer (Q 6) (Q 7) (hE 6 (by decide)) h6
  have h8 := high7_transfer (Q 7) (Q 8) (hE 7 (by decide)) h7
  have h9 := high8_transfer (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := high9_transfer (Q 9) (Q 10) (hE 9 (by decide)) h9
  have h11 := high10_transfer (Q 10) (Q 11) (hE 10 (by decide)) h10
  have h12 := high11_transfer (Q 11) (Q 12) (hE 11 (by decide)) h11
  have h13 := high12_transfer (Q 12) (Q 13) (hE 12 (by decide)) h12
  have h14 := N228RootPrefix1741359.step13 (Q 13) (Q 14) (hE 13 (by decide)) h13
  have h15 := N228RootPrefix1741359.step14 (Q 14) (Q 15) (hE 14 (by decide)) h14
  have h16 := N228RootPrefix1741359.step15 (Q 15) (Q 16) (hE 15 (by decide)) h15
  have h17 := N228RootPrefix1741359.step16 (Q 16) (Q 17) (hE 16 (by decide)) h16
  have h18 := N228RootPrefix1741359.step17 (Q 17) (Q 18) (hE 17 (by decide)) h17
  have h19 := N228RootPrefix1741359.step18 (Q 18) (Q 19) (hE 18 (by decide)) h18
  have h20 := N228RootPrefix1741359.step19 (Q 19) (Q 20) (hE 19 (by decide)) h19
  have h21 := N228RootPrefix174132.step20 (Q 20) (Q 21) (hE 20 (by decide)) h20
  have h22 := N228RootPrefix174132.step21 (Q 21) (Q 22) (hE 21 (by decide)) h21
  have h23 := N228RootPrefix174132.step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨S,hS,_,_⟩ := h23
  exact List.not_mem_nil hS

theorem no_literal_remaining (Q : Nat → List Nat) (w : Nat) (T : List Nat)
    (hw : 11≤w) (hw' : w≤17) (hroot : Q 0=[17,4,13,14,w]++T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have hc : w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 ∨ w=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact low_impossible Q ⟨[17,4,13,14,11],by decide,T,hroot⟩ hE
  · exact low_impossible Q ⟨[17,4,13,14,12],by decide,T,hroot⟩ hE
  · exact middle_impossible Q ⟨[17,4,13,14,13],by decide,T,hroot⟩ hE
  · exact high_impossible Q ⟨[17,4,13,14,14],by decide,T,hroot⟩ hE
  · exact high_impossible Q ⟨[17,4,13,14,15],by decide,T,hroot⟩ hE
  · exact high_impossible Q ⟨[17,4,13,14,16],by decide,T,hroot⟩ hE
  · exact high_impossible Q ⟨[17,4,13,14,17],by decide,T,hroot⟩ hE

/-- A short-word closing case gives fifth4. Its first edge is checked directly
against the same saved middle family; no additional reachability probe is used. -/
theorem four_initial_checked : N228IndexedPrefixCertificate.check
    (tableFrame 0) middle1 [[17,4,13,14,4]] [(0,0)] = true := by
  decide +kernel

theorem no_literal_fifth_four (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0=[17,4,13,14,4]++T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix [[17,4,13,14,4]] (Q 0) :=
    ⟨[17,4,13,14,4],by decide,T,hroot⟩
  have h1 := N228IndexedPrefixCertificate.indexed_transfer (tableFrame 0)
    [[17,4,13,14,4]] middle1 [(0,0)] (Q 0) (Q 1)
    (by decide) (by decide) (by decide) four_initial_checked h0 (hE 0 (by decide))
  have h2 := middle1_transfer (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := middle2_transfer (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := middle3_transfer (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := middle4_transfer (Q 4) (Q 5) (hE 4 (by decide)) h4
  have h6 := middle5_transfer (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := middle6_transfer (Q 6) (Q 7) (hE 6 (by decide)) h6
  have h8 := middle7_transfer (Q 7) (Q 8) (hE 7 (by decide)) h7
  have h9 := middle8_transfer (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := middle9_transfer (Q 9) (Q 10) (hE 9 (by decide)) h9
  have h11 := middle10_transfer (Q 10) (Q 11) (hE 10 (by decide)) h10
  have h12 := middle11_transfer (Q 11) (Q 12) (hE 11 (by decide)) h11
  have h13 := N228RootPrefix1741359.step12 (Q 12) (Q 13) (hE 12 (by decide)) h12
  have h14 := N228RootPrefix1741359.step13 (Q 13) (Q 14) (hE 13 (by decide)) h13
  have h15 := N228RootPrefix1741359.step14 (Q 14) (Q 15) (hE 14 (by decide)) h14
  have h16 := N228RootPrefix1741359.step15 (Q 15) (Q 16) (hE 15 (by decide)) h15
  have h17 := N228RootPrefix1741359.step16 (Q 16) (Q 17) (hE 16 (by decide)) h16
  have h18 := N228RootPrefix1741359.step17 (Q 17) (Q 18) (hE 17 (by decide)) h17
  have h19 := N228RootPrefix1741359.step18 (Q 18) (Q 19) (hE 18 (by decide)) h18
  have h20 := N228RootPrefix1741359.step19 (Q 19) (Q 20) (hE 19 (by decide)) h19
  have h21 := N228RootPrefix174132.step20 (Q 20) (Q 21) (hE 20 (by decide)) h20
  have h22 := N228RootPrefix174132.step21 (Q 21) (Q 22) (hE 21 (by decide)) h21
  have h23 := N228RootPrefix174132.step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨S,hS,_,_⟩ := h23
  exact List.not_mem_nil hS

theorem first228_no_remaining (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (w : Nat) (T : List Nat) (hw : 11≤w) (hw' : w≤17) :
    Q (76*k.val) ≠ [17,4,13,14,w]++T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_remaining (fun i => Q (76*k.val+i)) w T hw hw'
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

theorem first228_no_fifth_four (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,13,14,4]++T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_fifth_four (fun i => Q (76*k.val+i)) T
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

#print axioms no_literal_remaining
#print axioms no_literal_fifth_four
#print axioms first228_no_remaining
#print axioms first228_no_fifth_four
end N228RootPrefix1741314
