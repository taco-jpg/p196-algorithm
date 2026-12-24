import P196.Boundaries.Seam76.LiteralBridge.TerminalRightEnd
import P196.Boundaries.Seam152.CarrySeparation.TerminalPrefixConstruct

/-! The published flexible terminal-four interface proves phases6..8.
This missing necessity corollary excludes a phase7 last coefficient4
through original phase10, for an arbitrary preceding word. The normalization
and aligned-window steps reuse NeutralRunInverse and TerminalPrefixConstruct;
the phase10 last-cell restriction is an instance of TerminalRightEnd. -/
namespace N76LiteralBridge.TerminalFourObstruction
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem after7 (P Q8 : List Nat)
    (h7 : Accept f7 (P++[4]) Q8) :
    ∃ R, Q8=R++[8+exitCarry P 0,10] := by
  have hb : bounded P := fun x hx => h7.1 x (List.mem_append_left [4] hx)
  have hc : exitCarry P 0≤1 := exit_bound P 0 (by decide) hb
  have hlo : exitCarry (P++[4]) 0=0 := by
    rw [exit_append]
    simp only [exitCarry]
    omega
  have hw := ((accept7 (P++[4]) Q8).mp h7).2.2
  rw [hlo,odd_window,aligned_append] at hw
  have hm : (4+exitCarry P 0)%10=4+exitCarry P 0 := by omega
  have he : NeutralRunInverse.aligned P 0 0 ++ [8+exitCarry P 0,10] = 17::Q8 := by
    simpa only [List.reverse_cons,List.reverse_nil,exitCarry,NeutralRunInverse.aligned,digits,
      List.zipWith_cons_cons,List.zipWith_nil_left,List.nil_append,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,hm,
      List.append_assoc,List.cons_append,List.nil_append,
      show 4+exitCarry P 0+4=8+exitCarry P 0 by omega] using hw
  cases hA : NeutralRunInverse.aligned P 0 0 with
  | nil =>
    rw [hA] at he
    have hh : 8+exitCarry P 0=17 := (List.cons.inj he).1
    omega
  | cons a R =>
    rw [hA] at he
    exact ⟨R,(List.cons.inj he).2.symm⟩

/- The same two-cell zip alignment used in the published PhaseEight.
The preceding word contributes its actual forward carry. -/
private theorem window8_pair (R : List Nat) (b k : Nat)
    (hb : b≤9) (hR : bounded R) :
    window (R++[b,10]) 1 0 [5] [k] [] =
      List.zipWith (·+·)
        (digits R 1 ++ [(b+exitCarry R 1)%10])
        ([k] ++ (digits R.reverse ((b+1)/10)).reverse) ++
      [(b+exitCarry R 1)/10+(b+1)%10,5] := by
  have hc : exitCarry R 1≤1 := exit_bound R 1 (by decide) hR
  have he : (b+exitCarry R 1)/10≤1 := by omega
  have hm : (10+(b+exitCarry R 1)/10)%10=(b+exitCarry R 1)/10 := by omega
  unfold window
  simp only [digits_append,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,digits,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.append_nil,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_zero,hm,List.append_assoc]
  have hlen : (digits R 1 ++ [(b+exitCarry R 1)%10]).length =
      ([k] ++ (digits R.reverse ((b+1)/10)).reverse).length := by
    simp [digits_length]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [(b+exitCarry R 1)/10,5]) (l₂' := [(b+1)%10,0]) hlen
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left,Nat.add_zero] using hz

private theorem after8 (R Q9 : List Nat) (c : Nat) (hc : c≤1)
    (h8 : Accept f8 (R++[8+c,10]) Q9) :
    ∃ D a, Q9=D++[a] ∧ (a=0 ∨ a=1 ∨ a=9) := by
  have hR : bounded R := fun x hx => h8.1 x (List.mem_append_left _ hx)
  have hd : exitCarry R 1≤1 := exit_bound R 1 (by decide) hR
  have hlo : exitCarry (R++[8+c,10]) 1=1 := by
    rw [exit_append]
    simp only [exitCarry]
    omega
  have hw := ((accept8 (R++[8+c,10]) Q9).mp h8).2
  rw [hlo,show 4+1=5 from rfl,window8_pair R (8+c) _ (by omega) hR] at hw
  let a := (8+c+exitCarry R 1)/10+(8+c+1)%10
  let D := List.zipWith (·+·)
    (digits R 1 ++ [(8+c+exitCarry R 1)%10])
    ([7+exitCarry (R++[8+c,10]).reverse 0] ++
      (digits R.reverse ((8+c+1)/10)).reverse)
  have he : (D++[a])++[5]=Q9++[5] := by
    simpa only [D,a,List.append_assoc,List.cons_append,List.nil_append] using hw
  refine ⟨D,a,(List.append_cancel_right he).symm,?_⟩
  dsimp [a]
  have hc' : c=0 ∨ c=1 := by omega
  have hd' : exitCarry R 1=0 ∨ exitCarry R 1=1 := by omega
  rcases hc' with rfl | rfl <;> rcases hd' with hd0 | hd0 <;> simp [hd0]

private theorem cannot9_10 (D Q10 Q11 : List Nat) (a : Nat)
    (ha : a=0 ∨ a=1 ∨ a=9)
    (h9 : Accept f1 (D++[a]) Q10) (h10 : Accept f10 Q10 Q11) : False := by
  have raw := ((accept1 (D++[a]) Q10).mp h9).2.2
  have inv := odd_window_inverse (D++[a]) Q10 5 raw
  let R := NeutralRunInverse.aligned D 1 (a/10)
  let z := (a+exitCarry D 1)%10+a%10
  have hz : Q10=R++[z] := by
    rw [← inv.1,aligned_append]
    rfl
  have h10' : Accept f10 (R++[z]) Q11 := by simpa only [hz] using h10
  have ht : z=4 ∨ z=13 :=
    TerminalRightEnd.last_coefficient f10 6 7 (by decide) R Q11 z h10'
  have hc : exitCarry D 1≤1 := exit_bound D 1 (by decide)
    (fun x hx => h9.1 x (List.mem_append_left [a] hx))
  have hout : (a+exitCarry D 1)/10=0 := by
    simpa only [exit_append,exitCarry] using inv.2
  dsimp [z] at ht
  omega

/-- A phase7 source ending in4 has no complete accepted chain through
original phase10, regardless of its prefix or physical width. -/
theorem terminal4_no_original7_to10 (P Q8 Q9 Q10 Q11 : List Nat)
    (h7 : mwedgeOK 10 (localEdge 7 (P++[4]) Q8)=true)
    (h8 : mwedgeOK 10 (localEdge 8 Q8 Q9)=true)
    (h9 : mwedgeOK 10 (localEdge 9 Q9 Q10)=true)
    (h10 : mwedgeOK 10 (localEdge 10 Q10 Q11)=true) : False := by
  have e7 := (accept7_iff_original (P++[4]) Q8).mpr h7
  have e8 := (accept8_iff_original Q8 Q9).mpr h8
  have e9 := (table_accept_iff_original 9 (by decide) Q9 Q10).mpr h9
  have e10 := (table_accept_iff_original 10 (by decide) Q10 Q11).mpr h10
  rw [frame9_eq] at e9
  rw [frame10_eq] at e10
  obtain ⟨R,hR⟩ := after7 P Q8 e7
  have hc : exitCarry P 0≤1 := exit_bound P 0 (by decide)
    (fun x hx => e7.1 x (List.mem_append_left [4] hx))
  rw [hR] at e8
  obtain ⟨D,a,hD,ha⟩ := after8 R Q9 (exitCarry P 0) hc e8
  rw [hD] at e9
  exact cannot9_10 D Q10 Q11 a ha e9 e10

#print axioms terminal4_no_original7_to10
end N76LiteralBridge.TerminalFourObstruction
