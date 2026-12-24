import P196.V3LateRefill.AfterRefundPort

/-! The same original source supplies the physical phase13 LEFT port.
Every inward carry remains the normalization exit of its full remainder. -/
namespace V3LateRefill.LaterPort
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Boundary
open V3PostRefillContinuation.OuterPort
open V3LateRefill.AfterRefundPort
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem odd_bound (t d : Nat) (P : List Nat) :
    ∀ z ∈ leftOdd t P d,z≤18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P _ z hz
    omega
  · intro z hz
    have h := norm_digit_lt 10 (by decide) P.reverse d z (List.mem_reverse.mp hz)
    omega

private theorem four_front_data : ∀ t : Fin 8, ∀ e : Fin 2,
    (if t.val%2=0 then evenFront t.val ((U t.val).take 4) e.val
      else (oddFront t.val ((U t.val).take 4) e.val).take 3)=
        (U (t.val+1)).take (if t.val%2=0 then 4 else 3) := by
  decide +kernel

private theorem four_front (t e : Nat) (he : e≤1) :
    (if t%2=0 then evenFront t ((U t).take 4) e
      else (oddFront t ((U t).take 4) e).take 3)=
        (U (t+1)).take (if t%2=0 then 4 else 3) := by
  have hp0 : phase t=phase (t%8) := by apply Fin.ext; simp [phase]
  have hp1 : phase (t+1)=phase (t%8+1) := by
    apply Fin.ext
    dsimp [phase]
    omega
  have hb : B t=B (t%8) := congrArg P8UniversalPump.cap hp0
  have hu : U t=U (t%8) := congrArg P8UniversalPump.tile hp0
  have hun : U (t+1)=U (t%8+1) := congrArg P8UniversalPump.tile hp1
  have hm : (t%8)%2=t%2 := by omega
  have h := four_front_data ⟨t%8,Nat.mod_lt _ (by decide)⟩
    ⟨e,Nat.lt_succ_of_le he⟩
  simpa only [evenFront,oddFront,hb,hu,hun,hm] using h

private theorem even_four_prefix (t w : Nat) (P : List Nat)
    (ht : t%2=0) (hw : w≤18) (hP : ∀ z ∈ P,z≤18)
    (hp : ((U t).take 4).IsPrefix P) :
    ((U (t+1)).take 4).IsPrefix (Recharge.leftPrefix t P w) := by
  rcases hp with ⟨A,rfl⟩
  let K := (U t).take 4
  have hA : ∀ z ∈ A.reverse,z≤18 := by
    intro z hz
    exact hP z (List.mem_append_right _ (List.mem_reverse.mp hz))
  have he := norm_carry_le_one 10 (by decide) A.reverse (w/10) hA (by omega)
  have hlen : K.length=4 := by
    simp only [K,List.length_take,(background_sizes t).1]
    decide
  have hf := four_front t (norm 10 A.reverse (w/10)).2 he
  simp only [ht,if_pos] at hf
  have h := even_front_eq t w K A
  rw [hlen] at h
  have hx : (Recharge.leftPrefix t (K++A) w).take 4=(U (t+1)).take 4 :=
    h.trans hf
  have hp' : ((U (t+1)).take 4).IsPrefix (Recharge.leftPrefix t (K++A) w) := by
    rw [←hx]
    exact List.take_prefix _ _
  simpa only [K] using hp'

private theorem odd_four_prefix (t d : Nat) (P : List Nat)
    (ht : t%2=1) (hd : d≤1) (hP : ∀ z ∈ P,z≤18)
    (hp : ((U t).take 4).IsPrefix P) :
    ((U (t+1)).take 3).IsPrefix (leftOdd t P d) := by
  rcases hp with ⟨A,rfl⟩
  let K := (U t).take 4
  have hA : ∀ z ∈ A.reverse,z≤18 := by
    intro z hz
    exact hP z (List.mem_append_right _ (List.mem_reverse.mp hz))
  have he := norm_carry_le_one 10 (by decide) A.reverse d hA hd
  have hlen : K.length=4 := by
    simp only [K,List.length_take,(background_sizes t).1]
    decide
  have h := odd_front_eq t d K A
  have htake := congrArg (fun L : List Nat => L.take 3) h
  simp only [hlen,List.take_take,Nat.min_eq_left (by decide : 3≤4)] at htake
  have hf := four_front t (norm 10 A.reverse d).2 he
  have ho : ¬t%2=0 := by omega
  simp only [ho,if_neg] at hf
  have hx : (leftOdd t (K++A) d).take 3=(U (t+1)).take 3 := htake.trans hf
  have hp' : ((U (t+1)).take 3).IsPrefix (leftOdd t (K++A) d) := by
    rw [←hx]
    exact List.take_prefix _ _
  simpa only [K] using hp'

/-- Exact phase12 prefix for the same source-derived orbit. -/
theorem phase12_front (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P) :
    ((U (s+12)).take 3).IsPrefix (advance (s+10) (afterNine s P)) := by
  have hp := afterNine_front s P hs hP hU
  have hB : ∀ z ∈ afterNine s P,z≤18 := by
    rw [afterNine_eq_odd s P hs hP]
    exact odd_bound _ _ _
  have hb : (buffer (s+10)).headD 0=8 := by
    have ht : (s+10)%6=4 := by omega
    simp [buffer,dual,V3ComplementBuffer.Transport.flip,V,ht,N76AssemblyMod11.innerBands]
  have he := even_four_prefix (s+10) 8 (afterNine s P)
    (by omega) (by decide) hB hp
  have he' : ((U (s+11)).take 4).IsPrefix (middle (s+10) (afterNine s P)) := by
    simpa only [middle,hb,Nat.add_assoc,Nat.reduceAdd] using he
  have ho := odd_four_prefix (s+11) 1 (middle (s+10) (afterNine s P))
    (by omega) (by decide) (Recharge.leftPrefix_bounded _ _ _) he'
  simpa only [advance,Nat.add_assoc,Nat.reduceAdd] using ho

/-- The actual tail-four RIGHT cap supplies high inlet one to the even
prefix. Its complement is exactly the leftPrefix parameter14. -/
theorem tail_four_prefix (t : Nat) (P : List Nat) :
    evenPrefix t P [1,14,14,1,10,9,11] 4=Recharge.leftPrefix t P 14 := by
  let S : List Nat := [1,14,14,1,10,9,11]
  have hS : ∀ z ∈ S,z≤18 := by simp [S]; omega
  have hi : capIn t (S++[4])≤1 := by unfold capIn; omega
  have hc := norm_carry_le_one 10 (by decide) S (capIn t (S++[4])) hS hi
  have hf : exitLow t (S++[4])=0 := by
    simp only [exitLow,norm_append,norm_cons,norm_nil]
    omega
  change evenPrefix t P S 4=_
  simp only [evenPrefix,hf,Nat.sub_zero,Nat.reduceSub,Recharge.leftPrefix,
    Nat.reduceDiv,lowCarry]

/-- The original finite U-source condition supplies the physical odd13
LEFT port after the actual phase12 RIGHT-cap transport. -/
theorem reached_second_odd_left_port (s : Nat) (P : List Nat)
    (hs : s%6=0) (hP : ∀ z ∈ P,z≤18) (hU : (U s).IsPrefix P) :
    leftPort (s+13)
      (norm 10
        (evenPrefix (s+12) (advance (s+10) (afterNine s P))
          [1,14,14,1,10,9,11] 4).reverse 1).2=U (s+14) := by
  let A := advance (s+10) (afterNine s P)
  have hp := phase12_front s P hs hP hU
  have hA : ∀ z ∈ A,z≤18 := odd_bound _ _ _
  have hn : A≠[] := by
    intro hz
    obtain ⟨D,hD⟩ := hp
    have hl := congrArg List.length hD
    change ((U (s+12)).take 3++D).length=A.length at hl
    rw [hz] at hl
    simp only [List.length_append,List.length_take,(background_sizes (s+12)).1,
      List.length_nil] at hl
    omega
  have hh : A.headD 0=(U (s+12)).headD 0 := by
    obtain ⟨D,hD⟩ := hp
    have hlen := (background_sizes (s+12)).1
    cases hu : U (s+12) with
    | nil => simp [hu] at hlen
    | cons x L =>
      have he := congrArg (fun Q : List Nat => Q.headD 0) hD
      simpa only [A,hu,List.take_succ,List.cons_append,List.headD_cons] using he.symm
  have he := V3LateRefill.LeftPort.even_prefix_reverse_exit (s+12) 14 A
    (by omega) (by decide) hA hn hh
  have hR : ∀ z ∈ (Recharge.leftPrefix (s+12) A 14).reverse,z≤18 := by
    intro z hz
    exact Recharge.leftPrefix_bounded _ _ _ z (List.mem_reverse.mp hz)
  have hc := norm_carry_le_one 10 (by decide) _ 1 hR (by decide)
  have he' : (norm 10 (Recharge.leftPrefix (s+12) A 14).reverse 1).2=
      P8UniversalPump.highCarry (phase (s+13)) := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using he
  have h := (odd_port_arithmetic (s+13) 0
    (norm 10 (Recharge.leftPrefix (s+12) A 14).reverse 1).2
    (by omega) (by decide) hc).1.mpr he'
  rw [tail_four_prefix]
  simpa only [A,Nat.add_assoc,Nat.reduceAdd] using h

#print axioms phase12_front
#print axioms tail_four_prefix
#print axioms reached_second_odd_left_port
end V3LateRefill.LaterPort
