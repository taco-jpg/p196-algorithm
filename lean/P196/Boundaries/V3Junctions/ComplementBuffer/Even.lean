import P196.Boundaries.V3Junctions.ComplementBuffer.Buffer

/-! Whole complementary V-buffer transport at an even original junction
step. The actual complete RIGHT V port supplies the terminal condition;
neither a free terminal carry nor a future boundary history is chosen. -/
namespace V3ComplementBuffer.Even
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def tailValue (t b : Nat) : Nat := if t%6=0 then 4+9*b else 1+9*b

private theorem allowed_even (t x c : Nat) (ht : t%2=0) (h : tailAllowed t x c) :
    ∃ b, b<2 ∧ x=tailValue t b := by
  by_cases hz : t%6=0
  · have hx : x=4 ∨ x=13 := by simpa only [tailAllowed,hz,if_true] using h
    rcases hx with rfl | rfl
    · exact ⟨0,by decide,by simp [tailValue,hz]⟩
    · exact ⟨1,by decide,by simp [tailValue,hz]⟩
  · have hm : t%6=2 ∨ t%6=4 := by omega
    have hx : x=1 ∨ x=10 := by simpa only [tailAllowed,hz,if_false,hm,if_true] using h
    rcases hx with rfl | rfl
    · exact ⟨0,by decide,by simp [tailValue,hz]⟩
    · exact ⟨1,by decide,by simp [tailValue,hz]⟩

private theorem finite_data : ∀ t : Fin 6, ∀ c b : Fin 2, t.val%2=0 →
    (norm 10 (buffer t.val) c.val).1 =
      [((buffer t.val).headD 0+c.val)%10] ++ (norm 10 (buffer t.val) c.val).1.tail ∧
    (norm 10 (buffer t.val).reverse (1-tailValue t.val b.val/10)).2 =
      (buffer t.val).headD 0/10 ∧
    List.zipWith (· + ·)
      ((norm 10 (buffer t.val) c.val).1.tail ++
        [(18-tailValue t.val b.val+(norm 10 (buffer t.val) c.val).2)%10])
      (norm 10 (buffer t.val).reverse (1-tailValue t.val b.val/10)).1.reverse =
      buffer (t.val+1) := by decide +kernel

private theorem actual_data (t c x d : Nat) (ht : t%2=0) (hc : c≤1)
    (ha : tailAllowed t x d) :
    (norm 10 (buffer t) c).1 =
      [((buffer t).headD 0+c)%10] ++ (norm 10 (buffer t) c).1.tail ∧
    (norm 10 (buffer t).reverse (1-x/10)).2 = (buffer t).headD 0/10 ∧
    List.zipWith (· + ·)
      ((norm 10 (buffer t) c).1.tail ++ [(18-x+(norm 10 (buffer t) c).2)%10])
      (norm 10 (buffer t).reverse (1-x/10)).1.reverse = buffer (t+1) := by
  obtain ⟨b,hb,hx⟩ := allowed_even t x d ht ha
  have ht0 : (t%6)%2=0 := by omega
  have hB0 : buffer (t%6)=buffer t := by simp [buffer,V]
  have hm : (t%6+1)%6=(t+1)%6 := by omega
  have hB1 : buffer (t%6+1)=buffer (t+1) := by simp only [buffer,V,hm]
  have hv : tailValue (t%6) b=tailValue t b := by simp [tailValue]
  have h := finite_data ⟨t%6,Nat.mod_lt _ (by decide)⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ ⟨b,hb⟩ ht0
  simpa only [hB0,hB1,hv,← hx] using h

/-- A full source buffer returns as the entire next buffer at an even
step, for every bounded earlier prefix. The earlier prefix itself changes
by the already-published exact `leftPrefix` operator. -/
theorem even_buffer_transport (t x : Nat) (P S : List Nat)
    (ht : t%2=0) (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ S++[x], v≤18)
    (hport : capPort t (S++[x])=V (t+1)) :
    evenPrefix t (P++buffer t) S x =
      V3NeutralChannel.Recharge.leftPrefix t P ((buffer t).headD 0) ++ buffer (t+1) := by
  have ho : ¬t%2=1 := by omega
  have hx := hR x (by simp)
  have hS : ∀ v ∈ S, v≤18 := by intro v hv; exact hR v (by simp [hv])
  have he : capIn t (S++[x])≤1 := by unfold capIn; omega
  have hcS := norm_carry_le_one 10 (by decide) S (capIn t (S++[x])) hS he
  have hp : evenRightPort t x (norm 10 S (capIn t (S++[x]))).2=V (t+1) := by
    simpa only [capPort,ho,if_false,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.singleton_append,List.reverse_reverse] using hport
  have ha := (even_right_port t x (norm 10 S (capIn t (S++[x]))).2 ht hx hcS).mp hp
  have hxn : x≠9 := by
    obtain ⟨b,hb,hbval⟩ := allowed_even t x _ ht ha
    unfold tailValue at hbval
    by_cases hz : t%6=0
    · simp only [hz,if_true] at hbval
      omega
    · simp only [hz,if_false] at hbval
      omega
  have hdiv : (x+(norm 10 S (capIn t (S++[x]))).2)/10=x/10 := by omega
  have hf : exitLow t (S++[x])=x/10 := by
    simp only [exitLow,norm_append,norm_cons,norm_nil,hdiv]
  have hc := norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le
  change lowCarry t P≤1 at hc
  have hD := actual_data t (lowCarry t P) x _ ht hc ha
  have hcarry : lowCarry t (P++buffer t)=(norm 10 (buffer t) (lowCarry t P)).2 := by
    simp only [lowCarry,norm_append]
  have hl :
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++
        (norm 10 (buffer t) (lowCarry t P)).1) ++
          [(18-x+(norm 10 (buffer t) (lowCarry t P)).2)%10] =
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++
        [((buffer t).headD 0+lowCarry t P)%10]) ++
      ((norm 10 (buffer t) (lowCarry t P)).1.tail ++
        [(18-x+(norm 10 (buffer t) (lowCarry t P)).2)%10]) := by
    rw [hD.1]
    simp only [List.append_assoc,List.singleton_append,List.tail_cons,List.cons_append,List.nil_append]
  have hlen :
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++
        [((buffer t).headD 0+lowCarry t P)%10]).length =
      ((norm 10 (U t).reverse (norm 10 P.reverse ((buffer t).headD 0/10)).2).1.headD 0 ::
        (norm 10 P.reverse ((buffer t).headD 0/10)).1.reverse).length := by
    simp [norm_length,Nat.add_comm]
  unfold evenPrefix
  rw [hf,hcarry]
  simp only [List.reverse_append,norm_append,hD.2.1]
  change List.zipWith (· + ·)
      (((norm 10 P (mwcU 10 (B t) (U t))).1 ++
        (norm 10 (buffer t) (lowCarry t P)).1) ++
          [(18-x+(norm 10 (buffer t) (lowCarry t P)).2)%10])
      (((norm 10 (U t).reverse (norm 10 P.reverse ((buffer t).headD 0/10)).2).1.headD 0 ::
        (norm 10 P.reverse ((buffer t).headD 0/10)).1.reverse) ++
          (norm 10 (buffer t).reverse (1-x/10)).1.reverse) = _
  rw [hl,List.zipWith_append hlen,hD.2.2]
  rfl

theorem even_buffer_next_exit (t x : Nat) (P S : List Nat)
    (ht : t%2=0) (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ S++[x], v≤18)
    (hport : capPort t (S++[x])=V (t+1)) :
    lowCarry (t+1) (evenPrefix t (P++buffer t) S x)=1-rightCarry (t+1) := by
  rw [even_buffer_transport t x P S ht hP hR hport]
  exact buffer_forces_exit (t+1) _ (V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _)

#print axioms even_buffer_transport
#print axioms even_buffer_next_exit
end V3ComplementBuffer.Even
