import P196.Core.OuterCharge
import P196.Drafts.ResidualFive.BoundaryRawTrimBridges.RawBridge
import P196.Drafts.ResidualFive.BoundaryRawTrimBridges.TrimBridge

/-! Clock-specific canonical cap pair growth. The source terminal guards
are explicit. No growing-image or persistent physical-stock premise is
inferred here. Old norm/zip/trim contracts are reused, without evaluating
the old finite boundary predicate. -/
namespace NeutralNineCap.CanonicalCapPairGrowth
open P196.Agent3 P196.Agent6 Agent19.TwoStep
open Agent110.TwoStepNorm Agent110.TwoStepZip
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem normalize_eq_norm (w : List Nat) (e : Nat) :
    Charge.normalize w e=norm w e := by
  induction w generalizing e with
  | nil => rfl
  | cons x xs ih => simp only [Charge.normalize,norm,ih]

private theorem core_step_raw (c : Nat) (B : List Nat)
    (hc : c=6 ∨ c=12) (hB : Bounded B) :
    (Charge.step c B).2=trim (if c=6 then 12 else 6) (rawWord c B) := by
  rcases hc with rfl | rfl
  · have hb := norm_carry_bound B.reverse 0
      (by intro x hx; exact hB x (List.mem_reverse.mp hx)) (by omega)
    by_cases hz : (norm B.reverse 0).2=0
    · simp [Charge.step,rawWord,normalize_eq_norm,Charge.trim,P196.Agent6.trim,hz]
    · have ho : (norm B.reverse 0).2=1 := by omega
      simp [Charge.step,rawWord,normalize_eq_norm,Charge.trim,P196.Agent6.trim,ho]
  · have hb := norm_carry_bound B.reverse 1
      (by intro x hx; exact hB x (List.mem_reverse.mp hx)) (by omega)
    by_cases hz : (norm B.reverse 1).2=0
    · simp [Charge.step,rawWord,normalize_eq_norm,Charge.trim,P196.Agent6.trim,hz]
    · have ho : (norm B.reverse 1).2=1 := by omega
      simp [Charge.step,rawWord,normalize_eq_norm,Charge.trim,P196.Agent6.trim,ho]

private theorem core_step_bounded (c : Nat) (B : List Nat)
    (hc : c=6 ∨ c=12) (hB : Bounded B) :
    Bounded (Charge.step c B).2 := by
  change ∀ x ∈ (Charge.step c B).2, x≤18
  rw [core_step_raw c B hc hB]
  exact trim_bounded 18 (if c=6 then 12 else 6) (rawWord c B)
    (raw_bounded c B hc hB)

private theorem trim_snoc_phase (c : Nat) (xs : List Nat) :
    trim c (xs ++ [c])=trim c xs := by
  simp [P196.Agent6.trim,List.reverse_append,List.dropWhile_cons]

private theorem trim_keep_terminal (c b : Nat) (xs : List Nat) (hb : b≠c) :
    trim c (xs ++ [b])=xs ++ [b] := by
  simp [P196.Agent6.trim,List.reverse_append,List.dropWhile_cons,hb]

/-- The clock is the exact original reverse-normalizer output0, not an
existentially selected boundary label. -/
private theorem raw_flat_suffix (c k t : Nat) (xs : List Nat) (b : Nat)
    (hk : (if 10≤c then 1 else 0)=k) (ht : c-9*k=t)
    (hg : (norm (xs ++ [b]).reverse k).2=0) :
    ∃ p, rawWord c (xs ++ [b])=p ++
      [(b+(norm xs 0).2)%10+(b+k)%10,
       c+(b+(norm xs 0).2)/10-10*k+t] := by
  have hrev : (xs ++ [b]).reverse=b::xs.reverse := by simp
  have hnorm : norm (xs ++ [b]).reverse k=
      ((b+k)%10::(norm xs.reverse ((b+k)/10)).1,
        (norm xs.reverse ((b+k)/10)).2) := by
    rw [hrev]
    rfl
  have hz : (norm xs.reverse ((b+k)/10)).2=0 := by
    simpa only [hnorm] using hg
  have hlen : (norm xs 0).1.length=
      (norm xs.reverse ((b+k)/10)).1.reverse.length := by
    simp [norm_digits_length]
  refine ⟨List.zipWith Nat.add (norm xs 0).1
    (norm xs.reverse ((b+k)/10)).1.reverse,?_⟩
  simp only [rawWord,hk,ht,norm_snoc,hnorm,hz,beq_self_eq_true,
    List.reverse_cons,ite_true]
  rw [zipWith_add_snoc _ _ _ _ (by simp [hlen])]
  rw [zipWith_add_snoc _ _ _ _ hlen]
  simp [List.append_assoc]

/-- The growing clock is the exact original reverse-normalizer output1. -/
private theorem raw_growing_suffix (c k : Nat) (xs : List Nat) (b : Nat)
    (hk : (if 10≤c then 1 else 0)=k)
    (hg : (norm (xs ++ [b]).reverse k).2=1) :
    ∃ p, rawWord c (xs ++ [b])=p ++
      [c+(b+(norm xs 0).2)/10-10*k+(b+k)%10] := by
  have hrev : (xs ++ [b]).reverse=b::xs.reverse := by simp
  have hnorm : norm (xs ++ [b]).reverse k=
      ((b+k)%10::(norm xs.reverse ((b+k)/10)).1,
        (norm xs.reverse ((b+k)/10)).2) := by
    rw [hrev]
    rfl
  have ho : (norm xs.reverse ((b+k)/10)).2=1 := by
    simpa only [hnorm] using hg
  have hlen : ((norm xs 0).1 ++ [(b+(norm xs 0).2)%10]).length=
      (1::(norm xs.reverse ((b+k)/10)).1.reverse).length := by
    simp [norm_digits_length]
  refine ⟨List.zipWith Nat.add
    ((norm xs 0).1 ++ [(b+(norm xs 0).2)%10])
    (1::(norm xs.reverse ((b+k)/10)).1.reverse),?_⟩
  simp only [rawWord,hk,norm_snoc,hnorm,ho,
    show ((1 : Nat)==0)=false from rfl,
    Bool.false_eq_true,ite_false,List.reverse_cons]
  rw [← List.cons_append]
  exact zipWith_add_snoc _ _ _ _ hlen

private theorem flat_six_terminal (xs : List Nat) (b : Nat)
    (hB : Bounded (xs ++ [b]))
    (hcanonical : Charge.trim 6 (xs ++ [b])=xs ++ [b]) (hb2 : 2≤b)
    (hflat : (Charge.normalize (xs ++ [b]).reverse 0).2=0) :
    ∃ p w, (Charge.step 6 (xs ++ [b])).2=p ++ [w] ∧
      4≤w ∧ w≠12 ∧
      (xs ++ [b]).length≤(Charge.step 6 (xs ++ [b])).2.length := by
  let E:=(Charge.step 6 (xs ++ [b])).2
  let a:=(norm xs 0).2
  let P:=(b+a)%10+b%10
  have hxs : Bounded xs := by
    intro x hx
    exact hB x (by simp [hx])
  have ha : a≤1 := norm_carry_bound xs 0 hxs (by omega)
  have hb : b≤18 := hB b (by simp)
  have hb6 : b≠6 := by
    have hh:=trim_last 6 (xs ++ [b])
    change trim 6 (xs ++ [b])=xs ++ [b] at hcanonical
    rw [hcanonical] at hh
    simpa using hh
  have hf : (norm (xs ++ [b]).reverse 0).2=0 := by
    simpa only [normalize_eq_norm] using hflat
  obtain ⟨p,hraw⟩:=raw_flat_suffix 6 0 6 xs b rfl rfl hf
  change rawWord 6 (xs ++ [b])=p ++ [P,6+(b+a)/10+6] at hraw
  have ht : 6+(b+a)/10+6=12+(b+a)/10 := by omega
  rw [ht] at hraw
  have hl:=congrArg List.length hraw
  rw [raw_length] at hl
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  have hE : E=trim 12 (rawWord 6 (xs ++ [b])) :=
    core_step_raw 6 (xs ++ [b]) (Or.inl rfl) hB
  by_cases hz : (b+a)/10=0
  · have hP : P=2*b+a := by dsimp [P]; omega
    have hP12 : P≠12 := by omega
    have hEP : E=p ++ [P] := by
      rw [hE,hraw,hz]
      simpa [List.append_assoc] using
        (trim_snoc_phase 12 (p ++ [P])).trans
          (trim_keep_terminal 12 P p hP12)
    have hlen : (xs ++ [b]).length≤E.length := by
      rw [hEP]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    exact ⟨p,P,hEP,by omega,hP12,hlen⟩
  · have ho : (b+a)/10=1 := by omega
    have hEP : E=(p ++ [P]) ++ [13] := by
      rw [hE,hraw,ho]
      simpa [List.append_assoc] using
        trim_keep_terminal 12 13 (p ++ [P]) (by omega)
    have hlen : (xs ++ [b]).length≤E.length := by
      rw [hEP]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    exact ⟨p ++ [P],13,hEP,by omega,by omega,hlen⟩

private theorem flat_twelve_terminal (xs : List Nat) (b : Nat)
    (hB : Bounded (xs ++ [b]))
    (hcanonical : Charge.trim 12 (xs ++ [b])=xs ++ [b]) (hb16 : b≤16)
    (hflat : (Charge.normalize (xs ++ [b]).reverse 1).2=0) :
    ∃ p w, (Charge.step 12 (xs ++ [b])).2=p ++ [w] ∧
      w≠6 ∧ w≠15 ∧
      (xs ++ [b]).length≤(Charge.step 12 (xs ++ [b])).2.length := by
  let E:=(Charge.step 12 (xs ++ [b])).2
  let a:=(norm xs 0).2
  let P:=(b+a)%10+(b+1)%10
  have hxs : Bounded xs := by
    intro x hx
    exact hB x (by simp [hx])
  have ha : a≤1 := norm_carry_bound xs 0 hxs (by omega)
  have hb : b≤18 := hB b (by simp)
  have hb12 : b≠12 := by
    have hh:=trim_last 12 (xs ++ [b])
    change trim 12 (xs ++ [b])=xs ++ [b] at hcanonical
    rw [hcanonical] at hh
    simpa using hh
  have hf : (norm (xs ++ [b]).reverse 1).2=0 := by
    simpa only [normalize_eq_norm] using hflat
  obtain ⟨p,hraw⟩:=raw_flat_suffix 12 1 3 xs b rfl rfl hf
  change rawWord 12 (xs ++ [b])=p ++ [P,12+(b+a)/10-10+3] at hraw
  have ht : 12+(b+a)/10-10+3=5+(b+a)/10 := by omega
  rw [ht] at hraw
  have hl:=congrArg List.length hraw
  rw [raw_length] at hl
  simp only [List.length_append,List.length_cons,List.length_nil] at hl
  have hE : E=trim 6 (rawWord 12 (xs ++ [b])) :=
    core_step_raw 12 (xs ++ [b]) (Or.inr rfl) hB
  by_cases hz : (b+a)/10=0
  · have hEP : E=(p ++ [P]) ++ [5] := by
      rw [hE,hraw,hz]
      simpa [List.append_assoc] using
        trim_keep_terminal 6 5 (p ++ [P]) (by omega)
    have hlen : (xs ++ [b]).length≤E.length := by
      rw [hEP]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    exact ⟨p ++ [P],5,hEP,by omega,by omega,hlen⟩
  · have ho : (b+a)/10=1 := by omega
    have hP : P=2*b+a-19 := by dsimp [P]; omega
    have hP6 : P≠6 := by omega
    have hP15 : P≠15 := by omega
    have hEP : E=p ++ [P] := by
      rw [hE,hraw,ho]
      simpa [List.append_assoc] using
        (trim_snoc_phase 6 (p ++ [P])).trans
          (trim_keep_terminal 6 P p hP6)
    have hlen : (xs ++ [b]).length≤E.length := by
      rw [hEP]
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    exact ⟨p,P,hEP,hP6,hP15,hlen⟩

private theorem growing_length_of_terminal
    (c k target : Nat) (hc : c=6 ∨ c=12)
    (hk : (if 10≤c then 1 else 0)=k)
    (ht : (if c=6 then 12 else 6)=target)
    (xs : List Nat) (b : Nat) (hB : Bounded (xs ++ [b]))
    (hg : (Charge.normalize (xs ++ [b]).reverse k).2=1)
    (hterminal : c+(b+(norm xs 0).2)/10-10*k+(b+k)%10≠target) :
    (Charge.step c (xs ++ [b])).2.length=(xs ++ [b]).length+1 := by
  have hg' : (norm (xs ++ [b]).reverse k).2=1 := by
    simpa only [normalize_eq_norm] using hg
  obtain ⟨p,hraw⟩:=raw_growing_suffix c k xs b hk hg'
  have hkeep : trim target (rawWord c (xs ++ [b]))=
      rawWord c (xs ++ [b]) := by
    rw [hraw]
    exact trim_keep_terminal target _ p hterminal
  have hstep : (Charge.step c (xs ++ [b])).2=
      trim target (rawWord c (xs ++ [b])) := by
    simpa only [ht] using core_step_raw c (xs ++ [b]) hc hB
  calc
    (Charge.step c (xs ++ [b])).2.length =
        (trim target (rawWord c (xs ++ [b]))).length :=
      congrArg List.length hstep
    _ = (rawWord c (xs ++ [b])).length := congrArg List.length hkeep
    _ = (xs ++ [b]).length+1 := raw_length c (xs ++ [b])

private theorem six_flat_twelve_grow_length (xs : List Nat) (b : Nat)
    (hB : Bounded (xs ++ [b]))
    (hcanonical : Charge.trim 6 (xs ++ [b])=xs ++ [b])
    (hb2 : 2≤b)
    (hflat : (Charge.normalize (xs ++ [b]).reverse 0).2=0)
    (hgrow : (Charge.normalize (Charge.step 6 (xs ++ [b])).2.reverse 1).2=1) :
    (xs ++ [b]).length+1≤
      (Charge.step 12 (Charge.step 6 (xs ++ [b])).2).2.length := by
  let E:=(Charge.step 6 (xs ++ [b])).2
  obtain ⟨p,w,hEp,hw4,hw12,hlen⟩:=
    flat_six_terminal xs b hB hcanonical hb2 hflat
  have hEp' : E=p ++ [w] := hEp
  have hBE : Bounded E := core_step_bounded 6 (xs ++ [b]) (Or.inl rfl) hB
  have hBW : Bounded (p ++ [w]) := by simpa only [hEp'] using hBE
  have hp : Bounded p := by
    intro x hx
    exact hBW x (by simp [hx])
  have ha : (norm p 0).2≤1 := norm_carry_bound p 0 hp (by omega)
  have hw : w≤18 := hBW w (by simp)
  have ht : 12+(w+(norm p 0).2)/10-10*1+(w+1)%10≠6 := by omega
  have hg : (Charge.normalize (p ++ [w]).reverse 1).2=1 := by
    change (Charge.normalize E.reverse 1).2=1 at hgrow
    simpa only [hEp'] using hgrow
  have hD : (Charge.step 12 E).2.length=E.length+1 := by
    rw [hEp']
    exact growing_length_of_terminal 12 1 6 (Or.inr rfl) rfl rfl p w hBW hg ht
  have hlen' : (xs ++ [b]).length≤E.length := hlen
  change (xs ++ [b]).length+1≤(Charge.step 12 E).2.length
  omega

private theorem twelve_flat_six_grow_length (xs : List Nat) (b : Nat)
    (hB : Bounded (xs ++ [b]))
    (hcanonical : Charge.trim 12 (xs ++ [b])=xs ++ [b])
    (hb16 : b≤16)
    (hflat : (Charge.normalize (xs ++ [b]).reverse 1).2=0)
    (hgrow : (Charge.normalize (Charge.step 12 (xs ++ [b])).2.reverse 0).2=1) :
    (xs ++ [b]).length+1≤
      (Charge.step 6 (Charge.step 12 (xs ++ [b])).2).2.length := by
  let E:=(Charge.step 12 (xs ++ [b])).2
  obtain ⟨p,w,hEp,hw6,hw15,hlen⟩:=
    flat_twelve_terminal xs b hB hcanonical hb16 hflat
  have hEp' : E=p ++ [w] := hEp
  have hBE : Bounded E := core_step_bounded 12 (xs ++ [b]) (Or.inr rfl) hB
  have hBW : Bounded (p ++ [w]) := by simpa only [hEp'] using hBE
  have hp : Bounded p := by
    intro x hx
    exact hBW x (by simp [hx])
  have ha : (norm p 0).2≤1 := norm_carry_bound p 0 hp (by omega)
  have hw : w≤18 := hBW w (by simp)
  have ht : 6+(w+(norm p 0).2)/10-10*0+(w+0)%10≠12 := by omega
  have hg : (Charge.normalize (p ++ [w]).reverse 0).2=1 := by
    change (Charge.normalize E.reverse 0).2=1 at hgrow
    simpa only [hEp'] using hgrow
  have hD : (Charge.step 6 E).2.length=E.length+1 := by
    rw [hEp']
    exact growing_length_of_terminal 6 0 12 (Or.inl rfl) rfl rfl p w hBW hg ht
  have hlen' : (xs ++ [b]).length≤E.length := hlen
  change (xs ++ [b]).length+1≤(Charge.step 6 E).2.length
  omega

/-- Canonical bulk6, actual flat clock0 then growing clock1.
The terminal lower guard is explicit; it is not inferred from boundedness
or zero charge. A protected preceding growing image may supply it. -/
theorem canonical_six_flat_growing_pair_length
    (B : List Nat) (hB : ∀ x ∈ B, x≤18)
    (hcanonical : Charge.trim 6 B=B)
    (hterminal : ∃ xs : List Nat, ∃ b : Nat, B=xs ++ [b] ∧ 2≤b)
    (hflat : (Charge.normalize B.reverse 0).2=0)
    (hgrow : (Charge.normalize (Charge.step 6 B).2.reverse 1).2=1) :
    B.length+1≤(Charge.step 12 (Charge.step 6 B).2).2.length := by
  obtain ⟨xs,b,rfl,hb⟩:=hterminal
  exact six_flat_twelve_grow_length xs b hB hcanonical hb hflat hgrow

/-- Canonical bulk12, actual flat clock0 then growing clock1.
This opposite alignment requires the terminal upper guard<=16. -/
theorem canonical_twelve_flat_growing_pair_length
    (B : List Nat) (hB : ∀ x ∈ B, x≤18)
    (hcanonical : Charge.trim 12 B=B)
    (hterminal : ∃ xs : List Nat, ∃ b : Nat, B=xs ++ [b] ∧ b≤16)
    (hflat : (Charge.normalize B.reverse 1).2=0)
    (hgrow : (Charge.normalize (Charge.step 12 B).2.reverse 0).2=1) :
    B.length+1≤(Charge.step 6 (Charge.step 12 B).2).2.length := by
  obtain ⟨xs,b,rfl,hb⟩:=hterminal
  exact twelve_flat_six_grow_length xs b hB hcanonical hb hflat hgrow

#print axioms canonical_six_flat_growing_pair_length
#print axioms canonical_twelve_flat_growing_pair_length
end NeutralNineCap.CanonicalCapPairGrowth
