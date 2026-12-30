import P196.Agent2SaturatedProfile.ReturnCertificate

/-! A uniform center discharges the original full-template center equation.
The final carry is the actual selector from Agent109.data. The result
does not choose the outer cap or transition block, prove a closed
certificate, identify an E8 clock, or establish entry from196.
Even total growth for a full checked return is already supplied by
Agent110.Accounting.totalGam_even and is not reproved here. -/
namespace Agent109.Cert.UniformCenterSeam

open Agent109 Agent109.Cert

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem stable_entrance (x : Nat) (hx : x≤18) :
    x+kOf x-10*kOf x=tOf x := by
  unfold tOf kOf
  split <;> omega

private theorem pair_uniform (m x : Nat) :
    pair (List.replicate m x)=List.replicate m (x+x) := by
  simp only [pair,List.reverse_replicate,zipAdd_replicate]

private theorem two_ends_uniform (m x : Nat) :
    [x]++List.replicate m x++[x]=List.replicate (m+2) x := by
  change List.replicate 1 x++
    (List.replicate m x++List.replicate 1 x)=List.replicate (m+2) x
  simp only [List.replicate_append_replicate]
  apply congrArg (fun n=>List.replicate n x)
  omega

private theorem one_end_uniform (m x : Nat) :
    List.replicate m x++[x]=List.replicate (m+1) x := by
  change List.replicate m x++List.replicate 1 x=List.replicate (m+1) x
  simp only [List.replicate_append_replicate]

/-- The original raw center is a uniform block whose length loses exactly
one coefficient in the actual growth branch. This holds for every center
length, with no guessed boundary carry or supplied target center. -/
theorem uniform_center_raw (c : Nat) (B A : Word) (m : Nat)
    (hc : Phase c) (hB : Bounded B) :
    Cr c B A (List.replicate m (18-c))=
      List.replicate
        (m+2-(data c B A (List.replicate m (18-c))).γ)
        (18-(tOf c+tOf c)) := by
  have hd : 18-c≤18 := Nat.sub_le _ _
  have hn := norm_band_tail (18-c) m hd
  have hDC : (data c B A (List.replicate m (18-c))).DC=
      List.replicate m (tOf (18-c)) := by
    change (norm (List.replicate m (18-c)) (kOf (18-c))).1=_
    exact congrArg (fun p : Word×Nat=>p.1) hn
  have hE : (data c B A (List.replicate m (18-c))).e2=kOf (18-c) := by
    change (norm (List.replicate m (18-c)) (kOf (18-c))).2=_
    exact congrArg (fun p : Word×Nat=>p.2) hn
  have hU : u2 c B A (List.replicate m (18-c))=tOf (18-c) := by
    unfold u2
    rw [hE]
    exact stable_entrance (18-c) hd
  have hg := gamma_le c B A (List.replicate m (18-c)) hB
  have hcases : (data c B A (List.replicate m (18-c))).γ=0 ∨
      (data c B A (List.replicate m (18-c))).γ=1 := by omega
  rcases hcases with h0|h1
  · simp only [Cr,h0,ite_true,hDC,hU,Nat.sub_zero]
    rw [two_ends_uniform,pair_uniform,next_complement c hc]
  · have hlen : m+2-1=m+1 := by omega
    simp only [Cr,h1,Nat.one_ne_zero,ite_false,hDC,hU,hlen]
    rw [one_end_uniform,pair_uniform,next_complement c hc]

private theorem parity_credit (ε γ : Nat) (he : ε≤1) (hg : γ≤1) :
    (ε+2-γ)%2≤1 ∧ (ε+2-γ)%2=(ε+γ)%2 ∧
      γ+(ε+2-γ)/2=1+ε*γ := by
  have hr : (ε+2-γ)%2≤1 := by omega
  have hp : (ε+2-γ)%2=(ε+γ)%2 := by omega
  refine ⟨hr,hp,?_⟩
  by_cases h0 : ε=0
  · subst ε
    simp only [Nat.zero_add,Nat.zero_mul,Nat.add_zero]
    omega
  · have h1 : ε=1 := by omega
    subst ε
    simp only [Nat.one_mul]
    omega

/-- For an empty or one-coefficient uniform center, the original checker
center equation has an explicit solution: equal trimming on both sides
and a residual center selected by parity. The same actual carry also
fixes its exact contribution to the inner-band budget. -/
theorem uniform_center_checker_seam (c : Nat) (B A : Word) (ε : Nat)
    (hc : Phase c) (hB : Bounded B) (he : ε≤1) :
    let C := List.replicate ε (18-c)
    let γ := (data c B A C).γ
    let d' := 18-(tOf c+tOf c)
    let k := (ε+2-γ)/2
    let ε' := (ε+2-γ)%2
    Cr c B A C=List.replicate k d'++List.replicate ε' d'++List.replicate k d' ∧
    ε'≤1 ∧ ε'=(ε+γ)%2 ∧ γ+k=1+ε*γ := by
  dsimp only
  have hg := gamma_le c B A (List.replicate ε (18-c)) hB
  have hp := parity_credit ε (data c B A (List.replicate ε (18-c))).γ he hg
  refine ⟨?_,hp.1,hp.2.1,hp.2.2⟩
  rw [uniform_center_raw c B A ε hc hB]
  simp only [List.replicate_append_replicate]
  apply congrArg (fun n=>List.replicate n (18-(tOf c+tOf c)))
  omega

/-- The original LocalOK inner inequality after the explicit center trim.
All outer/transition equations, the nonpalindrome check, and the other
lower-bound conditions remain separate original checker obligations. -/
theorem original_uniform_center_inner_budget (c : Nat) (B A : Word) (ε : Nat)
    (hB : Bounded B) (he : ε≤1) (lo loNext j2 : Nat) :
    let γ := (data c B A (List.replicate ε (18-c))).γ
    loNext+2≤lo+γ+j2+(ε+2-γ)/2 ↔
      loNext+1≤lo+j2+ε*γ := by
  dsimp only
  have hg := gamma_le c B A (List.replicate ε (18-c)) hB
  have hcredit := (parity_credit ε
    (data c B A (List.replicate ε (18-c))).γ he hg).2.2
  omega

#print axioms uniform_center_raw
#print axioms uniform_center_checker_seam
#print axioms original_uniform_center_inner_budget

end Agent109.Cert.UniformCenterSeam
