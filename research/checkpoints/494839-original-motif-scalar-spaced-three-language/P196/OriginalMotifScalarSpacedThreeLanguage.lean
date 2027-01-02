import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Exact inverse of one F-F-G block with
both actual temporal digit-pair seams and the growth-delayed high digit.
This is the three-clock specialization of the existing four-clock
local-cell argument, not a new fixed-period graph search. No invariant
language, cyclic rank, actual packed-path exclusion, or196 result is
claimed by these definitions. -/
namespace P196.OriginalMotifScalarSpacedThreeLanguage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private def digits : List Nat := [0,1,2,3,4,5,6,7,8,9]
private def bits : List Nat := [0,1]
private def bit (v t : Nat) : Nat := v/2^t%2

def seam (a b : Nat) : Nat := 10*a+b

def mask3 (f : Nat → Nat) : Nat := f 0+2*f 1+4*f 2

def blockPort (l h : Nat → Nat) (d : Nat) : Nat :=
  (mask3 l*8+mask3 h)*10+d

/-- Reverse a single three-clock block, retaining its input and output
temporal seam. The last edge grows, so the preceding stored digit
is exactly the outgoing high digit at the block's right temporal seam. -/
private def scan (ll hh d oldDelay : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,a,b,l,h => [(seam a b,(l*8+h)*10+oldDelay)]
  | fuel+1,t,ao,bo,l,h =>
    let raw := if t=2 then d else bo
    let total := ao+10*bit ll t
    bits.flatMap fun j =>
      if j≤total then
        let q := total-j
        let high := q+bit hh t
        if q≤18 ∧ high%10=raw then
          digits.flatMap fun a =>
            if a≤q ∧ q-a<10 then
              scan ll hh d oldDelay fuel (t-1) a (q-a)
                (l+j*2^t) (h+(high/10)*2^t)
            else []
        else []
      else []

def blockBack (s z : Nat) : List (Nat × Nat) :=
  scan (s/10/8) (s/10%8) (s%10) (z%10) 3 2 (z/10) (z%10) 0 0

private def reverseMask (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => reverseMask f k+f (2-k)*2^(2-k)

private theorem reverseMask_three (f : Nat → Nat) :
    reverseMask f 3=mask3 f := by
  simp [reverseMask,mask3] <;> omega

/-- Every genuine inverse three-clock temporal block is represented,
including arbitrary, distinct digit pairs at its two temporal ends.
The caller, not this lemma, must join those ends cyclically. -/
theorem blockBack_of_cells
    (s : Nat) (a b lin hout : Nat → Nat)
    (ha : ∀ t, t≤3 → a t<10) (hb : ∀ t, t≤3 → b t<10)
    (hli : ∀ t, t<3 → lin t≤1)
    (hl : ∀ t, t<3 →
      (a t+b t+lin t)/10=(s/10/8)/2^t%2)
    (ha' : ∀ t, t<3 → a (t+1)=(a t+b t+lin t)%10)
    (hh : ∀ t, t<3 →
      hout t=(a t+b t+(s/10%8)/2^t%2)/10)
    (hb' : ∀ t, t<3 →
      (a t+b t+(s/10%8)/2^t%2)%10=
        (if t=2 then s%10 else b (t+1))) :
    (seam (a 0) (b 0),blockPort lin hout (b 3))∈
      blockBack s (seam (a 3) (b 3)) := by
  let ll := s/10/8
  let hh' := s/10%8
  let d := s%10
  have go : ∀ fuel, fuel≤3 →
      (seam (a 0) (b 0),blockPort lin hout (b 3))∈
        scan ll hh' d (b 3) fuel (fuel-1) (a fuel) (b fuel)
          (reverseMask lin (3-fuel)) (reverseMask hout (3-fuel)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro _
      change _ ∈ [(seam (a 0) (b 0),
        (reverseMask lin 3*8+reverseMask hout 3)*10+b 3)]
      rw [reverseMask_three,reverseMask_three]
      simp [blockPort]
    | succ t ih =>
      intro ht
      have ht4 : t<3 := by omega
      have hsub : t+1-1=t := by omega
      have hacc : 3-t=(3-(t+1))+1 := by omega
      rw [hsub]
      have hj : lin t∈bits := by simp [bits]; have := hli t ht4; omega
      have hdigit : a t∈digits := by simp [digits]; have := ha t (by omega); omega
      have hat := ha t (by omega)
      have hbt := hb t (by omega)
      have carryEq : (a t+b t+lin t)/10=bit ll t := hl t ht4
      have outEq := ha' t ht4
      have totalEq : a (t+1)+10*bit ll t=a t+b t+lin t := by
        rw [outEq,←carryEq]
        omega
      have jle : lin t≤a (t+1)+10*bit ll t := by omega
      have qEq : a (t+1)+10*bit ll t-lin t=a t+b t := by omega
      have qBound : a t+b t≤18 := by omega
      have rawEq : (a t+b t+bit hh' t)%10=
          (if t=2 then d else b (t+1)) := hb' t ht4
      have highEq : hout t=(a t+b t+bit hh' t)/10 := hh t ht4
      have splitEq : a t+b t-a t=b t := by omega
      have ale : a t≤a t+b t := by omega
      have idx : 2-(3-(t+1))=t := by omega
      have next := ih (by omega)
      simp only [scan,List.mem_flatMap]
      refine ⟨lin t,hj,?_⟩
      rw [if_pos jle,qEq,if_pos (And.intro qBound rawEq)]
      simp only [List.mem_flatMap]
      refine ⟨a t,hdigit,?_⟩
      rw [if_pos (And.intro ale (show a t+b t-a t<10 by omega)),splitEq]
      rw [hacc] at next
      simpa only [reverseMask,idx,highEq] using next
  have hb4 := hb 3 (by decide)
  have hdiv : seam (a 3) (b 3)/10=a 3 := by unfold seam; omega
  have hmod : seam (a 3) (b 3)%10=b 3 := by unfold seam; omega
  unfold blockBack
  rw [hdiv,hmod]
  simpa only [ll,hh',d,reverseMask] using go 3 (by decide)

/-- Exact encodings of the two alternating homogeneous middle phases
and the outer zero-low/one-after-growth boundary. This is arithmetic
only; the actual physical realization is a separate obligation. -/
theorem uniform_endpoints :
    blockPort (fun t => t%2) (fun t => t%2) 6 = 186 ∧
    blockPort (fun t => 1-t%2) (fun t => 1-t%2) 3 = 453 ∧
    blockPort (fun _ => 0) (fun t => if t=2 then 1 else 0) 1 = 41 := by
  decide

#print axioms seam
#print axioms mask3
#print axioms blockPort
#print axioms blockBack
#print axioms blockBack_of_cells
#print axioms uniform_endpoints
end P196.OriginalMotifScalarSpacedThreeLanguage
