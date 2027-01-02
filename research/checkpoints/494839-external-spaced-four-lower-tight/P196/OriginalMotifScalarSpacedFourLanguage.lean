import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Universal temporal block language for the
calendar FFFG repeated any positive number of times. This is a new
finite rank certificate on port-block/seam states, not a rerun of the
twelve-clock graph. The physical adapter must retain both actual
digit streams at every shared temporal seam. -/
namespace P196.OriginalMotifScalarSpacedFourLanguage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 0

private def digits : List Nat := [0,1,2,3,4,5,6,7,8,9]
private def bits : List Nat := [0,1]
private def bit (v t : Nat) : Nat := v/2^t%2

def seam (a b : Nat) : Nat := 10*a+b

def mask4 (f : Nat → Nat) : Nat := f 0+2*f 1+4*f 2+8*f 3

def blockPort (l h : Nat → Nat) (d : Nat) : Nat :=
  (mask4 l*16+mask4 h)*10+d

/-- Reverse a single four-clock block, retaining its input and output
temporal seam. The last edge grows, so the preceding stored digit
is exactly the outgoing high digit at the block's right temporal seam. -/
private def scan (ll hh d oldDelay : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → List (Nat × Nat)
  | 0,_,a,b,l,h => [(seam a b,(l*16+h)*10+oldDelay)]
  | fuel+1,t,ao,bo,l,h =>
    let raw := if t=3 then d else bo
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
  scan (s/10/16) (s/10%16) (s%10) (z%10) 4 3 (z/10) (z%10) 0 0

private def reverseMask (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => reverseMask f k+f (3-k)*2^(3-k)

private theorem reverseMask_four (f : Nat → Nat) :
    reverseMask f 4=mask4 f := by
  simp [reverseMask,mask4] <;> omega

/-- Every genuine inverse four-clock temporal block is represented,
including arbitrary, distinct digit pairs at its two temporal ends.
The caller, not this lemma, must join those ends cyclically. -/
theorem blockBack_of_cells
    (s : Nat) (a b lin hout : Nat → Nat)
    (ha : ∀ t, t≤4 → a t<10) (hb : ∀ t, t≤4 → b t<10)
    (hli : ∀ t, t<4 → lin t≤1)
    (hl : ∀ t, t<4 →
      (a t+b t+lin t)/10=(s/10/16)/2^t%2)
    (ha' : ∀ t, t<4 → a (t+1)=(a t+b t+lin t)%10)
    (hh : ∀ t, t<4 →
      hout t=(a t+b t+(s/10%16)/2^t%2)/10)
    (hb' : ∀ t, t<4 →
      (a t+b t+(s/10%16)/2^t%2)%10=
        (if t=3 then s%10 else b (t+1))) :
    (seam (a 0) (b 0),blockPort lin hout (b 4))∈
      blockBack s (seam (a 4) (b 4)) := by
  let ll := s/10/16
  let hh' := s/10%16
  let d := s%10
  have go : ∀ fuel, fuel≤4 →
      (seam (a 0) (b 0),blockPort lin hout (b 4))∈
        scan ll hh' d (b 4) fuel (fuel-1) (a fuel) (b fuel)
          (reverseMask lin (4-fuel)) (reverseMask hout (4-fuel)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro _
      change _ ∈ [(seam (a 0) (b 0),
        (reverseMask lin 4*16+reverseMask hout 4)*10+b 4)]
      rw [reverseMask_four,reverseMask_four]
      simp [blockPort]
    | succ t ih =>
      intro ht
      have ht4 : t<4 := by omega
      have hsub : t+1-1=t := by omega
      have hacc : 4-t=(4-(t+1))+1 := by omega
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
          (if t=3 then d else b (t+1)) := hb' t ht4
      have highEq : hout t=(a t+b t+bit hh' t)/10 := hh t ht4
      have splitEq : a t+b t-a t=b t := by omega
      have ale : a t≤a t+b t := by omega
      have idx : 3-(4-(t+1))=t := by omega
      have next := ih (by omega)
      simp only [scan,List.mem_flatMap]
      refine ⟨lin t,hj,?_⟩
      rw [if_pos jle,qEq,if_pos (And.intro qBound rawEq)]
      simp only [List.mem_flatMap]
      refine ⟨a t,hdigit,?_⟩
      rw [if_pos (And.intro ale (show a t+b t-a t<10 by omega)),splitEq]
      rw [hacc] at next
      simpa only [reverseMask,idx,highEq] using next
  have hb4 := hb 4 (by decide)
  have hdiv : seam (a 4) (b 4)/10=a 4 := by unfold seam; omega
  have hmod : seam (a 4) (b 4)%10=b 4 := by unfold seam; omega
  unfold blockBack
  rw [hdiv,hmod]
  simpa only [ll,hh',d,reverseMask] using go 4 (by decide)


def ports : List Nat := [20,21,200,201,358,359,423,424,437,438,538,539,603,604,617,618,662,663,676,677,741,742,842,843,856,857,921,922,1079,1259,1300,1480,1637,1638,1702,1703,1716,1717,1817,1818,1882,1883,1896,1897,1941,1942,1955,1956,2020,2021,2121,2122,2135,2136,2200,2201,2358,2359,2538,2539]

def previousPorts : Nat → List Nat
  | 20 => [423,603,662,842,1702,1882,1941,2121]
  | 21 => [423,603,662,842,1702,1882,1941,2121]
  | 200 => [20,200,741,921,2020,2200]
  | 201 => [20,200,741,921,2020,2200]
  | 358 => [358,538,1079,1259,1637,1817,2358,2538]
  | 359 => [358,538,1079,1259,1637,1817,2358,2538]
  | 423 => [424,604,663,843,1703,1883,1942,2122]
  | 424 => [424,604,663,843,1703,1883,1942,2122]
  | 437 => [359,539,1638,1818,2359,2539]
  | 438 => [359,539,1638,1818,2359,2539]
  | 538 => [437,617,676,856,1716,1896,1955,2135]
  | 539 => [437,617,676,856,1716,1896,1955,2135]
  | 603 => [21,201,742,922,1300,1480,2021,2201]
  | 604 => [21,201,742,922,1300,1480,2021,2201]
  | 617 => [438,618,677,857,1717,1897,1956,2136]
  | 618 => [438,618,677,857,1717,1897,1956,2136]
  | 662 => [423,603,662,842,1702,1882,1941,2121]
  | 663 => [423,603,662,842,1702,1882,1941,2121]
  | 676 => [358,538,1079,1259,1637,1817,2358,2538]
  | 677 => [358,538,1079,1259,1637,1817,2358,2538]
  | 741 => [424,604,663,843,1703,1883,1942,2122]
  | 742 => [424,604,663,843,1703,1883,1942,2122]
  | 842 => [20,200,741,921,2020,2200]
  | 843 => [20,200,741,921,2020,2200]
  | 856 => [437,617,676,856,1716,1896,1955,2135]
  | 857 => [437,617,676,856,1716,1896,1955,2135]
  | 921 => [21,201,742,922,1300,1480,2021,2201]
  | 922 => [21,201,742,922,1300,1480,2021,2201]
  | 1079 => [359,539,1638,1818,2359,2539]
  | 1259 => [438,618,677,857,1717,1897,1956,2136]
  | 1300 => [423,603,662,842,1702,1882,1941,2121]
  | 1480 => [20,200,741,921,2020,2200]
  | 1637 => [358,538,1079,1259,1637,1817,2358,2538]
  | 1638 => [358,538,1079,1259,1637,1817,2358,2538]
  | 1702 => [424,604,663,843,1703,1883,1942,2122]
  | 1703 => [424,604,663,843,1703,1883,1942,2122]
  | 1716 => [359,539,1638,1818,2359,2539]
  | 1717 => [359,539,1638,1818,2359,2539]
  | 1817 => [437,617,676,856,1716,1896,1955,2135]
  | 1818 => [437,617,676,856,1716,1896,1955,2135]
  | 1882 => [21,201,742,922,1300,1480,2021,2201]
  | 1883 => [21,201,742,922,1300,1480,2021,2201]
  | 1896 => [438,618,677,857,1717,1897,1956,2136]
  | 1897 => [438,618,677,857,1717,1897,1956,2136]
  | 1941 => [423,603,662,842,1702,1882,1941,2121]
  | 1942 => [423,603,662,842,1702,1882,1941,2121]
  | 1955 => [358,538,1079,1259,1637,1817,2358,2538]
  | 1956 => [358,538,1079,1259,1637,1817,2358,2538]
  | 2020 => [424,604,663,843,1703,1883,1942,2122]
  | 2021 => [424,604,663,843,1703,1883,1942,2122]
  | 2121 => [20,200,741,921,2020,2200]
  | 2122 => [20,200,741,921,2020,2200]
  | 2135 => [437,617,676,856,1716,1896,1955,2135]
  | 2136 => [437,617,676,856,1716,1896,1955,2135]
  | 2200 => [21,201,742,922,1300,1480,2021,2201]
  | 2201 => [21,201,742,922,1300,1480,2021,2201]
  | 2358 => [359,539,1638,1818,2359,2539]
  | 2359 => [359,539,1638,1818,2359,2539]
  | 2538 => [438,618,677,857,1717,1897,1956,2136]
  | 2539 => [438,618,677,857,1717,1897,1956,2136]
  | _ => []

private def rankRow : Nat → List Nat
  | 20 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,5,0,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0]
  | 21 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,5,0,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0]
  | 200 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,5,0,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0]
  | 201 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,5,0,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0]
  | 358 => [0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,0,5,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 359 => [0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,0,5,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 423 => [0,1,4,4,0,0,0,0,0,0,1,4,4,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 424 => [0,0,2,1,1,4,4,0,0,0,0,2,1,1,4,4,0,0,0,0,2,1,1,4,4,0,0,0,0,0,1,1,3,3,0,0,0,0,0,0,1,3,3,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 437 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,4,4,1,0,0,0,0,0,0,4,4,1,1,0,0,0,0,0,4,4,1,1,2,0,0,0,0,4,4,1,1,2,0,0,0,0,4,4,1,1,2,0,0]
  | 438 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,4,4,1,0,0,0,0,0,0,4,4,1,0]
  | 538 => [0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,0,5,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 539 => [0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,0,5,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 603 => [0,1,4,4,0,0,0,0,0,0,1,4,4,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 604 => [0,0,2,1,1,4,4,0,0,0,0,2,1,1,4,4,0,0,0,0,2,1,1,4,4,0,0,0,0,0,1,1,4,4,0,0,0,0,0,0,1,4,4,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 617 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,4,4,1,0,0,0,0,0,0,3,3,1,1,0,0,0,0,0,3,3,1,1,2,0,0,0,0,4,4,1,1,2,0,0,0,0,4,4,1,1,2,0,0]
  | 618 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,3,3,1,0,0,0,0,0,0,4,4,1,0]
  | 662 => [0,1,4,4,0,0,0,0,0,0,1,4,4,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 663 => [0,0,2,1,1,4,4,0,0,0,0,2,1,1,4,4,0,0,0,0,2,1,1,4,4,0,0,0,0,0,1,1,3,3,0,0,0,0,0,0,1,3,3,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 676 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,4,4,1,0,0,0,0,0,0,4,4,1,1,0,0,0,0,0,4,4,1,1,2,0,0,0,0,4,4,1,1,2,0,0,0,0,4,4,1,1,2,0,0]
  | 677 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,4,4,1,0,0,0,0,0,0,4,4,1,0]
  | 741 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,5,0,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0]
  | 742 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,5,0,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0]
  | 842 => [0,1,4,4,0,0,0,0,0,0,1,4,4,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 843 => [0,0,2,1,1,4,4,0,0,0,0,2,1,1,4,4,0,0,0,0,2,1,1,4,4,0,0,0,0,0,1,1,4,4,0,0,0,0,0,0,1,4,4,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 856 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,4,4,1,0,0,0,0,0,0,3,3,1,1,0,0,0,0,0,3,3,1,1,2,0,0,0,0,4,4,1,1,2,0,0,0,0,4,4,1,1,2,0,0]
  | 857 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,3,3,1,0,0,0,0,0,0,4,4,1,0]
  | 921 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,5,0,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0]
  | 922 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,5,0,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0]
  | 1079 => [0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,0,5,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1259 => [0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,0,5,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1300 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,5,0,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0]
  | 1480 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,5,0,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0]
  | 1637 => [0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,0,5,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1638 => [0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,0,5,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1702 => [0,1,4,4,0,0,0,0,0,0,1,3,3,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1703 => [0,0,2,1,1,4,4,0,0,0,0,2,1,1,4,4,0,0,0,0,2,1,1,3,3,0,0,0,0,0,1,1,3,3,0,0,0,0,0,0,1,4,4,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1716 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,4,4,1,0,0,0,0,0,0,4,4,1,1,0,0,0,0,0,4,4,1,1,2,0,0,0,0,4,4,1,1,2,0,0,0,0,4,4,1,1,2,0,0]
  | 1717 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,4,4,1,0,0,0,0,0,0,4,4,1,0]
  | 1817 => [0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,0,5,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1818 => [0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,0,5,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1882 => [0,1,4,4,0,0,0,0,0,0,1,4,4,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1883 => [0,0,2,1,1,4,4,0,0,0,0,2,1,1,4,4,0,0,0,0,2,1,1,4,4,0,0,0,0,0,1,1,4,4,0,0,0,0,0,0,1,4,4,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1896 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,3,3,1,0,0,0,0,0,0,3,3,1,1,0,0,0,0,0,4,4,1,1,2,0,0,0,0,4,4,1,1,2,0,0,0,0,4,4,1,1,2,0,0]
  | 1897 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,4,4,1,0,0,0,0,0,0,4,4,1,0]
  | 1941 => [0,1,4,4,0,0,0,0,0,0,1,3,3,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1942 => [0,0,2,1,1,4,4,0,0,0,0,2,1,1,4,4,0,0,0,0,2,1,1,3,3,0,0,0,0,0,1,1,3,3,0,0,0,0,0,0,1,4,4,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1955 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,4,4,1,0,0,0,0,0,0,4,4,1,1,0,0,0,0,0,4,4,1,1,2,0,0,0,0,4,4,1,1,2,0,0,0,0,4,4,1,1,2,0,0]
  | 1956 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,4,4,1,0,0,0,0,0,0,4,4,1,0]
  | 2020 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,5,0,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0]
  | 2021 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,5,0,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0]
  | 2121 => [0,1,4,4,0,0,0,0,0,0,1,4,4,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 2122 => [0,0,2,1,1,4,4,0,0,0,0,2,1,1,4,4,0,0,0,0,2,1,1,4,4,0,0,0,0,0,1,1,4,4,0,0,0,0,0,0,1,4,4,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 2135 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,4,4,0,0,0,0,0,0,0,3,3,1,0,0,0,0,0,0,3,3,1,1,0,0,0,0,0,4,4,1,1,2,0,0,0,0,4,4,1,1,2,0,0,0,0,4,4,1,1,2,0,0]
  | 2136 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,3,3,0,0,0,0,0,0,0,4,4,1,0,0,0,0,0,0,4,4,1,0]
  | 2200 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,1,5,0,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0,1,1,5,5,0,0,0,0,0]
  | 2201 => [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,0,0,0,0,0,0,2,1,0,5,0,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0,0,0,2,1,0,5,5,0,0]
  | 2358 => [0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,0,5,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 2359 => [0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,0,5,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 2538 => [0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,5,5,0,1,2,0,0,0,0,0,5,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 2539 => [0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,5,5,1,1,0,0,0,0,0,0,5,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | _ => []

def rank (s z : Nat) : Nat := (rankRow s).getD z 0


/-- Vertex = next-spatial port block and its right temporal seam.
An edge goes backward in temporal order to the previous block and
emits the restored port of the CURRENT block. -/
def edges (s z : Nat) : List (Nat × Nat × Nat) :=
  (blockBack s z).flatMap fun v =>
    (previousPorts s).map fun p => (p,v.1,v.2)

theorem edge_of_block (s z p b o : Nat)
    (hp : p∈previousPorts s) (hb : (b,o)∈blockBack s z) :
    (p,b,o)∈edges s z := by
  unfold edges
  exact List.mem_flatMap.mpr ⟨(b,o),hb,List.mem_map.mpr ⟨p,hp,rfl⟩⟩

private def seams : List Nat := List.range 100

private def RankOK (s : Nat) : Prop :=
  ∀ z∈seams, ∀ e∈edges s z,
    rank s z≤rank e.1 e.2.1 ∧
      (rank s z=rank e.1 e.2.1 → e.2.2∈ports)

private def PairOK (s : Nat) : Prop :=
  ∀ z∈seams, ∀ e∈edges s z,
    rank s z=rank e.1 e.2.1 →
      ∀ f∈edges e.1 e.2.1,
        rank e.1 e.2.1=rank f.1 f.2.1 →
          f.2.2∈previousPorts e.2.2

/-! Each concrete input port has its own kernel-decidable rank and
two-edge check. No untrusted graph search or SCC label is assumed. -/
private theorem rank_20 : RankOK 20 := by unfold RankOK; decide
private theorem pair_20 : PairOK 20 := by unfold PairOK; decide
private theorem rank_21 : RankOK 21 := by unfold RankOK; decide
private theorem pair_21 : PairOK 21 := by unfold PairOK; decide
private theorem rank_200 : RankOK 200 := by unfold RankOK; decide
private theorem pair_200 : PairOK 200 := by unfold PairOK; decide
private theorem rank_201 : RankOK 201 := by unfold RankOK; decide
private theorem pair_201 : PairOK 201 := by unfold PairOK; decide
private theorem rank_358 : RankOK 358 := by unfold RankOK; decide
private theorem pair_358 : PairOK 358 := by unfold PairOK; decide
private theorem rank_359 : RankOK 359 := by unfold RankOK; decide
private theorem pair_359 : PairOK 359 := by unfold PairOK; decide
private theorem rank_423 : RankOK 423 := by unfold RankOK; decide
private theorem pair_423 : PairOK 423 := by unfold PairOK; decide
private theorem rank_424 : RankOK 424 := by unfold RankOK; decide
private theorem pair_424 : PairOK 424 := by unfold PairOK; decide
private theorem rank_437 : RankOK 437 := by unfold RankOK; decide
private theorem pair_437 : PairOK 437 := by unfold PairOK; decide
private theorem rank_438 : RankOK 438 := by unfold RankOK; decide
private theorem pair_438 : PairOK 438 := by unfold PairOK; decide
private theorem rank_538 : RankOK 538 := by unfold RankOK; decide
private theorem pair_538 : PairOK 538 := by unfold PairOK; decide
private theorem rank_539 : RankOK 539 := by unfold RankOK; decide
private theorem pair_539 : PairOK 539 := by unfold PairOK; decide
private theorem rank_603 : RankOK 603 := by unfold RankOK; decide
private theorem pair_603 : PairOK 603 := by unfold PairOK; decide
private theorem rank_604 : RankOK 604 := by unfold RankOK; decide
private theorem pair_604 : PairOK 604 := by unfold PairOK; decide
private theorem rank_617 : RankOK 617 := by unfold RankOK; decide
private theorem pair_617 : PairOK 617 := by unfold PairOK; decide
private theorem rank_618 : RankOK 618 := by unfold RankOK; decide
private theorem pair_618 : PairOK 618 := by unfold PairOK; decide
private theorem rank_662 : RankOK 662 := by unfold RankOK; decide
private theorem pair_662 : PairOK 662 := by unfold PairOK; decide
private theorem rank_663 : RankOK 663 := by unfold RankOK; decide
private theorem pair_663 : PairOK 663 := by unfold PairOK; decide
private theorem rank_676 : RankOK 676 := by unfold RankOK; decide
private theorem pair_676 : PairOK 676 := by unfold PairOK; decide
private theorem rank_677 : RankOK 677 := by unfold RankOK; decide
private theorem pair_677 : PairOK 677 := by unfold PairOK; decide
private theorem rank_741 : RankOK 741 := by unfold RankOK; decide
private theorem pair_741 : PairOK 741 := by unfold PairOK; decide
private theorem rank_742 : RankOK 742 := by unfold RankOK; decide
private theorem pair_742 : PairOK 742 := by unfold PairOK; decide
private theorem rank_842 : RankOK 842 := by unfold RankOK; decide
private theorem pair_842 : PairOK 842 := by unfold PairOK; decide
private theorem rank_843 : RankOK 843 := by unfold RankOK; decide
private theorem pair_843 : PairOK 843 := by unfold PairOK; decide
private theorem rank_856 : RankOK 856 := by unfold RankOK; decide
private theorem pair_856 : PairOK 856 := by unfold PairOK; decide
private theorem rank_857 : RankOK 857 := by unfold RankOK; decide
private theorem pair_857 : PairOK 857 := by unfold PairOK; decide
private theorem rank_921 : RankOK 921 := by unfold RankOK; decide
private theorem pair_921 : PairOK 921 := by unfold PairOK; decide
private theorem rank_922 : RankOK 922 := by unfold RankOK; decide
private theorem pair_922 : PairOK 922 := by unfold PairOK; decide
private theorem rank_1079 : RankOK 1079 := by unfold RankOK; decide
private theorem pair_1079 : PairOK 1079 := by unfold PairOK; decide
private theorem rank_1259 : RankOK 1259 := by unfold RankOK; decide
private theorem pair_1259 : PairOK 1259 := by unfold PairOK; decide
private theorem rank_1300 : RankOK 1300 := by unfold RankOK; decide
private theorem pair_1300 : PairOK 1300 := by unfold PairOK; decide
private theorem rank_1480 : RankOK 1480 := by unfold RankOK; decide
private theorem pair_1480 : PairOK 1480 := by unfold PairOK; decide
private theorem rank_1637 : RankOK 1637 := by unfold RankOK; decide
private theorem pair_1637 : PairOK 1637 := by unfold PairOK; decide
private theorem rank_1638 : RankOK 1638 := by unfold RankOK; decide
private theorem pair_1638 : PairOK 1638 := by unfold PairOK; decide
private theorem rank_1702 : RankOK 1702 := by unfold RankOK; decide
private theorem pair_1702 : PairOK 1702 := by unfold PairOK; decide
private theorem rank_1703 : RankOK 1703 := by unfold RankOK; decide
private theorem pair_1703 : PairOK 1703 := by unfold PairOK; decide
private theorem rank_1716 : RankOK 1716 := by unfold RankOK; decide
private theorem pair_1716 : PairOK 1716 := by unfold PairOK; decide
private theorem rank_1717 : RankOK 1717 := by unfold RankOK; decide
private theorem pair_1717 : PairOK 1717 := by unfold PairOK; decide
private theorem rank_1817 : RankOK 1817 := by unfold RankOK; decide
private theorem pair_1817 : PairOK 1817 := by unfold PairOK; decide
private theorem rank_1818 : RankOK 1818 := by unfold RankOK; decide
private theorem pair_1818 : PairOK 1818 := by unfold PairOK; decide
private theorem rank_1882 : RankOK 1882 := by unfold RankOK; decide
private theorem pair_1882 : PairOK 1882 := by unfold PairOK; decide
private theorem rank_1883 : RankOK 1883 := by unfold RankOK; decide
private theorem pair_1883 : PairOK 1883 := by unfold PairOK; decide
private theorem rank_1896 : RankOK 1896 := by unfold RankOK; decide
private theorem pair_1896 : PairOK 1896 := by unfold PairOK; decide
private theorem rank_1897 : RankOK 1897 := by unfold RankOK; decide
private theorem pair_1897 : PairOK 1897 := by unfold PairOK; decide
private theorem rank_1941 : RankOK 1941 := by unfold RankOK; decide
private theorem pair_1941 : PairOK 1941 := by unfold PairOK; decide
private theorem rank_1942 : RankOK 1942 := by unfold RankOK; decide
private theorem pair_1942 : PairOK 1942 := by unfold PairOK; decide
private theorem rank_1955 : RankOK 1955 := by unfold RankOK; decide
private theorem pair_1955 : PairOK 1955 := by unfold PairOK; decide
private theorem rank_1956 : RankOK 1956 := by unfold RankOK; decide
private theorem pair_1956 : PairOK 1956 := by unfold PairOK; decide
private theorem rank_2020 : RankOK 2020 := by unfold RankOK; decide
private theorem pair_2020 : PairOK 2020 := by unfold PairOK; decide
private theorem rank_2021 : RankOK 2021 := by unfold RankOK; decide
private theorem pair_2021 : PairOK 2021 := by unfold PairOK; decide
private theorem rank_2121 : RankOK 2121 := by unfold RankOK; decide
private theorem pair_2121 : PairOK 2121 := by unfold PairOK; decide
private theorem rank_2122 : RankOK 2122 := by unfold RankOK; decide
private theorem pair_2122 : PairOK 2122 := by unfold PairOK; decide
private theorem rank_2135 : RankOK 2135 := by unfold RankOK; decide
private theorem pair_2135 : PairOK 2135 := by unfold PairOK; decide
private theorem rank_2136 : RankOK 2136 := by unfold RankOK; decide
private theorem pair_2136 : PairOK 2136 := by unfold PairOK; decide
private theorem rank_2200 : RankOK 2200 := by unfold RankOK; decide
private theorem pair_2200 : PairOK 2200 := by unfold PairOK; decide
private theorem rank_2201 : RankOK 2201 := by unfold RankOK; decide
private theorem pair_2201 : PairOK 2201 := by unfold PairOK; decide
private theorem rank_2358 : RankOK 2358 := by unfold RankOK; decide
private theorem pair_2358 : PairOK 2358 := by unfold PairOK; decide
private theorem rank_2359 : RankOK 2359 := by unfold RankOK; decide
private theorem pair_2359 : PairOK 2359 := by unfold PairOK; decide
private theorem rank_2538 : RankOK 2538 := by unfold RankOK; decide
private theorem pair_2538 : PairOK 2538 := by unfold PairOK; decide
private theorem rank_2539 : RankOK 2539 := by unfold RankOK; decide
private theorem pair_2539 : PairOK 2539 := by unfold PairOK; decide

private theorem checked_rank (s : Nat) (hs : s∈ports) : RankOK s := by
  have h : s=20 ∨ s=21 ∨ s=200 ∨ s=201 ∨ s=358 ∨ s=359 ∨ s=423 ∨ s=424 ∨ s=437 ∨ s=438 ∨ s=538 ∨ s=539 ∨ s=603 ∨ s=604 ∨ s=617 ∨ s=618 ∨ s=662 ∨ s=663 ∨ s=676 ∨ s=677 ∨ s=741 ∨ s=742 ∨ s=842 ∨ s=843 ∨ s=856 ∨ s=857 ∨ s=921 ∨ s=922 ∨ s=1079 ∨ s=1259 ∨ s=1300 ∨ s=1480 ∨ s=1637 ∨ s=1638 ∨ s=1702 ∨ s=1703 ∨ s=1716 ∨ s=1717 ∨ s=1817 ∨ s=1818 ∨ s=1882 ∨ s=1883 ∨ s=1896 ∨ s=1897 ∨ s=1941 ∨ s=1942 ∨ s=1955 ∨ s=1956 ∨ s=2020 ∨ s=2021 ∨ s=2121 ∨ s=2122 ∨ s=2135 ∨ s=2136 ∨ s=2200 ∨ s=2201 ∨ s=2358 ∨ s=2359 ∨ s=2538 ∨ s=2539 := by simpa [ports] using hs
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst s; exact rank_20
  · subst s; exact rank_21
  · subst s; exact rank_200
  · subst s; exact rank_201
  · subst s; exact rank_358
  · subst s; exact rank_359
  · subst s; exact rank_423
  · subst s; exact rank_424
  · subst s; exact rank_437
  · subst s; exact rank_438
  · subst s; exact rank_538
  · subst s; exact rank_539
  · subst s; exact rank_603
  · subst s; exact rank_604
  · subst s; exact rank_617
  · subst s; exact rank_618
  · subst s; exact rank_662
  · subst s; exact rank_663
  · subst s; exact rank_676
  · subst s; exact rank_677
  · subst s; exact rank_741
  · subst s; exact rank_742
  · subst s; exact rank_842
  · subst s; exact rank_843
  · subst s; exact rank_856
  · subst s; exact rank_857
  · subst s; exact rank_921
  · subst s; exact rank_922
  · subst s; exact rank_1079
  · subst s; exact rank_1259
  · subst s; exact rank_1300
  · subst s; exact rank_1480
  · subst s; exact rank_1637
  · subst s; exact rank_1638
  · subst s; exact rank_1702
  · subst s; exact rank_1703
  · subst s; exact rank_1716
  · subst s; exact rank_1717
  · subst s; exact rank_1817
  · subst s; exact rank_1818
  · subst s; exact rank_1882
  · subst s; exact rank_1883
  · subst s; exact rank_1896
  · subst s; exact rank_1897
  · subst s; exact rank_1941
  · subst s; exact rank_1942
  · subst s; exact rank_1955
  · subst s; exact rank_1956
  · subst s; exact rank_2020
  · subst s; exact rank_2021
  · subst s; exact rank_2121
  · subst s; exact rank_2122
  · subst s; exact rank_2135
  · subst s; exact rank_2136
  · subst s; exact rank_2200
  · subst s; exact rank_2201
  · subst s; exact rank_2358
  · subst s; exact rank_2359
  · subst s; exact rank_2538
  · subst s; exact rank_2539

private theorem checked_pair (s : Nat) (hs : s∈ports) : PairOK s := by
  have h : s=20 ∨ s=21 ∨ s=200 ∨ s=201 ∨ s=358 ∨ s=359 ∨ s=423 ∨ s=424 ∨ s=437 ∨ s=438 ∨ s=538 ∨ s=539 ∨ s=603 ∨ s=604 ∨ s=617 ∨ s=618 ∨ s=662 ∨ s=663 ∨ s=676 ∨ s=677 ∨ s=741 ∨ s=742 ∨ s=842 ∨ s=843 ∨ s=856 ∨ s=857 ∨ s=921 ∨ s=922 ∨ s=1079 ∨ s=1259 ∨ s=1300 ∨ s=1480 ∨ s=1637 ∨ s=1638 ∨ s=1702 ∨ s=1703 ∨ s=1716 ∨ s=1717 ∨ s=1817 ∨ s=1818 ∨ s=1882 ∨ s=1883 ∨ s=1896 ∨ s=1897 ∨ s=1941 ∨ s=1942 ∨ s=1955 ∨ s=1956 ∨ s=2020 ∨ s=2021 ∨ s=2121 ∨ s=2122 ∨ s=2135 ∨ s=2136 ∨ s=2200 ∨ s=2201 ∨ s=2358 ∨ s=2359 ∨ s=2538 ∨ s=2539 := by simpa [ports] using hs
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst s; exact pair_20
  · subst s; exact pair_21
  · subst s; exact pair_200
  · subst s; exact pair_201
  · subst s; exact pair_358
  · subst s; exact pair_359
  · subst s; exact pair_423
  · subst s; exact pair_424
  · subst s; exact pair_437
  · subst s; exact pair_438
  · subst s; exact pair_538
  · subst s; exact pair_539
  · subst s; exact pair_603
  · subst s; exact pair_604
  · subst s; exact pair_617
  · subst s; exact pair_618
  · subst s; exact pair_662
  · subst s; exact pair_663
  · subst s; exact pair_676
  · subst s; exact pair_677
  · subst s; exact pair_741
  · subst s; exact pair_742
  · subst s; exact pair_842
  · subst s; exact pair_843
  · subst s; exact pair_856
  · subst s; exact pair_857
  · subst s; exact pair_921
  · subst s; exact pair_922
  · subst s; exact pair_1079
  · subst s; exact pair_1259
  · subst s; exact pair_1300
  · subst s; exact pair_1480
  · subst s; exact pair_1637
  · subst s; exact pair_1638
  · subst s; exact pair_1702
  · subst s; exact pair_1703
  · subst s; exact pair_1716
  · subst s; exact pair_1717
  · subst s; exact pair_1817
  · subst s; exact pair_1818
  · subst s; exact pair_1882
  · subst s; exact pair_1883
  · subst s; exact pair_1896
  · subst s; exact pair_1897
  · subst s; exact pair_1941
  · subst s; exact pair_1942
  · subst s; exact pair_1955
  · subst s; exact pair_1956
  · subst s; exact pair_2020
  · subst s; exact pair_2021
  · subst s; exact pair_2121
  · subst s; exact pair_2122
  · subst s; exact pair_2135
  · subst s; exact pair_2136
  · subst s; exact pair_2200
  · subst s; exact pair_2201
  · subst s; exact pair_2358
  · subst s; exact pair_2359
  · subst s; exact pair_2538
  · subst s; exact pair_2539

def goodWord (v : Nat → Nat) : Prop :=
  ∀ j, v j∈ports ∧ v (j+1)∈previousPorts (v j)

/-- Every finite positive periodic temporal cycle of exact reverse
blocks preserves the two-letter port language. The rank is monotone
along every permitted edge and therefore CONSTANT on any cyclic
walk; the finite two-edge certificate then preserves adjacency. -/
theorem reverse_block_cycle_closed
    (n : Nat) (hn : 0<n) (v z o : Nat → Nat)
    (hv : goodWord v)
    (hz : ∀ j, z j<100)
    (hperiod : ∀ j, v (j+n)=v j ∧ z (j+n)=z j)
    (hblock : ∀ j, (z (j+1),o j)∈blockBack (v j) (z j)) :
    goodWord o := by
  have hed : ∀ j, (v (j+1),z (j+1),o j)∈edges (v j) (z j) :=
    fun j => edge_of_block _ _ _ _ _ (hv j).2 (hblock j)
  have hzmem : ∀ j, z j∈seams := by
    intro j
    exact List.mem_range.mpr (hz j)
  let R := fun j => rank (v j) (z j)
  have hmono : ∀ j, R j≤R (j+1) := by
    intro j
    exact (checked_rank (v j) (hv j).1 (z j) (hzmem j) _ (hed j)).1
  have htail : ∀ j k, R j≤R (j+k) := by
    intro j k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => exact Nat.le_trans ih (hmono (j+k))
  have heq : ∀ j, R j=R (j+1) := by
    intro j
    have ht := htail (j+1) (n-1)
    have hidx : j+1+(n-1)=j+n := by omega
    rw [hidx] at ht
    have hr : R (j+n)=R j := by
      dsimp [R]
      rw [(hperiod j).1,(hperiod j).2]
    rw [hr] at ht
    exact Nat.le_antisymm (hmono j) ht
  intro j
  refine ⟨?_,?_⟩
  · exact (checked_rank (v j) (hv j).1 (z j) (hzmem j) _ (hed j)).2 (heq j)
  · exact checked_pair (v j) (hv j).1 (z j) (hzmem j)
      _ (hed j) (heq j) _ (hed (j+1)) (heq (j+1))

theorem endpoints :
    1703∈ports ∧ 1703∈previousPorts 1703 ∧
    856∈ports ∧ 856∈previousPorts 856 ∧ 81∉ports := by decide

/-- Abstract all-period obstruction for a genuine periodic sequence
of four-clock blocks across every spatial cut. No bound on spatial
length or positive number of temporal blocks is imposed. -/
theorem spaced_four_abstract_obstruction
    (n k : Nat) (hn : 0<n) (s z : Nat → Nat → Nat)
    (hinit : s 0 0=81)
    (hterminal : (∀ j, s k j=1703) ∨ (∀ j, s k j=856))
    (hs : ∀ i, i≤k → ∀ j, s i (j+n)=s i j)
    (hz : ∀ i, i<k → ∀ j, z i (j+n)=z i j)
    (hzb : ∀ i, i<k → ∀ j, z i j<100)
    (hblock : ∀ i, i<k → ∀ j,
      (z i (j+1),s i j)∈blockBack (s (i+1) j) (z i j)) : False := by
  have htop : goodWord (s k) := by
    intro j
    rcases hterminal with h|h
    · rw [h j,h (j+1)]
      exact ⟨endpoints.1,endpoints.2.1⟩
    · rw [h j,h (j+1)]
      exact ⟨endpoints.2.2.1,endpoints.2.2.2.1⟩
  have inv : ∀ r, r≤k → goodWord (s (k-r)) := by
    intro r
    induction r with
    | zero =>
      intro _
      simpa only [Nat.sub_zero] using htop
    | succ r ih =>
      intro hr
      let i := k-(r+1)
      have hi : i<k := by dsimp [i]; omega
      have hidx : i+1=k-r := by dsimp [i]; omega
      have hv := ih (by omega)
      rw [←hidx] at hv
      exact reverse_block_cycle_closed n hn (s (i+1)) (z i) (s i) hv
        (hzb i hi) (fun j => ⟨hs (i+1) (by omega) j,hz i hi j⟩) (hblock i hi)
  have hb := (inv k (Nat.le_refl _)) 0
  rw [Nat.sub_self,hinit] at hb
  exact endpoints.2.2.2.2 hb.1

#print axioms blockBack_of_cells
#print axioms edge_of_block
#print axioms reverse_block_cycle_closed
#print axioms endpoints
#print axioms spaced_four_abstract_obstruction
end P196.OriginalMotifScalarSpacedFourLanguage
