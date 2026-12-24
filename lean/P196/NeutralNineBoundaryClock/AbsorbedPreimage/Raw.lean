import P196.NeutralNineBoundaryClock.GainTwo

/-! Exact two-edge port bookkeeping for a whole predecessor block.
The odd normalization is the accepted aligned relation. No finite-state
census or physical cap conclusion is asserted by this raw adapter alone. -/
namespace NeutralNineBoundaryClock.AbsorbedPreimage
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.AlternatingCharge
open NeutralNineTailBudget
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Remove only the first emitted coefficient of the even window. The
remaining coefficients do not depend on its unused incoming high digit. -/
def inner (A : List Nat) (l h L : Nat) : List Nat :=
  (window A l h [L] [0] []).tail

theorem window_snoc (A : List Nat) (x l h L b : Nat) :
    window (A++[x]) l h [L] [b] [] =
      window A l ((x+h)/10) [(x+exitCarry A l)%10] [b] [] ++
        [L+(x+h)%10] := by
  induction A generalizing l b with
  | nil => rfl
  | cons a A ih =>
    simp only [List.cons_append,NeutralEvenBarrier.window_cons,ih,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,exitCarry]

theorem inner_snoc (A : List Nat) (x l h L : Nat) :
    inner (A++[x]) l h L =
      inner A l ((x+h)/10) ((x+exitCarry A l)%10) ++ [L+(x+h)%10] := by
  unfold inner
  rw [window_snoc]
  cases A with
  | nil => rfl
  | cons a A => rw [NeutralEvenBarrier.window_cons]; rfl

theorem inner_length (A : List Nat) (l h L : Nat) :
    (inner A l h L).length=A.length := by
  cases A with
  | nil => rfl
  | cons a A =>
    simp only [inner,NeutralEvenBarrier.window_cons,List.tail_cons]
    simp [window,digits_length]

theorem aligned_snoc (A : List Nat) (x l h : Nat) :
    NeutralRunInverse.aligned (A++[x]) l h =
      NeutralRunInverse.aligned A l ((x+h)/10) ++
        [(x+exitCarry A l)%10+(x+h)%10] := by
  rw [aligned_append]
  rfl

/-- Ports at one right-to-left cut. lo/hi belong to the original even
source; oddLo/oddHi belong to its actual emitted word. digit is the true
low digit just to the right of this cut. -/
structure Port where
  lo : Nat
  hi : Nat
  digit : Nat
  oddLo : Nat
  oddHi : Nat
  deriving DecidableEq, Repr

def emitted (s : Port) (x : Nat) : Nat :=
  s.digit+(x+s.hi)%10

/-- One actual original coefficient is shared by the even normalization
and the next neutral odd cell. The two low inlets are true carry bits. -/
structure Step (s : Port) (x : Nat) (t : Port) : Prop where
  coefficient_bound : x≤18
  low_in_bound : t.lo≤1
  odd_low_in_bound : t.oddLo≤1
  low_eq : (x+t.lo)/10=s.lo
  high_eq : t.hi=(x+s.hi)/10
  digit_eq : t.digit=(x+t.lo)%10
  odd_low_eq : (emitted s x+t.oddLo)/10=s.oddLo
  odd_high_eq : t.oddHi=(emitted s x+s.oddHi)/10
  neutral_eq : (emitted s x+t.oddLo)%10+(emitted s x+s.oddHi)%10=9

inductive Walk : Port → List Nat → Port → Prop where
  | nil (s : Port) : Walk s [] s
  | cons {s t u : Port} {x : Nat} {A : List Nat}
      (step : Step s x t) (rest : Walk t A u) : Walk s (x::A) u

private theorem walk_reverse (R : List Nat) (l h L a e : Nat)
    (hl : l≤1) (hh : h≤1) (hL : L≤9) (ha : a≤1) (he : e≤1)
    (hV : bounded R.reverse)
    (hY : bounded (inner R.reverse l h L))
    (hn : NeutralRunInverse.aligned (inner R.reverse l h L) a e =
      List.replicate R.reverse.length 9) :
    ∃ t, Walk
      ⟨exitCarry R.reverse l,h,L,exitCarry (inner R.reverse l h L) a,e⟩ R t ∧
      t.lo=l ∧ t.hi=exitCarry R h ∧ t.oddLo=a ∧
      t.oddHi=exitCarry (inner R.reverse l h L).reverse e := by
  induction R generalizing l h L a e with
  | nil => exact ⟨_,Walk.nil _,rfl,rfl,rfl,rfl⟩
  | cons x R ih =>
    let A := R.reverse
    let b := exitCarry A l
    let Z := inner A l ((x+h)/10) ((x+b)%10)
    let y := L+(x+h)%10
    let p := exitCarry Z a
    have hR : (x::R).reverse=A++[x] := by simp only [List.reverse_cons,A]
    rw [hR] at hV hY hn ⊢
    have hx : x≤18 := hV x (by simp)
    have hA : bounded A := fun u hu => hV u (List.mem_append_left _ hu)
    have hb : b≤1 := exit_bound A l hl hA
    have hh' : (x+h)/10≤1 := by omega
    have hL' : (x+b)%10≤9 := by omega
    have hYZ : inner (A++[x]) l h L=Z++[y] := by
      simpa only [Z,y,b] using inner_snoc A x l h L
    have hZ : bounded Z := fun u hu =>
      hY u (by rw [hYZ]; exact List.mem_append_left _ hu)
    have hy : y≤18 := hY y (by rw [hYZ]; simp)
    have hp : p≤1 := exit_bound Z a ha hZ
    have he' : (y+e)/10≤1 := by omega
    have hne := hn
    rw [hYZ,aligned_snoc] at hne
    simp only [List.length_append,List.length_singleton] at hne
    change NeutralRunInverse.aligned Z a ((y+e)/10)++
      [(y+p)%10+(y+e)%10]=List.replicate (A.length+1) 9 at hne
    have hrep : List.replicate (A.length+1) 9 =
        List.replicate A.length 9++[9] :=
      List.replicate_append_replicate.symm
    rw [hrep] at hne
    have hrev := congrArg List.reverse hne
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons.injEq] at hrev
    have hcell : (y+p)%10+(y+e)%10=9 := hrev.1
    rw [hcell] at hne
    have hnZ : NeutralRunInverse.aligned Z a ((y+e)/10)=
        List.replicate A.length 9 := List.append_cancel_right hne
    have hsrc : exitCarry (A++[x]) l=(x+b)/10 := by
      rw [exit_append]; rfl
    have hout : exitCarry (inner (A++[x]) l h L) a=(y+p)/10 := by
      rw [hYZ,exit_append]; rfl
    let mid : Port := ⟨b,(x+h)/10,(x+b)%10,p,(y+e)/10⟩
    have hs : Step
        ⟨exitCarry (A++[x]) l,h,L,exitCarry (inner (A++[x]) l h L) a,e⟩ x mid := by
      refine ⟨hx,hb,hp,?_,rfl,rfl,?_,rfl,?_⟩
      · exact hsrc.symm
      · exact hout.symm
      · exact hcell
    obtain ⟨t,ht,tl,th,tol,toh⟩ :=
      ih l ((x+h)/10) ((x+b)%10) a ((y+e)/10)
        hl hh' hL' ha he' hA hZ hnZ
    refine ⟨t,Walk.cons hs ht,tl,?_,tol,?_⟩
    · simpa only [exitCarry] using th
    · rw [hYZ,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append]
      simpa only [exitCarry] using toh

/-- Exact right-to-left composition for an arbitrary-length original block.
All four endpoint carry bits are the actual normalization values. -/
theorem actual_inner_walk (A : List Nat) (l h L a e : Nat)
    (hl : l≤1) (hh : h≤1) (hL : L≤9) (ha : a≤1) (he : e≤1)
    (hA : bounded A) (hY : bounded (inner A l h L))
    (hn : NeutralRunInverse.aligned (inner A l h L) a e =
      List.replicate A.length 9) :
    ∃ t, Walk
      ⟨exitCarry A l,h,L,exitCarry (inner A l h L) a,e⟩ A.reverse t ∧
      t.lo=l ∧ t.hi=exitCarry A.reverse h ∧ t.oddLo=a ∧
      t.oddHi=exitCarry (inner A l h L).reverse e := by
  simpa only [List.reverse_reverse] using
    walk_reverse A.reverse l h L a e hl hh hL ha he
      (by simpa only [List.reverse_reverse] using hA)
      (by simpa only [List.reverse_reverse] using hY)
      (by simpa only [List.reverse_reverse] using hn)

end NeutralNineBoundaryClock.AbsorbedPreimage
