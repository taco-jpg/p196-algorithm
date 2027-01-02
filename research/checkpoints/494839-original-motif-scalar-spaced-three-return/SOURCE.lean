import P196.OriginalMotifScalarSpacedThreePhysical
import P196.OriginalMotifScalarSpacedThreeCertificate
import P196.OriginalMotifScalarFiniteReturn

/-! SOURCE_ONLY_UNCOMPILED. Arbitrary-period uniform F,F,G obstruction.
Actual finite physical blocks are indexed cyclically in reverse time.
Only true cap endpoint digits are identified across the changing-width
wrap. Carry streams at unequal widths are never identified. -/
namespace P196.OriginalMotifScalarSpacedThreeReturn
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarSpacedThreeLanguage
open P196.OriginalMotifScalarSpacedThreePhysical
open P196.OriginalMotifScalarSpacedThreeCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

theorem spaced_three_legal_return_impossible
    (S n : Nat) (hS : 0<S) (hn : 0<n)
    (x y d g : Nat → Nat)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hcal : ∀ t, g t=(if t%3=2 then 1 else 0))
    (hx : x (3*n)=x 0) (hy : y (3*n)=y 0)
    (hd : d (3*n)=d 0) : False := by
  let M := grownMiddle g 7
  let W := fun t => S+M t+S
  let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
  let q := fun t => columnSum (e t) (W t)
  let T := fun j => 3*(n-1-j%n)
  let p := fun i j => physicalBlockPort e W i (T j)
  let tag := fun j => if d (T j)=3 then 0 else 1
  let s := fun i j => 640*tag j+p i j
  let z := fun i j => physicalSeam e W i (T j+3)
  have hM : ∀ t, 7≤M t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      change 7≤M t+g t
      omega
  have hc : ∀ t, Canonical (scalarPacked S (M t) (x t) (y t) (d t)) (e t) (W t) := by
    intro t
    obtain ⟨hxt,hyl,hyu,_,_,_,hdt,_,_,_,_,_⟩ := h t
    exact scalar_packed_canonical S (M t) _ _ _ hS hxt hyl hyu (by omega)
  have hb : ∀ t i, i≤W t → carry (q t) i≤1 := by
    intro t i hi
    exact carry_bounded _ _ (columnSum_bounded _ _ (hc t).2.1) i hi
  have hvalid : ∀ t, d t=3 ∨ d t=6 := by
    intro t
    obtain ⟨_,_,_,_,_,_,hdt,_,_,_,_,_⟩ := h t
    exact hdt
  have hf : ∀ t, d (t+1)=9-d t := by
    intro t
    obtain ⟨_,_,_,_,_,_,_,hdt,_,_,_,_⟩ := h t
    exact hdt
  have htwo : ∀ t, d (t+2)=d t := by
    intro t
    have h1 := hf t
    have h2 := hf (t+1)
    have hv := hvalid t
    omega
  have hthree : ∀ t, d (t+3)=9-d t := by
    intro t
    rw [show t+3=t+1+2 by omega,htwo,hf]
  have hTd1 : ∀ j, d (T j+1)=9-d (T j) := fun j => hf (T j)
  have hTd2 : ∀ j, d (T j+2)=d (T j) := fun j => htwo (T j)
  have hcalendar : ∀ j t, t<3 → g (T j+t)=(if t=2 then 1 else 0) := by
    intro j t ht
    rw [hcal]
    have hm : (T j+t)%3=t := by dsimp [T]; omega
    rw [hm]
  have hcarryTop : ∀ t, carry (q t) (W t)=g t := by
    intro t
    exact (P196.OriginalMotifScalarPackedColumns.packed_legal_edge_columns
      S (M t) _ _ _ _ _ _ _ hS (h t)).1
  have hrawinit : ∀ j, p 0 j=41 := by
    intro j
    unfold p physicalBlockPort blockPort mask3
    simp only [Nat.sub_zero,if_pos rfl]
    rw [hcarryTop,hcarryTop,hcarryTop]
    change (0*8+(g (T j+0)+2*g (T j+1)+4*g (T j+2)))*10+1=41
    rw [hcalendar j 0 (by decide),hcalendar j 1 (by decide),
      hcalendar j 2 (by decide)]
    decide
  have hinit : s 0 0=41 ∨ s 0 0=681 := by
    dsimp [s]
    rw [hrawinit]
    by_cases hd3 : d (T 0)=3
    · left
      simp [tag,hd3]
    · right
      simp [tag,hd3]
  let C := fun t => if d t=6 then 1 else 0
  have hmidcol : ∀ t i, S≤i → i<S+M t → q t i=2*d t := by
    intro t i hl hu
    exact P196.OriginalMotifScalarPackedColumns.packed_middle_column
      S (M t) (x t) (y t) (d t) i hl hu
  have hmid : ∀ t,
      carry (q t) (S+1)=C t ∧
      carry (q t) (W t-(S+1))=C t ∧
      output (q t) (W t-(S+1))=9-d t := by
    intro t
    have hm := hM t
    let r := W t-1-(S+1)
    have hidx : W t-(S+1)=r+1 := by dsimp [W,r]; omega
    have hrl : S≤r := by dsimp [W,r]; omega
    have hru : r<S+M t := by dsimp [W,r]; omega
    have hpl : S≤W t-(S+1) := by dsimp [W]; omega
    have hpu : W t-(S+1)<S+M t := by dsimp [W]; omega
    have hbc := hb t S (by dsimp [W]; omega)
    have hbr := hb t r (by dsimp [r]; omega)
    have hlow : carry (q t) (S+1)=(2*d t+carry (q t) S)/10 := by
      change (q t S+carry (q t) S)/10=_
      rw [hmidcol t S (by omega) (by omega)]
    have hhigh : carry (q t) (W t-(S+1))=(2*d t+carry (q t) r)/10 := by
      rw [hidx]
      change (q t r+carry (q t) r)/10=_
      rw [hmidcol t r hrl hru]
    have hraw : output (q t) (W t-(S+1))=
        (2*d t+carry (q t) (W t-(S+1)))%10 := by
      unfold output
      rw [hmidcol t _ hpl hpu]
    rcases hvalid t with h3|h6
    · simp only [C,h3,show (3:Nat)≠6 by decide,if_neg] at *
      omega
    · simp only [C,h6,if_pos rfl] at *
      omega
  have htermFormula : ∀ j, p (S+1) j=
      blockPort (fun t => C (T j+t)) (fun t => C (T j+t)) (9-d (T j+2)) := by
    intro j
    have hl : (fun t => carry (q (T j+t)) (S+1))=fun t => C (T j+t) :=
      funext (fun t => (hmid (T j+t)).1)
    have hh : (fun t => carry (q (T j+t)) (W (T j+t)-(S+1)))=fun t => C (T j+t) :=
      funext (fun t => (hmid (T j+t)).2.1)
    change blockPort (fun t => carry (q (T j+t)) (S+1))
      (fun t => carry (q (T j+t)) (W (T j+t)-(S+1)))
      (if S+1=0 then 1 else output (q (T j+2)) (W (T j+2)-(S+1)))=_
    rw [hl,hh,if_neg (by omega : S+1≠0),(hmid (T j+2)).2.2]
  have htermValue : ∀ j,
      s (S+1) j=(if d (T j)=3 then 186 else 1093) := by
    intro j
    dsimp only [s]
    rw [htermFormula]
    rcases hvalid (T j) with h3|h6
    · simp [tag,blockPort,mask3,C,hTd1,hTd2,h3]
    · simp [tag,blockPort,mask3,C,hTd1,hTd2,h6]
  have hmodperiod : ∀ j, (j+n)%n=j%n := by
    intro j
    rw [Nat.add_mod]
    simp
  have hTperiod : ∀ j, T (j+n)=T j := by
    intro j
    dsimp [T]
    rw [hmodperiod]
  have hsp : ∀ i, i≤S+1 → ∀ j, s i (j+n)=s i j := by
    intro i hi j
    dsimp [s,p,tag]
    rw [hTperiod]
  have hzp : ∀ i, i<S+1 → ∀ j, z i (j+n)=z i j := by
    intro i hi j
    dsimp [z]
    rw [hTperiod]
  have hzb : ∀ i, i<S+1 → ∀ j, z i j<100 := by
    intro i hi j
    let t := T j+3
    have hm := hM t
    have ha := (hc t).2.1 i (by dsimp [W]; omega)
    have hb' := (hc t).2.1 (W t-1-i) (by dsimp [W]; omega)
    change 10*e t i+e t (W t-1-i)<100
    omega
  have hwrap : ∀ i, i≤S → physicalSeam e W i (3*n)=physicalSeam e W i 0 := by
    intro i hi
    obtain ⟨ha,hb'⟩ := P196.OriginalMotifScalarPackedColumns.packed_outer_pair
      S (M (3*n)) (x (3*n)) (y (3*n)) (d (3*n)) i (hM _) (by omega)
    obtain ⟨ha0,hb0⟩ := P196.OriginalMotifScalarPackedColumns.packed_outer_pair
      S (M 0) (x 0) (y 0) (d 0) i (hM _) (by omega)
    change seam (e (3*n) i) (e (3*n) (W (3*n)-1-i))=
      seam (e 0 i) (e 0 (W 0-1-i))
    rw [show e (3*n) i=_ from ha,show e 0 i=_ from ha0,
      show e (3*n) (W (3*n)-1-i)=_ from hb',
      show e 0 (W 0-1-i)=_ from hb0,hx,hy,hd]
  have hnext : ∀ j, T (j+1)+3=T j ∨
      (T (j+1)+3=3*n ∧ T j=0) := by
    intro j
    have hlt : j%n<n := Nat.mod_lt _ hn
    have hm : (j+1)%n=(j%n+1)%n := by
      rw [Nat.add_mod j 1 n,Nat.add_mod (j%n) 1 n,Nat.mod_mod]
    by_cases he : j%n+1=n
    · right
      dsimp [T]
      rw [hm,he,Nat.mod_self]
      omega
    · left
      have hh : j%n+1<n := by omega
      dsimp [T]
      rw [hm,Nat.mod_eq_of_lt hh]
      omega
  have hadjacent : ∀ j,
      (d (T j)=3 ∧ d (T (j+1))=6) ∨
      (d (T j)=6 ∧ d (T (j+1))=3) := by
    intro j
    have hrel : d (T j)=9-d (T (j+1)) := by
      rcases hnext j with hsame|⟨hlast,hzero⟩
      · simpa only [hsame] using hthree (T (j+1))
      · simpa only [hlast,hzero,hd] using hthree (T (j+1))
    have hj := hvalid (T j)
    have hk := hvalid (T (j+1))
    omega
  have hterm : ∀ j,
      (s (S+1) j=186 ∧ s (S+1) (j+1)=1093) ∨
      (s (S+1) j=1093 ∧ s (S+1) (j+1)=186) := by
    intro j
    rw [htermValue,htermValue]
    rcases hadjacent j with ⟨ha,hb'⟩|⟨ha,hb'⟩
    · simp [ha,hb']
    · simp [ha,hb']
  have hportBound : ∀ i, i≤S+1 → ∀ j, p i j<640 := by
    intro i hi j
    let low := fun t => carry (q (T j+t)) i
    let high := fun t => carry (q (T j+t)) (W (T j+t)-i)
    let digit := if i=0 then 1 else
      output (q (T j+2)) (W (T j+2)-i)
    have hlo : mask3 low<8 := by
      apply mask3_bound
      intro t ht
      have hm := hM (T j+t)
      exact hb (T j+t) i (by dsimp [W]; omega)
    have hhi : mask3 high<8 := by
      apply mask3_bound
      intro t ht
      exact hb (T j+t) (W (T j+t)-i) (by omega)
    have hdigit : digit<10 := by
      dsimp [digit]
      split
      · decide
      · unfold output
        omega
    change (mask3 low*8+mask3 high)*10+digit<640
    omega
  have hedges : ∀ i, i<S+1 → ∀ j,
      (z i (j+1),s i j)∈taggedBlockBack (s (i+1) j) (z i j) := by
    intro i hi j
    have raw := packed_spaced_three_block S x y d g hS h (T j) i
      (by omega) (hcalendar j)
    change (physicalSeam e W i (T j),p i j)∈
      blockBack (p (i+1) j) (z i j) at raw
    have hpbound := hportBound (i+1) (by omega) j
    have hmod : s (i+1) j%640=p (i+1) j := by dsimp [s]; omega
    have hdiv : s (i+1) j/640=tag j := by dsimp [s]; omega
    have raw' : (physicalSeam e W i (T j),p i j)∈
        blockBack (s (i+1) j%640) (z i j) := by
      rw [hmod]
      exact raw
    have tagged := tagged_block_of_block (s (i+1) j) (z i j)
      (physicalSeam e W i (T j)) (p i j) raw'
    rw [hdiv] at tagged
    change (physicalSeam e W i (T j),s i j)∈
      taggedBlockBack (s (i+1) j) (z i j) at tagged
    have hs : z i (j+1)=physicalSeam e W i (T j) := by
      dsimp [z]
      rcases hnext j with hsame|⟨hlast,hzero⟩
      · rw [hsame]
      · rw [hlast,hzero,hwrap i (by omega)]
    rw [hs]
    exact tagged
  exact spaced_three_abstract_obstruction n (S+1) hn s z hinit hterm
    hsp hzp hzb hedges

/-- Restrict the assumptions to the actual finite returned path.
The existing qualified periodification preserves the FFG phase since
the full return length is a multiple of three. -/
theorem spaced_three_finite_return_impossible
    (S n : Nat) (hS : 0<S) (hn : 0<n)
    (x y d g : Nat → Nat)
    (h : ∀ t, t<3*n → LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hcal : ∀ t, t<3*n → g t=(if t%3=2 then 1 else 0))
    (hx : x (3*n)=x 0) (hy : y (3*n)=y 0)
    (hd : d (3*n)=d 0) : False := by
  have hp : 0<3*n := by omega
  have he := P196.OriginalMotifScalarFiniteReturn.scalar_legal_finite_return_periodic
    S (3*n) x y d g hp h hx hy hd
  apply spaced_three_legal_return_impossible S n hS hn
    (fun j => x (j%(3*n))) (fun j => y (j%(3*n)))
    (fun j => d (j%(3*n))) (fun j => g (j%(3*n))) he
  · intro t
    have hm : t%(3*n)%3=t%3 := by
      exact Nat.mod_mod_of_dvd t (show 3∣3*n from ⟨n,rfl⟩)
    rw [hcal _ (Nat.mod_lt _ hp),hm]
  · simp
  · simp
  · simp


#print axioms spaced_three_legal_return_impossible
#print axioms spaced_three_finite_return_impossible
end P196.OriginalMotifScalarSpacedThreeReturn
