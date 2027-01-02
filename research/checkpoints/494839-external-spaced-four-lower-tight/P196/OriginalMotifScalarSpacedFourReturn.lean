import P196.OriginalMotifScalarSpacedFourPhysical

/-! SOURCE_ONLY_UNCOMPILED. Compose the new arbitrary-period abstract
language with true-width finite physical blocks. The only cyclic
seam equality imposed is on the actual cap endpoints, never on
carry streams at different widths. -/
namespace P196.OriginalMotifScalarSpacedFourReturn
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarSpacedFourLanguage
open P196.OriginalMotifScalarSpacedFourPhysical
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

/-- For any positive number of four-clock blocks, a closed legal
scalar boundary with exactly one growth at the last edge of every
block is impossible, independent of the cap width. -/
theorem spaced_four_legal_return_impossible
    (S n : Nat) (hS : 0<S) (hn : 0<n)
    (x y d g : Nat → Nat)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hcal : ∀ t, g t=(if t%4=3 then 1 else 0))
    (hx : x (4*n)=x 0) (hy : y (4*n)=y 0)
    (hd : d (4*n)=d 0) : False := by
  let M := grownMiddle g 7
  let W := fun t => S+M t+S
  let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
  let q := fun t => columnSum (e t) (W t)
  let T := fun j => 4*(n-1-j%n)
  let s := fun i j => physicalBlockPort e W i (T j)
  let z := fun i j => physicalSeam e W i (T j+4)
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
  have hfour : ∀ k, d (4*k)=d 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 := htwo (4*k)
      have h2 := htwo (4*k+2)
      rw [show 4*(k+1)=4*k+2+2 by omega,h2,h1,ih]
  have hTd : ∀ j, d (T j)=d 0 := by
    intro j
    exact hfour _
  have hTd1 : ∀ j, d (T j+1)=9-d 0 := by
    intro j
    rw [hf,hTd]
  have hTd2 : ∀ j, d (T j+2)=d 0 := by
    intro j
    rw [htwo,hTd]
  have hTd3 : ∀ j, d (T j+3)=9-d 0 := by
    intro j
    rw [show T j+3=T j+1+2 by omega,htwo,hTd1]
  have hcalendar : ∀ j t, t<4 → g (T j+t)=(if t=3 then 1 else 0) := by
    intro j t ht
    rw [hcal]
    have hm : (T j+t)%4=t := by dsimp [T]; omega
    rw [hm]
  have hcarryTop : ∀ t,
      carry (q t) (W t)=g t := by
    intro t
    exact (P196.OriginalMotifScalarEightPhysicalPorts.packed_legal_edge_columns
      S (M t) _ _ _ _ _ _ _ hS (h t)).1
  have hinit : s 0 0=81 := by
    unfold s physicalBlockPort blockPort mask4
    simp only [Nat.sub_zero, if_pos rfl]
    rw [hcarryTop,hcarryTop,hcarryTop,hcarryTop]
    change (0*16+(g (T 0+0)+2*g (T 0+1)+4*g (T 0+2)+8*g (T 0+3)))*10+1=81
    rw [hcalendar 0 0 (by decide),hcalendar 0 1 (by decide),
      hcalendar 0 2 (by decide),hcalendar 0 3 (by decide)]
    decide
  let C := fun t => if d t=6 then 1 else 0
  have hmidcol : ∀ t i, S≤i → i<S+M t → q t i=2*d t := by
    intro t i hl hu
    exact P196.OriginalMotifScalarEightPhysicalPorts.packed_middle_column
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
  have htermFormula : ∀ j, s (S+1) j=
      blockPort (fun t => C (T j+t)) (fun t => C (T j+t)) (9-d (T j+3)) := by
    intro j
    have hl : (fun t => carry (q (T j+t)) (S+1))=fun t => C (T j+t) :=
      funext (fun t => (hmid (T j+t)).1)
    have hh : (fun t => carry (q (T j+t)) (W (T j+t)-(S+1)))=fun t => C (T j+t) :=
      funext (fun t => (hmid (T j+t)).2.1)
    change blockPort (fun t => carry (q (T j+t)) (S+1))
      (fun t => carry (q (T j+t)) (W (T j+t)-(S+1)))
      (if S+1=0 then 1 else output (q (T j+3)) (W (T j+3)-(S+1)))=_
    rw [hl,hh,if_neg (by omega : S+1≠0),(hmid (T j+3)).2.2]
  have hterm : (∀ j, s (S+1) j=1703) ∨ (∀ j, s (S+1) j=856) := by
    rcases hvalid 0 with h3|h6
    · left
      intro j
      rw [htermFormula]
      simp [blockPort,mask4,C,hTd,hTd1,hTd2,hTd3,h3]
    · right
      intro j
      rw [htermFormula]
      simp [blockPort,mask4,C,hTd,hTd1,hTd2,hTd3,h6]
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
    dsimp [s]
    rw [hTperiod]
  have hzp : ∀ i, i<S+1 → ∀ j, z i (j+n)=z i j := by
    intro i hi j
    dsimp [z]
    rw [hTperiod]
  have hzb : ∀ i, i<S+1 → ∀ j, z i j<100 := by
    intro i hi j
    let t := T j+4
    have hm := hM t
    have ha := (hc t).2.1 i (by dsimp [W]; omega)
    have hb' := (hc t).2.1 (W t-1-i) (by dsimp [W]; omega)
    change 10*e t i+e t (W t-1-i)<100
    omega
  have hwrap : ∀ i, i≤S → physicalSeam e W i (4*n)=physicalSeam e W i 0 := by
    intro i hi
    obtain ⟨ha,hb'⟩ := P196.OriginalMotifScalarEightMembership.packed_outer_pair
      S (M (4*n)) (x (4*n)) (y (4*n)) (d (4*n)) i (hM _) (by omega)
    obtain ⟨ha0,hb0⟩ := P196.OriginalMotifScalarEightMembership.packed_outer_pair
      S (M 0) (x 0) (y 0) (d 0) i (hM _) (by omega)
    change seam (e (4*n) i) (e (4*n) (W (4*n)-1-i))=
      seam (e 0 i) (e 0 (W 0-1-i))
    rw [show e (4*n) i=_ from ha,show e 0 i=_ from ha0,
      show e (4*n) (W (4*n)-1-i)=_ from hb',
      show e 0 (W 0-1-i)=_ from hb0,hx,hy,hd]
  have hnext : ∀ j, T (j+1)+4=T j ∨
      (T (j+1)+4=4*n ∧ T j=0) := by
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
  have hedges : ∀ i, i<S+1 → ∀ j,
      (z i (j+1),s i j)∈blockBack (s (i+1) j) (z i j) := by
    intro i hi j
    have hm := packed_spaced_four_block S x y d g hS h (T j) i (by omega)
      (hcalendar j)
    change (physicalSeam e W i (T j),s i j)∈
      blockBack (s (i+1) j) (z i j) at hm
    have hs : z i (j+1)=physicalSeam e W i (T j) := by
      dsimp [z]
      rcases hnext j with hsame|⟨hlast,hzero⟩
      · rw [hsame]
      · rw [hlast,hzero,hwrap i (by omega)]
    rw [hs]
    exact hm
  exact spaced_four_abstract_obstruction n (S+1) hn s z hinit hterm hsp hzp hzb hedges

/-- Finite-return form: use the existing legal periodic extension.
As the period is 4*n, taking residues modulo the period preserves
the spaced-four growth phase. -/
theorem spaced_four_finite_return_impossible
    (S n : Nat) (hS : 0<S) (hn : 0<n)
    (x y d g : Nat → Nat)
    (h : ∀ t, t<4*n → LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hcal : ∀ t, t<4*n → g t=(if t%4=3 then 1 else 0))
    (hx : x (4*n)=x 0) (hy : y (4*n)=y 0)
    (hd : d (4*n)=d 0) : False := by
  have hp : 0<4*n := by omega
  have he := P196.OriginalMotifScalarFiniteReturn.scalar_legal_finite_return_periodic
    S (4*n) x y d g hp h hx hy hd
  apply spaced_four_legal_return_impossible S n hS hn
    (fun j => x (j%(4*n))) (fun j => y (j%(4*n)))
    (fun j => d (j%(4*n))) (fun j => g (j%(4*n))) he
  · intro t
    have hm : t%(4*n)%4=t%4 := by
      exact Nat.mod_mod_of_dvd t (show 4∣4*n from ⟨n,rfl⟩)
    rw [hcal _ (Nat.mod_lt _ hp),hm]
  · simp
  · simp
  · simp

#print axioms spaced_four_legal_return_impossible
#print axioms spaced_four_finite_return_impossible
end P196.OriginalMotifScalarSpacedFourReturn
