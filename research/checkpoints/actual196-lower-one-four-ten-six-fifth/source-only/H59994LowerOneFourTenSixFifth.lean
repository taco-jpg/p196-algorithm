import P196.Actual196TwoFourteenOuterOneZeroTenThreeSixteenHistory

/-! SOURCE_ONLY_UNCOMPILED.
New fifth-coordinate refinement of the already accepted CP158/159 actual
four-coordinate ancestry. Both earlier witnesses and all original maps,
clocks, widths, modes and ports are retained. No inverse is evaluated.
The target fifth10+z, z<2, forces growing-source fifthz and then the same
nongrowing predecessor fifth10*p, with the exact remaining carry equation. -/
namespace P196.Actual196NongrowthAdjacency.H59994LowerOneFourTenSixFifth
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterOneZero
set_option autoImplicit false
set_option Elab.async false

def FifthHistory (t L z : Nat) (d : Nat → Nat) : Prop :=
  ∃ (e : Nat → Nat) (K p : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 8≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧ p<2 ∧
    wordPrefix (columnSum e K) 4=[10,3+9*p,16,9] ∧
    NineSixteenContinuationPorts (columnSum e K) K 1 p 1 1 p 1 0 0 ∧
    9≤K ∧ wordPrefix (columnSum e K) 5=[10,3+9*p,16,9,z] ∧
    DecimalDigits.carry (columnSum e K) 5=0 ∧
    (z=1 → 10≤K ∧ 11≤L) ∧
    ∃ (f : Nat → Nat) (J b : Nat),
      Canonical (orbit 196 ((t-1)-1)) f J ∧ J=K ∧
      nextWidth (columnSum f J) J=K ∧
      (∀ i, i<K → nextColumns (columnSum f J) J i=columnSum e K i) ∧
      DecimalDigits.carry (columnSum f J) J=0 ∧
      NoOverflow [10,3+9*p,16,9] (wordPrefix (columnSum f J) 4) 0 0 ∧
      b<2 ∧ (p=1 → b=0) ∧
      wordPrefix (columnSum f J) 4=[5,1+5*p,18-10*p,4+5*b] ∧
      NineSixteenContinuationPorts (columnSum f J) J 0 0 (1-p) b 0 (1-p) 0 p ∧
      wordPrefix (columnSum f J) 5=[5,1+5*p,18-10*p,4+5*b,10*p] ∧
      ((p=0 ∧ columnSum f J 4=0 ∧ b+DecimalDigits.carry (columnSum f J) (J-5)=z) ∨
       (p=1 ∧ columnSum f J 4=10 ∧ DecimalDigits.carry (columnSum f J) (J-5)=z))

private theorem growing_fifth
    (q : Nat → Nat) (K z : Nat)
    (ad : Admissible K q) (room : 5≤K) (zbit : z<2)
    (mode : DecimalDigits.carry q K=1) (q3 : q 3=9)
    (low4 : DecimalDigits.carry q 4=1)
    (high4 : DecimalDigits.carry q (K-4)=0)
    (output4 : nextColumns q K 4=10+z) :
    q 4=z ∧ DecimalDigits.carry q 5=0 := by
  have cutBound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have qBound := ad.2.2.1 4 (by omega)
  have reverse := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,high4] at reverse
  have delay := folded_delay_update q K 3 (by omega) ad.2.2.2.1
  rw [show K-1-3=K-4 by omega,q3,high4] at delay
  have emitted := folded_emission_overflow q K 4 (by omega) mode
  rw [output4,low4,delay] at emitted
  have fifth : q 4=z := by omega
  have carry5 : DecimalDigits.carry q 5=0 := by
    change (q 4+DecimalDigits.carry q 4)/10=0
    rw [fifth,low4]
    omega
  exact ⟨fifth,carry5⟩

private theorem nongrowing_fifth
    (q : Nat → Nat) (K p b z : Nat)
    (ad : Admissible K q) (room : 5≤K)
    (mode : DecimalDigits.carry q K=0)
    (pbit : p<2) (bbit : b<2) (zbit : z<2) (relation : p=1 → b=0)
    (low4 : DecimalDigits.carry q 4=b)
    (high4 : DecimalDigits.carry q (K-4)=p)
    (output4 : nextColumns q K 4=z) :
    (p=0 ∧ q 4=0 ∧ b+DecimalDigits.carry q (K-5)=z) ∨
    (p=1 ∧ q 4=10 ∧ DecimalDigits.carry q (K-5)=z) := by
  have cutBound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have qBound := ad.2.2.1 4 (by omega)
  have reverse := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,high4] at reverse
  have emitted := folded_emission_no_overflow q K 4 (by omega) ad.2.2.2.1 mode
  rw [output4,low4,show K-1-4=K-5 by omega] at emitted
  have choices : p=0 ∨ p=1 := by omega
  rcases choices with zero | one
  · have fifth : q 4=0 := by omega
    exact Or.inl ⟨zero,fifth,by omega⟩
  · have bzero : b=0 := relation one
    have fifth : q 4=10 := by omega
    exact Or.inr ⟨one,fifth,by omega⟩

theorem fifth_history_forget
    (t L z : Nat) (d : Nat → Nat) (history : FifthHistory t L z d) :
    ∃ e K p, Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 8≤K ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧ p<2 ∧
      wordPrefix (columnSum e K) 4=[10,3+9*p,16,9] ∧
      NineSixteenContinuationPorts (columnSum e K) K 1 p 1 1 p 1 0 0 ∧
      TenThreeSixteenPreviousHistory (t-1) K p e := by
  obtain ⟨e,K,p,canE,width,room8,widthE,mapE,modeE,pbit,wordE,portsE,
    _wide,_fiveE,_low5E,_oneWide,f,J,b,canF,same,widthF,mapF,modeF,inverse,
    bbit,relation,wordF,portsF,_fiveF,_small⟩ := history
  refine ⟨e,K,p,canE,width,room8,widthE,mapE,modeE,pbit,wordE,portsE,?_⟩
  exact ⟨wordE,room8,f,J,b,canF,same,widthF,mapF,modeF,inverse,
    bbit,relation,wordF,portsF⟩

#print axioms fifth_history_forget

theorem actual_one_four_ten_six_small_fifth_history
    (t L z : Nat) (d : Nat → Nat) (zbit : z<2) (room : 5≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[1,4,10,6,10+z]) :
    FifthHistory t L z d := by
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (columnSum d L) 4=[1,4,10,6] at four
  obtain ⟨e,K,p,canE,width,room8,widthE,mapE,modeE,pbit,wordE,portsE⟩ :=
    actual_one_four_ten_six_growing_history t L d room can four
  let qE := columnSum e K
  have adE : Admissible K qE := canonical_admissible _ _ _ canE
  have q3 := congrArg (fun xs : List Nat => xs.getD 3 0) wordE
  change qE 3=9 at q3
  have current4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change columnSum d L 4=10+z at current4
  have output4 : nextColumns qE K 4=10+z :=
    (mapE 4 (by omega)).trans current4
  have smallE := growing_fifth qE K z adE (by omega) zbit modeE q3
    portsE.2.2.2.1 portsE.2.2.2.2.2.2.2.1 output4
  have fiveE := congrArg (fun xs : List Nat => xs++[qE 4]) wordE
  change wordPrefix qE 5=[10,3+9*p,16,9,qE 4] at fiveE
  rw [smallE.1] at fiveE
  have wide : 9≤K :=
    ten_three_sixteen_nine_terminal_width K p e pbit (by omega) adE wordE portsE
  have oneWide : z=1 → 10≤K ∧ 11≤L := by
    intro one
    have notNine : K≠9 := by
      intro nine
      have center := adE.2.2.2.2 4 (by omega) (by omega)
      rw [smallE.1,one] at center
      omega
    constructor <;> omega
  have previous := actual_ten_three_sixteen_nine_previous
    (t-1) K p e pbit (by omega) canE wordE
  obtain ⟨_retainedWord,_retainedRoom,f,J,b,canF,same,widthF,mapF,modeF,
    inverse,bbit,relation,wordF,portsF⟩ := previous
  let qF := columnSum f J
  have adF : Admissible J qF := canonical_admissible _ _ _ canF
  have image4 : nextColumns qF J 4=z :=
    (mapF 4 (by omega)).trans smallE.1
  have selectedF := nongrowing_fifth qF J p b z adF (by omega) modeF
    pbit bbit zbit relation portsF.2.2.2.1 portsF.2.2.2.2.2.2.2.1 image4
  have valueF : qF 4=10*p := by
    rcases selectedF with ⟨zero,fifth,_cut⟩ | ⟨one,fifth,_cut⟩ <;> omega
  have fiveF := congrArg (fun xs : List Nat => xs++[qF 4]) wordF
  change wordPrefix qF 5=[5,1+5*p,18-10*p,4+5*b,qF 4] at fiveF
  rw [valueF] at fiveF
  exact ⟨e,K,p,canE,width,room8,widthE,mapE,modeE,pbit,wordE,portsE,
    wide,fiveE,smallE.2,oneWide,f,J,b,canF,same,widthF,mapF,modeF,inverse,
    bbit,relation,wordF,portsF,fiveF,selectedF⟩

#print axioms actual_one_four_ten_six_small_fifth_history
end P196.Actual196NongrowthAdjacency.H59994LowerOneFourTenSixFifth
