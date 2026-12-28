import P196.Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenPostDepartureIncomingProfile

/-! SOURCE_ONLY_UNCOMPILED.
Retain the whole original8 parent and the SAME actual a/N/j witness.
Under the returned U_j=4 branch, classify the following column into ten
correlated U/T/R/G rows. The actual E exclusions fix three next reflected
bits; all remaining alternatives stay explicit. Incoming A phases use the
accepted positive-offset API only for offsets2/3/4. The repeated-four phase
has A9/low1/back0 and child4, so the growing matched-nine ray is not applied.
No new caller guard, width, induction, occurrence or native claim is added. -/
namespace Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFourFollowingProfile

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Audit295.Original24GlobalInterface
open Direct196Nongrowth.K3NotNineEarlierHistoryResidual
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFirstDeparture
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenDepartureHalfWidth
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenPostDepartureIncomingProfile

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def ZeroTenFourFollowingRows (x y z w h b n : Nat) : Prop :=
  (x=4 ∧ y=9 ∧ z=9 ∧ w=9 ∧ h=1 ∧ b=1 ∧ n=1) ∨
  (x=7 ∧ y=14 ∧ z=9 ∧ w=9 ∧ h=0 ∧ b=1 ∧ n=1) ∨
  (x=7 ∧ y=15 ∧ z=10 ∧ w=n ∧ h=1 ∧ b=0) ∨
  (x=7 ∧ y=15 ∧ z=11 ∧ w=2 ∧ h=1 ∧ b=1 ∧ n=0) ∨
  (x=8 ∧ y=16 ∧ z=12 ∧ w=n+4 ∧ h=0 ∧ b=0) ∨
  (x=8 ∧ y=16 ∧ z=13 ∧ w=n+6 ∧ h=0 ∧ b=1) ∨
  (x=8 ∧ y=17 ∧ z=14 ∧ w=9 ∧ h=1 ∧ b=0 ∧ n=1) ∨
  (x=8 ∧ y=17 ∧ z=15 ∧ w=n+10 ∧ h=1 ∧ b=1) ∨
  (x=9 ∧ y=18 ∧ z=16 ∧ w=13 ∧ h=0 ∧ b=0 ∧ n=1) ∨
  (x=9 ∧ y=18 ∧ z=17 ∧ w=n+14 ∧ h=0 ∧ b=1)

private theorem exit_back_index (L i : Nat) : L-1-i=L-(i+1) := by omega

private theorem exit_growing_balance (q : Nat→Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0<i) (hi : i<L)
    (hg : carry q L=1) :
    nextColumns q L i+10*(carry q (i+1)+backCarry q L (i-1)) =
    q i+q (i-1)+carry q i+backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hg
  have hind : L-i+1=L-(i-1) := by omega
  rw [hind] at he
  exact he

private theorem post_nongrowing_balance (q : Nat→Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) (hz : carry q L=0) :
    nextColumns q L i+10*(carry q (i+1)+backCarry q L i) =
      2*q i+carry q i+backCarry q L (i+1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hz
  rw [exit_back_index L i] at he
  exact he

private theorem post_reflected_lower (r b : Nat)
    (hb : b≤1) (he : 1=(r+b)/10) : 9≤r := by
  omega

private theorem exit_growing_departure (g e c b n : Nat)
    (hg : g≤18) (hn : n≤1)
    (hc : c=(g+1)/10) (hb : b=(g+n)/10)
    (he : e+10*(c+b)=g+9+1+b) :
    (g≤8 ∧ e=g+10 ∧ c=0 ∧ b=0) ∨
    (g=9 ∧ c=1 ∧ ((b=0 ∧ e=9) ∨ (b=1 ∧ e=0))) ∨
    (10≤g ∧ e+9=g ∧ c=1 ∧ b=1) := by omega

private theorem exit_guarded_g_exclusions (g e : Nat)
    (hs : (g≤8 ∧ e=g+10) ∨ (g=9) ∨ (10≤g ∧ e+9=g))
    (h3 : e≠3) (h13 : e≠13) (h18 : e≠18) :
    g≠3 ∧ g≠8 ∧ g≠12 := by omega

private theorem four_boundary_indices (L j : Nat)
    (hBoundary : L=2*j+3) : L-3-j=j ∧ L-2-j=j+1 := by omega

private theorem four_boundary_contradiction (u z : Nat)
    (hu : u≤9) (hLow : z+10=15) (hIncoming : u=4+z+1) : False := by omega

private theorem four_strict_half (L j : Nat)
    (hHalf : 2*j+3≤L) (hNot : L≠2*j+3) : 2*j+4≤L := by omega

private theorem four_rooms (N L ell j : Nat)
    (hWidth : N+1=L) (hEll : L+1=ell) (hNext : j+1<N) :
    j<L ∧ j+1<L ∧ j+1<ell := by omega

private theorem four_departure_ports (y z w h b n : Nat)
    (hRows : ZeroTenDepartureRows 4 y z w h b n) :
    y=9 ∧ z=9 ∧ w=9 ∧ h=0 ∧ b=1 ∧ n=1 := by
  unfold ZeroTenDepartureRows at hRows
  rcases hRows with h | h | h | h | h | h | h | h | h | h
  all_goals omega

private theorem four_reflected_zero_upper (x h : Nat)
    (he : 0=(x+h)/10) : x≤9 := by omega

private theorem four_low_zero (x : Nat) (hx : x≤9) : x/10=0 := by omega

private theorem four_middle_gap (y z b : Nat)
    (hb : b≤1) (hz : 9≤z)
    (he : z+10*(y/10+1)=2*y+b) : y=9 ∨ 14≤y := by omega

private theorem four_next_set (x y h : Nat)
    (hLower : 4≤x) (hUpper : x≤9) (hh : h≤1)
    (he : y=2*x+h) (hGap : y=9 ∨ 14≤y) :
    x=4 ∨ x=7 ∨ x=8 ∨ x=9 := by omega

private theorem four_case_four (y z w h b n : Nat)
    (hh : h≤1) (hb : b≤1) (hn : n≤1) (hz : 9≤z)
    (hBack : (z+n)/10=1) (hDU : y=8+h)
    (hTR : z+10*(y/10+1)=2*y+b)
    (hRQ : w+10*(z/10+1)=2*z+n) :
    y=9 ∧ z=9 ∧ w=9 ∧ h=1 ∧ b=1 ∧ n=1 := by omega

private theorem four_case_seven (y z w h b n : Nat)
    (hh : h≤1) (hb : b≤1) (hn : n≤1) (hz : 9≤z)
    (hBack : (z+n)/10=1) (hDU : y=14+h)
    (hTR : z+10*(y/10+1)=2*y+b)
    (hRQ : w+10*(z/10+1)=2*z+n) (hNot3 : w≠3) :
    (y=14 ∧ z=9 ∧ w=9 ∧ h=0 ∧ b=1 ∧ n=1) ∨
    (y=15 ∧ z=10 ∧ w=n ∧ h=1 ∧ b=0) ∨
    (y=15 ∧ z=11 ∧ w=2 ∧ h=1 ∧ b=1 ∧ n=0) := by omega

private theorem four_case_eight (y z w h b n : Nat)
    (hh : h≤1) (hb : b≤1) (hn : n≤1)
    (hDU : y=16+h) (hTR : z+10*(y/10+1)=2*y+b)
    (hRQ : w+10*(z/10+1)=2*z+n) (hNot8 : w≠8) :
    (y=16 ∧ z=12 ∧ w=n+4 ∧ h=0 ∧ b=0) ∨
    (y=16 ∧ z=13 ∧ w=n+6 ∧ h=0 ∧ b=1) ∨
    (y=17 ∧ z=14 ∧ w=9 ∧ h=1 ∧ b=0 ∧ n=1) ∨
    (y=17 ∧ z=15 ∧ w=n+10 ∧ h=1 ∧ b=1) := by omega

private theorem four_case_nine (y z w h b n : Nat)
    (hb : b≤1) (hn : n≤1) (hUBack : (9+h)/10=0)
    (hDU : y=18+h) (hTR : z+10*(y/10+1)=2*y+b)
    (hRQ : w+10*(z/10+1)=2*z+n) (hNot12 : w≠12) :
    (y=18 ∧ z=16 ∧ w=13 ∧ h=0 ∧ b=0 ∧ n=1) ∨
    (y=18 ∧ z=17 ∧ w=n+14 ∧ h=0 ∧ b=1) := by omega

private theorem four_incoming_zero (a c b n z : Nat)
    (ha : a≤18)
    (hIncoming : 4=4+z+b) (hLow : z+10*c=a+1)
    (hBack : b=(a+n)/10) :
    a=9 ∧ z=0 ∧ c=1 ∧ b=0 ∧ n=0 := by omega

private theorem four_growing_nine (e c b : Nat)
    (hGE : ZeroTenGrowingExit 9 e c b) :
    c=1 ∧ (e=0 ∨ e=9) ∧ e+9*b=9 := by
  unfold ZeroTenGrowingExit at hGE
  rcases hGE with h | h | h
  all_goals omega

private theorem four_zero_nine_low (e : Nat)
    (he : e=0 ∨ e=9) : e/10=0 := by omega

private theorem four_nine_back_equal (b n : Nat)
    (hn : n≤1) (he : b=(9+n)/10) : b=n := by omega

private theorem four_row_four_ports (y z w h b n : Nat)
    (hRows : ZeroTenFourFollowingRows 4 y z w h b n) :
    y=9 ∧ z=9 ∧ w=9 ∧ h=1 ∧ b=1 ∧ n=1 := by
  unfold ZeroTenFourFollowingRows at hRows
  rcases hRows with h | h | h | h | h | h | h | h | h | h
  all_goals omega

private theorem four_rows (x y z w h b n : Nat)
    (hCases : x=4 ∨ x=7 ∨ x=8 ∨ x=9)
    (hh : h≤1) (hb : b≤1) (hn : n≤1) (hz : 9≤z)
    (hUBack : (x+h)/10=0) (hRBack : (z+n)/10=1)
    (hDU : y=2*x+h) (hTR : z+10*(y/10+1)=2*y+b)
    (hRQ : w+10*(z/10+1)=2*z+n)
    (hNot3 : w≠3) (hNot8 : w≠8) (hNot12 : w≠12) :
    ZeroTenFourFollowingRows x y z w h b n := by
  unfold ZeroTenFourFollowingRows
  rcases hCases with hx | hx | hx | hx
  · have hr := four_case_four y z w h b n hh hb hn hz hRBack
      (by simpa only [hx] using hDU) hTR hRQ
    exact Or.inl ⟨hx,hr⟩
  · rcases four_case_seven y z w h b n hh hb hn hz hRBack
      (by simpa only [hx] using hDU) hTR hRQ hNot3 with hr | hr | hr
    · exact Or.inr (Or.inl ⟨hx,hr⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hx,hr⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hr⟩)))
  · rcases four_case_eight y z w h b n hh hb hn
      (by simpa only [hx] using hDU) hTR hRQ hNot8 with hr | hr | hr | hr
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hr⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hr⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hr⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hr⟩)))))))
  · rcases four_case_nine y z w h b n hb hn
      (by simpa only [hx] using hUBack)
      (by simpa only [hx] using hDU) hTR hRQ hNot12 with hr | hr
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hr⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hx,hr⟩)))))))))

theorem global_not_nine_three_nongrowing_zero_ten_four_following_profile
    (t ell W : Nat) (d e g : Nat → Nat)
    (hCommon : CommonFrame t ell d)
    (hK3 : K3NotNine t ell W d e g) :
    (
    (
    (
    ((((ExistingHeadRefinement t ell W d e g ∧
      ∃ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2≠9 ∧
        (columnSum p L 2=10 ∨ columnSum p L 2=11)) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      (columnSum p L 2=10 → columnSum g W 2=4 ∨ columnSum g W 2=5 ∨
        columnSum g W 2=6 ∨ columnSum g W 2=7 ∨ columnSum g W 2=10) ∧
      (columnSum p L 2=11 → columnSum g W 2=11 ∨ columnSum g W 2=13 ∨
        columnSum g W 2=14 ∨ columnSum g W 2=15 ∨ columnSum g W 2=16) ∧
      (columnSum e ell 2=1 ∨ columnSum e ell 2=2 ∨
        columnSum e ell 2=4 ∨ columnSum e ell 2=5 ∨
        columnSum e ell 2=6 ∨ columnSum e ell 2=7)) ∧
    ∀ (p : Nat → Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      columnSum p L 2=10 ∧
      T (columnSum p L) L 2=1 ∧ R (columnSum p L) L 2=4 ∧
      columnSum g W 2=10 ∧
      carry (columnSum p L) (L-3)=1 ∧
      carry (T (columnSum p L) L) (L-3)=1 ∧
      carry (R (columnSum p L) L) (L-3)=1 ∧
      carry (columnSum p L) 3=1 ∧
      carry (T (columnSum p L) L) 3=0 ∧
      carry (R (columnSum p L) L) 3=0 ∧
      columnSum p L 3=14 ∧
      T (columnSum p L) L 3=9 ∧ R (columnSum p L) L 3=9 ∧
      columnSum g W 3=9 ∧
      carry (columnSum p L) (L-4)=0 ∧
      carry (T (columnSum p L) L) (L-4)=1 ∧
      carry (R (columnSum p L) L) (L-4)=1 ∧
      carry (columnSum p L) 4=1 ∧
      carry (T (columnSum p L) L) 4=0 ∧
      carry (R (columnSum p L) L) 4=0) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18
    ) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18 ∧
        2*j+3≤L
    ) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18 ∧
        2*j+3≤L ∧
        j+1<N ∧ j≤L-3-j ∧
        columnSum a N (j+1)=columnSum a N (L-3-j) ∧
        backCarry (columnSum a N) N (j+1)=carry (columnSum a N) (L-2-j) ∧
        carry (columnSum a N) (j+2)=(columnSum a N (j+1)+1)/10 ∧
        backCarry (columnSum a N) N (j+1)=
          (columnSum a N (j+1)+backCarry (columnSum a N) N (j+2))/10 ∧
        columnSum p L (j+1)=columnSum p L j+
          output (columnSum a N) (j+1)+backCarry (columnSum a N) N (j+1) ∧
        columnSum p L j≤columnSum p L (j+1) ∧
        columnSum p L (j+1)≤columnSum p L j+10 ∧
        columnSum p L j≠6 ∧
        (columnSum p L j=4 ∨ columnSum p L j=7 ∨ columnSum p L j=8)
    ) ∧
    ∀ (p : Nat→Nat) (L : Nat), EarlierHistory t W g p L →
      columnSum g W 0=11 →
      carry (columnSum p L) L=0 →
      carry (T (columnSum p L) L) L=0 →
      carry (R (columnSum p L) L) L=0 →
      columnSum g W 1=0 →
      columnSum g W 2=10 →
      ∃ (a : Nat→Nat) (N : Nat),
        Canonical (orbit 196 (t-7)) a N ∧ N+1=L ∧
        carry (columnSum a N) N=1 ∧
        (∀ k, k<L → nextColumns (columnSum a N) N k=columnSum p L k) ∧
        columnSum a N 2=4 ∧ columnSum a N 3=9 ∧
        carry (columnSum a N) 3=0 ∧ carry (columnSum a N) 4=0 ∧
        backCarry (columnSum a N) N 2=0 ∧
        backCarry (columnSum a N) N 3=1 ∧
        backCarry (columnSum a N) N 4=1 ∧
        ∃ j, 4≤j ∧ j≤L-2 ∧ columnSum p L j≠9 ∧
        (∀ k, 4≤k → k<j →
          columnSum p L k=9 ∧ T (columnSum p L) L k=9 ∧
          R (columnSum p L) L k=9 ∧ columnSum g W k=9 ∧ columnSum a N k=9) ∧
        columnSum a N (j-1)=9 ∧ carry (columnSum a N) j=0 ∧
        backCarry (columnSum a N) N (j-1)=1 ∧
        backCarry (columnSum a N) N j=1 ∧
        columnSum a N j=columnSum p L j+10 ∧ carry (columnSum a N) (j+1)=1 ∧
        carry (columnSum p L) j=1 ∧ backCarry (columnSum p L) L j=0 ∧
        carry (T (columnSum p L) L) j=0 ∧
        backCarry (T (columnSum p L) L) L j=1 ∧
        carry (R (columnSum p L) L) j=0 ∧
        backCarry (R (columnSum p L) L) L j=1 ∧
        columnSum g W (j-1)=9 ∧ carry (columnSum g W) j=1 ∧
        carry (columnSum e ell) j=0 ∧
        (columnSum p L j=4 ∨ columnSum p L j=6 ∨
          columnSum p L j=7 ∨ columnSum p L j=8) ∧
        ZeroTenDepartureRows
          (columnSum p L j) (T (columnSum p L) L j)
          (R (columnSum p L) L j) (columnSum g W j)
          (backCarry (columnSum p L) L (j+1))
          (backCarry (T (columnSum p L) L) L (j+1))
          (backCarry (R (columnSum p L) L) L (j+1)) ∧
        backCarry (R (columnSum p L) L) L (j+1)≤1 ∧
        carry (columnSum p L) (j+1)=0 ∧
        carry (T (columnSum p L) L) (j+1)=T (columnSum p L) L j/10 ∧
        carry (R (columnSum p L) L) (j+1)=R (columnSum p L) L j/10 ∧
        ZeroTenGrowingExit (columnSum g W j) (columnSum e ell j)
          (carry (columnSum g W) (j+1)) (backCarry (columnSum g W) W j) ∧
        columnSum g W j≠3 ∧ columnSum g W j≠8 ∧ columnSum g W j≠12 ∧
        DoubleLowGuard (columnSum e ell j)
          (backCarry (columnSum e ell) ell (j+1))
          (carry (nextColumns (columnSum e ell) ell) j+
            backCarry (nextColumns (columnSum e ell) ell) ell (j+1)) ∧
        columnSum e ell j≠3 ∧ columnSum e ell j≠8 ∧
        columnSum e ell j≠13 ∧ columnSum e ell j≠18 ∧
        2*j+3≤L ∧
        j+1<N ∧ j≤L-3-j ∧
        columnSum a N (j+1)=columnSum a N (L-3-j) ∧
        backCarry (columnSum a N) N (j+1)=carry (columnSum a N) (L-2-j) ∧
        carry (columnSum a N) (j+2)=(columnSum a N (j+1)+1)/10 ∧
        backCarry (columnSum a N) N (j+1)=
          (columnSum a N (j+1)+backCarry (columnSum a N) N (j+2))/10 ∧
        columnSum p L (j+1)=columnSum p L j+
          output (columnSum a N) (j+1)+backCarry (columnSum a N) N (j+1) ∧
        columnSum p L j≤columnSum p L (j+1) ∧
        columnSum p L (j+1)≤columnSum p L j+10 ∧
        columnSum p L j≠6 ∧
        (columnSum p L j=4 ∨ columnSum p L j=7 ∨ columnSum p L j=8) ∧
        (columnSum p L j=4 →
          2*j+4≤L ∧
          (columnSum p L (j+1)=4 ∨ columnSum p L (j+1)=7 ∨
            columnSum p L (j+1)=8 ∨ columnSum p L (j+1)=9) ∧
          ZeroTenFourFollowingRows
            (columnSum p L (j+1)) (T (columnSum p L) L (j+1))
            (R (columnSum p L) L (j+1)) (columnSum g W (j+1))
            (backCarry (columnSum p L) L (j+2))
            (backCarry (T (columnSum p L) L) L (j+2))
            (backCarry (R (columnSum p L) L) L (j+2)) ∧
          backCarry (columnSum p L) L (j+2)≤1 ∧
          backCarry (T (columnSum p L) L) L (j+2)≤1 ∧
          backCarry (R (columnSum p L) L) L (j+2)≤1 ∧
          carry (columnSum p L) (j+1)=0 ∧
          carry (T (columnSum p L) L) (j+1)=0 ∧
          carry (R (columnSum p L) L) (j+1)=0 ∧
          backCarry (columnSum p L) L (j+1)=0 ∧
          backCarry (T (columnSum p L) L) L (j+1)=1 ∧
          backCarry (R (columnSum p L) L) L (j+1)=1 ∧
          carry (columnSum p L) (j+2)=0 ∧
          carry (T (columnSum p L) L) (j+2)=T (columnSum p L) L (j+1)/10 ∧
          carry (R (columnSum p L) L) (j+2)=R (columnSum p L) L (j+1)/10 ∧
          carry (columnSum g W) (j+1)=1 ∧
          backCarry (columnSum g W) W j=backCarry (columnSum g W) W (j+1) ∧
          (columnSum e ell j=0 ∨ columnSum e ell j=9) ∧
          carry (columnSum e ell) (j+1)=0 ∧
          ZeroTenGrowingExit (columnSum g W (j+1)) (columnSum e ell (j+1))
            (carry (columnSum g W) (j+2)) (backCarry (columnSum g W) W (j+1)) ∧
          columnSum g W (j+1)≠3 ∧ columnSum g W (j+1)≠8 ∧
          columnSum g W (j+1)≠12 ∧
          DoubleLowGuard (columnSum e ell (j+1))
            (backCarry (columnSum e ell) ell (j+2))
            (carry (nextColumns (columnSum e ell) ell) (j+1)+
              backCarry (nextColumns (columnSum e ell) ell) ell (j+2)) ∧
          columnSum e ell (j+1)≠3 ∧ columnSum e ell (j+1)≠8 ∧
          columnSum e ell (j+1)≠13 ∧ columnSum e ell (j+1)≠18 ∧
          (columnSum p L (j+1)=4 →
            columnSum a N (j+1)=9 ∧ output (columnSum a N) (j+1)=0 ∧
            carry (columnSum a N) (j+2)=1 ∧
            backCarry (columnSum a N) N (j+1)=0 ∧
            backCarry (columnSum a N) N (j+2)=0 ∧
            T (columnSum p L) L (j+1)=9 ∧ R (columnSum p L) L (j+1)=9 ∧
            columnSum g W (j+1)=9 ∧
            carry (T (columnSum p L) L) (j+2)=0 ∧
            carry (R (columnSum p L) L) (j+2)=0 ∧
            backCarry (columnSum p L) L (j+2)=1 ∧
            backCarry (T (columnSum p L) L) L (j+2)=1 ∧
            backCarry (R (columnSum p L) L) L (j+2)=1 ∧
            columnSum e ell (j+1)=columnSum e ell j) ∧
          (columnSum p L (j+1)=7 →
            columnSum a N (j+1)=2+9*backCarry (columnSum a N) N (j+1) ∧
            carry (columnSum a N) (j+2)=backCarry (columnSum a N) N (j+1)) ∧
          (columnSum p L (j+1)=8 →
            columnSum a N (j+1)=3+9*backCarry (columnSum a N) N (j+1) ∧
            carry (columnSum a N) (j+2)=backCarry (columnSum a N) N (j+1)) ∧
          (columnSum p L (j+1)=9 →
            columnSum a N (j+1)=4+9*backCarry (columnSum a N) N (j+1) ∧
            carry (columnSum a N) (j+2)=backCarry (columnSum a N) N (j+1))) := by
  have hParent := global_not_nine_three_nongrowing_zero_ten_postdeparture_incoming_profile
    t ell W d e g hCommon hK3
  refine ⟨hParent,?_⟩
  intro p L hHistory hEleven hcU hcT hcR hZero hGTen
  obtain ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,
    hALowThree,hALowFour,hABTwo,hABThree,hABFour,
    j,hj4,hjL,hNot,hPrefix,hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,
    hUL,hUB,hTL,hTB,hRL,hRB,hGPrev,hGL,hEL,hUSet,hRows,hRBit,
    hUNextLow,hTLowFormula,hRLowFormula,hGE,
    hGNot3,hGNot8,hGNot12,hGuard,hENot3,hENot8,hENot13,hENot18,hHalf,
    hNextRoom,hMirrorOrder,hAMirror,hABIndex,hALowNext,hABNext,
    hIncoming,hNextLower,hNextUpper,hNoSix,hRemaining⟩ :=
    hParent.2 p L hHistory hEleven hcU hcT hcR hZero hGTen
  let u := columnSum p L
  let A := columnSum a N
  have hHistoryCopy := hHistory
  rcases hHistoryCopy with ⟨hp,_hL,hWidth,hMap,_hFive,_hFour,_hOuter,_hFuture⟩
  have hu : Admissible L u :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-6)) p L hp
  have hT : Admissible L (T u L) := by
    simpa only [T,nextWidth,hcU,if_true] using
      NormalizationBridge.admissible_next u L hu
  have hR : Admissible L (R u L) := by
    simpa only [R,nextWidth,hcT,if_true] using
      NormalizationBridge.admissible_next (T u L) L hT
  have hA : Admissible N A :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-7)) a N ha
  have hCT : carry (nextColumns u L) L=0 := hcT
  have hCR : carry (nextColumns (nextColumns u L) L) L=0 := hcR
  have hWidthZero : (iterPairs u L 3).1=L := by
    simp only [iterPairs,nextWidth,hcU,hCT,hCR,if_true]
  have hWL : W=L := hWidth.symm.trans hWidthZero
  have hQMap : ∀ k, k<L → Q u L k=columnSum g W k := by
    intro k hk
    have hm := hMap k (by simpa only [hWL] using hk)
    simpa only [iterPairs,nextWidth,hcU,hCT,hCR,if_true,Q,R,T] using hm
  subst W
  rcases hK3 with ⟨_hFinal,_hLow,hg,hgrow,_hLater,hfull,_hNotNine⟩
  let G := columnSum g L
  let E := columnSum e ell
  have hG : Admissible L G :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-3)) g L hg
  have hProfile := hfull.previous.original.entry.full.profiled
  have hEll : L+1=ell := hfull.previous.original.entry.incoming_width
  have hMapE : ∀ k, k<ell → nextColumns G L k=E k :=
    hfull.previous.original.entry.incoming_columns
  have hRoom := four_rooms N L ell j hWidthA hEll hNextRoom
  have hFollowing :
        (u j=4 →
          2*j+4≤L ∧
          (u (j+1)=4 ∨ u (j+1)=7 ∨
            u (j+1)=8 ∨ u (j+1)=9) ∧
          ZeroTenFourFollowingRows
            (u (j+1)) (T (u) L (j+1))
            (R (u) L (j+1)) (G (j+1))
            (backCarry (u) L (j+2))
            (backCarry (T (u) L) L (j+2))
            (backCarry (R (u) L) L (j+2)) ∧
          backCarry (u) L (j+2)≤1 ∧
          backCarry (T (u) L) L (j+2)≤1 ∧
          backCarry (R (u) L) L (j+2)≤1 ∧
          carry (u) (j+1)=0 ∧
          carry (T (u) L) (j+1)=0 ∧
          carry (R (u) L) (j+1)=0 ∧
          backCarry (u) L (j+1)=0 ∧
          backCarry (T (u) L) L (j+1)=1 ∧
          backCarry (R (u) L) L (j+1)=1 ∧
          carry (u) (j+2)=0 ∧
          carry (T (u) L) (j+2)=T (u) L (j+1)/10 ∧
          carry (R (u) L) (j+2)=R (u) L (j+1)/10 ∧
          carry (G) (j+1)=1 ∧
          backCarry (G) L j=backCarry (G) L (j+1) ∧
          (E j=0 ∨ E j=9) ∧
          carry (E) (j+1)=0 ∧
          ZeroTenGrowingExit (G (j+1)) (E (j+1))
            (carry (G) (j+2)) (backCarry (G) L (j+1)) ∧
          G (j+1)≠3 ∧ G (j+1)≠8 ∧
          G (j+1)≠12 ∧
          DoubleLowGuard (E (j+1))
            (backCarry (E) ell (j+2))
            (carry (nextColumns (E) ell) (j+1)+
              backCarry (nextColumns (E) ell) ell (j+2)) ∧
          E (j+1)≠3 ∧ E (j+1)≠8 ∧
          E (j+1)≠13 ∧ E (j+1)≠18 ∧
          (u (j+1)=4 →
            A (j+1)=9 ∧ output (A) (j+1)=0 ∧
            carry (A) (j+2)=1 ∧
            backCarry (A) N (j+1)=0 ∧
            backCarry (A) N (j+2)=0 ∧
            T (u) L (j+1)=9 ∧ R (u) L (j+1)=9 ∧
            G (j+1)=9 ∧
            carry (T (u) L) (j+2)=0 ∧
            carry (R (u) L) (j+2)=0 ∧
            backCarry (u) L (j+2)=1 ∧
            backCarry (T (u) L) L (j+2)=1 ∧
            backCarry (R (u) L) L (j+2)=1 ∧
            E (j+1)=E j) ∧
          (u (j+1)=7 →
            A (j+1)=2+9*backCarry (A) N (j+1) ∧
            carry (A) (j+2)=backCarry (A) N (j+1)) ∧
          (u (j+1)=8 →
            A (j+1)=3+9*backCarry (A) N (j+1) ∧
            carry (A) (j+2)=backCarry (A) N (j+1)) ∧
          (u (j+1)=9 →
            A (j+1)=4+9*backCarry (A) N (j+1) ∧
            carry (A) (j+2)=backCarry (A) N (j+1))) := by
    intro hUFour
    have hFourOld := hRows
    change ZeroTenDepartureRows (u j) (T u L j) (R u L j) (G j)
      (backCarry u L (j+1)) (backCarry (T u L) L (j+1))
      (backCarry (R u L) L (j+1)) at hFourOld
    rw [hUFour] at hFourOld
    obtain ⟨hTj,hRj,hGj,hBU,hBT,hBR⟩ := four_departure_ports
      (T u L j) (R u L j) (G j) (backCarry u L (j+1))
      (backCarry (T u L) L (j+1)) (backCarry (R u L) L (j+1)) hFourOld
    have hTLNext : carry (T u L) (j+1)=0 := by
      simpa only [hTj] using hTLowFormula
    have hRLNext : carry (R u L) (j+1)=0 := by
      simpa only [hRj] using hRLowFormula
    have hUBit := backCarry_bounded u L (j+2) hu.2.2.1
    have hTBit := backCarry_bounded (T u L) L (j+2) hT.2.2.1
    have hRNextBit := backCarry_bounded (R u L) L (j+2) hR.2.2.1
    have hUBack : 0=(u (j+1)+backCarry u L (j+2))/10 := by
      have he : backCarry u L (j+1)=
          (u (j+1)+backCarry u L (j+2))/10 := by
        simpa only [backCarry,exit_back_index L (j+1)] using
          (folded_carry_transition u L (j+1) hRoom.2.1 hu.2.2.2.1).2
      simpa only [hBU] using he
    have hUUpper := four_reflected_zero_upper
      (u (j+1)) (backCarry u L (j+2)) hUBack
    have hAFour : A j=14 := by
      simpa only [hUFour] using hAValue
    have hHalfFour : 2*j+4≤L := by
      apply four_strict_half L j hHalf
      intro hBoundary
      have hIndices := four_boundary_indices L j hBoundary
      have hANext14 : A (j+1)=14 := by
        have hm := hAMirror
        change A (j+1)=A (L-3-j) at hm
        rw [hIndices.1] at hm
        exact hm.trans hAFour
      have hBackAOne : backCarry A N (j+1)=1 := by
        rw [hABIndex,hIndices.2]
        exact hANextLow
      have hLowAOut : carry A (j+2)=1 := by
        simpa only [hANext14] using hALowNext
      have hLowEquation := column_equation A (j+1)
      change output A (j+1)+10*carry A (j+2)=
        A (j+1)+carry A (j+1) at hLowEquation
      rw [hANext14,hLowAOut,hANextLow] at hLowEquation
      have hBoundaryIncoming := hIncoming
      change u (j+1)=u j+output A (j+1)+backCarry A N (j+1) at hBoundaryIncoming
      rw [hUFour,hBackAOne] at hBoundaryIncoming
      exact four_boundary_contradiction (u (j+1)) (output A (j+1))
        hUUpper hLowEquation hBoundaryIncoming
    have hULower : 4≤u (j+1) := by
      simpa only [hUFour] using hNextLower
    have hUOut : carry u (j+2)=0 := by
      change (u (j+1)+carry u (j+1))/10=0
      rw [hUNextLow,Nat.add_zero]
      exact four_low_zero (u (j+1)) hUUpper
    have hTOut : carry (T u L) (j+2)=T u L (j+1)/10 := by
      change (T u L (j+1)+carry (T u L) (j+1))/10=T u L (j+1)/10
      rw [hTLNext,Nat.add_zero]
    have hROut : carry (R u L) (j+2)=R u L (j+1)/10 := by
      change (R u L (j+1)+carry (R u L) (j+1))/10=R u L (j+1)/10
      rw [hRLNext,Nat.add_zero]
    have hUT := post_nongrowing_balance u L (j+1) hu hRoom.2.1 hcU
    change T u L (j+1)+10*(carry u (j+2)+backCarry u L (j+1)) =
      2*u (j+1)+carry u (j+1)+backCarry u L (j+2) at hUT
    rw [hUOut,hBU,hUNextLow] at hUT
    simp only [Nat.zero_add,Nat.add_zero,Nat.mul_zero] at hUT
    have hTR := post_nongrowing_balance (T u L) L (j+1) hT hRoom.2.1 hcT
    change R u L (j+1)+10*(carry (T u L) (j+2)+backCarry (T u L) L (j+1)) =
      2*T u L (j+1)+carry (T u L) (j+1)+backCarry (T u L) L (j+2) at hTR
    rw [hTOut,hBT,hTLNext,Nat.add_zero] at hTR
    have hRQ := post_nongrowing_balance (R u L) L (j+1) hR hRoom.2.1 hcR
    change Q u L (j+1)+10*(carry (R u L) (j+2)+backCarry (R u L) L (j+1)) =
      2*R u L (j+1)+carry (R u L) (j+1)+backCarry (R u L) L (j+2) at hRQ
    rw [hQMap (j+1) hRoom.2.1,hROut,hBR,hRLNext,Nat.add_zero] at hRQ
    have hRBack : 1=(R u L (j+1)+backCarry (R u L) L (j+2))/10 := by
      have he : backCarry (R u L) L (j+1)=
          (R u L (j+1)+backCarry (R u L) L (j+2))/10 := by
        simpa only [backCarry,exit_back_index L (j+1)] using
          (folded_carry_transition (R u L) L (j+1) hRoom.2.1 hR.2.2.2.1).2
      simpa only [hBR] using he
    have hRLower := post_reflected_lower
      (R u L (j+1)) (backCarry (R u L) L (j+2)) hRNextBit hRBack
    have hGap := four_middle_gap (T u L (j+1)) (R u L (j+1))
      (backCarry (T u L) L (j+2)) hTBit hRLower hTR
    have hNextCases := four_next_set (u (j+1)) (T u L (j+1))
      (backCarry u L (j+2)) hULower hUUpper hUBit hUT hGap
    have hGENine := hGE
    change ZeroTenGrowingExit (G j) (E j) (carry G (j+1))
      (backCarry G L j) at hGENine
    rw [hGj] at hGENine
    have hNine := four_growing_nine (E j) (carry G (j+1))
      (backCarry G L j) hGENine
    have hELNext : carry E (j+1)=0 := by
      change (E j+carry E j)/10=0
      rw [hEL,Nat.add_zero]
      exact four_zero_nine_low (E j) hNine.2.1
    have hGBackAtJ : backCarry G L j=
        (9+backCarry G L (j+1))/10 := by
      have he : backCarry G L j=(G j+backCarry G L (j+1))/10 := by
        simpa only [backCarry,exit_back_index L j] using
          (folded_carry_transition G L j hRoom.1 hG.2.2.2.1).2
      simpa only [hGj] using he
    have hBackGEqual := four_nine_back_equal (backCarry G L j)
      (backCarry G L (j+1)) (backCarry_bounded G L (j+1) hG.2.2.1) hGBackAtJ
    have hGOut : carry G (j+2)=(G (j+1)+1)/10 := by
      change (G (j+1)+carry G (j+1))/10=(G (j+1)+1)/10
      rw [hNine.1]
    have hGBackAtNext : backCarry G L (j+1)=
        (G (j+1)+backCarry G L (j+2))/10 := by
      simpa only [backCarry,exit_back_index L (j+1)] using
        (folded_carry_transition G L (j+1) hRoom.2.1 hG.2.2.2.1).2
    have hGrowing := exit_growing_balance G L (j+1) hG
      (Nat.succ_pos j) hRoom.2.1 hgrow
    rw [hMapE (j+1) hRoom.2.2] at hGrowing
    change E (j+1)+10*(carry G (j+2)+backCarry G L j) =
      G (j+1)+G j+carry G (j+1)+backCarry G L (j+1) at hGrowing
    rw [hGj,hNine.1,hBackGEqual] at hGrowing
    have hGENext : ZeroTenGrowingExit (G (j+1)) (E (j+1))
        (carry G (j+2)) (backCarry G L (j+1)) :=
      exit_growing_departure (G (j+1)) (E (j+1)) (carry G (j+2))
        (backCarry G L (j+1)) (backCarry G L (j+2))
        (hG.2.2.1 (j+1) hRoom.2.1)
        (backCarry_bounded G L (j+2) hG.2.2.1) hGOut hGBackAtNext hGrowing
    have hProfileNext := hProfile.three (by rfl) (j+1) hRoom.2.2
    have hENextNot3 : E (j+1)≠3 := hProfileNext.2.2.1
    have hENextNot8 : E (j+1)≠8 := hProfileNext.2.2.2.1
    have hENextNot13 : E (j+1)≠13 := hProfileNext.2.2.2.2.1
    have hENextNot18 : E (j+1)≠18 := hProfileNext.2.2.2.2.2
    have hGuardNext := hProfileNext.1
    rw [exit_back_index ell (j+1)] at hGuardNext
    change DoubleLowGuard (E (j+1))
      (carry E (j+1)+backCarry E ell (j+2))
      (carry (nextColumns E ell) (j+1)+
        backCarry (nextColumns E ell) ell (j+2)) at hGuardNext
    rw [hELNext,Nat.zero_add] at hGuardNext
    have hCoarse : (G (j+1)≤8 ∧ E (j+1)=G (j+1)+10) ∨
        G (j+1)=9 ∨ (10≤G (j+1) ∧ E (j+1)+9=G (j+1)) := by
      rcases hGENext with hSmall | hNineNext | hLarge
      · exact Or.inl ⟨hSmall.1,hSmall.2.1⟩
      · exact Or.inr (Or.inl hNineNext.1)
      · exact Or.inr (Or.inr ⟨hLarge.1,hLarge.2.1⟩)
    have hExclude := exit_guarded_g_exclusions (G (j+1)) (E (j+1))
      hCoarse hENextNot3 hENextNot13 hENextNot18
    have hRowsNext := four_rows (u (j+1)) (T u L (j+1)) (R u L (j+1))
      (G (j+1)) (backCarry u L (j+2)) (backCarry (T u L) L (j+2))
      (backCarry (R u L) L (j+2)) hNextCases hUBit hTBit hRNextBit hRLower
      hUBack.symm hRBack.symm hUT hTR hRQ hExclude.1 hExclude.2.1 hExclude.2.2
    have hFourPhase : u (j+1)=4 →
        A (j+1)=9 ∧ output A (j+1)=0 ∧ carry A (j+2)=1 ∧
        backCarry A N (j+1)=0 ∧ backCarry A N (j+2)=0 ∧
        T u L (j+1)=9 ∧ R u L (j+1)=9 ∧ G (j+1)=9 ∧
        carry (T u L) (j+2)=0 ∧ carry (R u L) (j+2)=0 ∧
        backCarry u L (j+2)=1 ∧ backCarry (T u L) L (j+2)=1 ∧
        backCarry (R u L) L (j+2)=1 ∧ E (j+1)=E j := by
      intro hNextFour
      have hInc := hIncoming
      change u (j+1)=u j+output A (j+1)+backCarry A N (j+1) at hInc
      rw [hUFour,hNextFour] at hInc
      have hAColumn := column_equation A (j+1)
      change output A (j+1)+10*carry A (j+2)=A (j+1)+carry A (j+1) at hAColumn
      rw [hANextLow] at hAColumn
      have hAPhase := four_incoming_zero (A (j+1)) (carry A (j+2))
        (backCarry A N (j+1)) (backCarry A N (j+2)) (output A (j+1))
        (hA.2.2.1 (j+1) hNextRoom) hInc hAColumn hABNext
      have hRowFour := hRowsNext
      rw [hNextFour] at hRowFour
      obtain ⟨hTNext,hRNext,hGNext,hBUNext,hBTNext,hBRNext⟩ :=
        four_row_four_ports (T u L (j+1)) (R u L (j+1)) (G (j+1))
          (backCarry u L (j+2)) (backCarry (T u L) L (j+2))
          (backCarry (R u L) L (j+2)) hRowFour
      have hGENextNine := hGENext
      rw [hGNext] at hGENextNine
      have hNineNext := four_growing_nine (E (j+1)) (carry G (j+2))
        (backCarry G L (j+1)) hGENextNine
      have hOldEquality : E j+9*backCarry G L (j+1)=9 := by
        simpa only [hBackGEqual] using hNine.2.2
      have hESame : E (j+1)=E j :=
        Nat.add_right_cancel (hNineNext.2.2.trans hOldEquality.symm)
      exact ⟨hAPhase.1,hAPhase.2.1,hAPhase.2.2.1,hAPhase.2.2.2.1,
        hAPhase.2.2.2.2,hTNext,hRNext,hGNext,
        (by simpa only [hTNext] using hTOut),
        (by simpa only [hRNext] using hROut),hBUNext,hBTNext,hBRNext,hESame⟩
    have hASeven : u (j+1)=7 →
        A (j+1)=2+9*backCarry A N (j+1) ∧
        carry A (j+2)=backCarry A N (j+1) := by
      intro hSeven
      exact P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
        A N (j+1) 5 2 1 hA ⟨Nat.succ_pos j,hNextRoom⟩ hGrowA
        (by simpa only [Nat.add_sub_cancel] using hAFour) hANextLow
        (by simpa only [Nat.add_sub_cancel] using hAB)
        (by simpa only [hSeven] using hActualMap (j+1) hRoom.2.1)
        ⟨by decide,by decide⟩
    have hAEight : u (j+1)=8 →
        A (j+1)=3+9*backCarry A N (j+1) ∧
        carry A (j+2)=backCarry A N (j+1) := by
      intro hEight
      exact P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
        A N (j+1) 5 3 1 hA ⟨Nat.succ_pos j,hNextRoom⟩ hGrowA
        (by simpa only [Nat.add_sub_cancel] using hAFour) hANextLow
        (by simpa only [Nat.add_sub_cancel] using hAB)
        (by simpa only [hEight] using hActualMap (j+1) hRoom.2.1)
        ⟨by decide,by decide⟩
    have hANine : u (j+1)=9 →
        A (j+1)=4+9*backCarry A N (j+1) ∧
        carry A (j+2)=backCarry A N (j+1) := by
      intro hNextNine
      exact P196.Direct196Nongrowth.GrowingMatchedOffset.physical_matched_growing_offset
        A N (j+1) 5 4 1 hA ⟨Nat.succ_pos j,hNextRoom⟩ hGrowA
        (by simpa only [Nat.add_sub_cancel] using hAFour) hANextLow
        (by simpa only [Nat.add_sub_cancel] using hAB)
        (by simpa only [hNextNine] using hActualMap (j+1) hRoom.2.1)
        ⟨by decide,by decide⟩
    exact ⟨hHalfFour,hNextCases,hRowsNext,hUBit,hTBit,hRNextBit,hUNextLow,hTLNext,hRLNext,
      hBU,hBT,hBR,hUOut,hTOut,hROut,hNine.1,hBackGEqual,hNine.2.1,hELNext,
      hGENext,hExclude.1,hExclude.2.1,hExclude.2.2,hGuardNext,
      hENextNot3,hENextNot8,hENextNot13,hENextNot18,hFourPhase,hASeven,hAEight,hANine⟩
  exact ⟨a,N,ha,hWidthA,hGrowA,hActualMap,hATwo,hAThree,
    hALowThree,hALowFour,hABTwo,hABThree,hABFour,
    j,hj4,hjL,hNot,hPrefix,hAPrev,hALow,hABPrev,hAB,hAValue,hANextLow,
    hUL,hUB,hTL,hTB,hRL,hRB,hGPrev,hGL,hEL,hUSet,hRows,hRBit,
    hUNextLow,hTLowFormula,hRLowFormula,hGE,
    hGNot3,hGNot8,hGNot12,hGuard,hENot3,hENot8,hENot13,hENot18,hHalf,
    hNextRoom,hMirrorOrder,hAMirror,hABIndex,hALowNext,hABNext,
    hIncoming,hNextLower,hNextUpper,hNoSix,hRemaining,hFollowing⟩

#print axioms global_not_nine_three_nongrowing_zero_ten_four_following_profile
end Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenFourFollowingProfile
