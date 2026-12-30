import P196.Direct196Nongrowth.GrowingOneFreeFutureBacks
import P196.Direct196Nongrowth.NongrowingOneOneFutureRange

/-! SOURCE_ONLY_UNCOMPILED. SAME current R-to-Q join of the complete free A profiles and D/U/R range. All earlier results and free following ports are retained; no actual196 occurrence is claimed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingOneFreeFutureJoinedRange

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he

theorem growing_one_free_future_joined_range
    (d u r q s v w : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hv : Admissible (N+1) v) (hw : Admissible (N+1) w)
    (hRoom : 0<i ∧ i<N)
    (hDNG : carry d N=0) (hUNG : carry u N=0) (hRNG : carry r N=0)
    (hQGrow : carry q N=1)
    (hSNG : carry s (N+1)=0) (hVNG : carry v (N+1)=0)
    (hDU : nextColumns d N i=u i) (hUR : nextColumns u N i=r i)
    (hRQ : nextColumns r N i=q i) (hQS : nextColumns q N i=s i)
    (hSV : nextColumns s (N+1) i=v i) (hVW : nextColumns v (N+1) i=w i)
    (hQPrevious : q (i-1)=1)
    (hDURLow : carry d i=1 ∧ carry u i=1 ∧ carry r i=0)
    (hQSVLow : carry q i=0 ∧ carry s i=1 ∧ carry v i=0)
    (hDURBack : backCarry d N i=0 ∧ backCarry u N i=1 ∧ backCarry r N i=0)
    (hQWBack : backCarry q N (i-1)=0 ∧ backCarry w (N+1) i=0)
    (hGuard : (s i%5=0 ∨
      (s i%5=1 ∧ 2*(carry s i+backCarry s (N+1) (i+1))+
        (carry v i+backCarry v (N+1) (i+1))≤5) ∨
      (s i%5=2 ∧ carry s i+backCarry s (N+1) (i+1)=0 ∧
        carry v i+backCarry v (N+1) (i+1)≤1) ∨
      (s i%5=4 ∧
        (carry s i+backCarry s (N+1) (i+1)=2 ∨
          (carry s i+backCarry s (N+1) (i+1)=1 ∧
            1≤carry v i+backCarry v (N+1) (i+1)))))) :
    (9≤u i ∧ u i≤14 ∧ r i≤9 ∧
    carry u (i+1)=1 ∧ carry r (i+1)=0 ∧
    r i+20=2*u i+1+backCarry u N (i+1) ∧
    ((d i=4 ∧ carry d (i+1)=0 ∧ u i=9+backCarry d N (i+1) ∧
        r i+1=2*backCarry d N (i+1)+backCarry u N (i+1)) ∨
     (d i=5 ∧ carry d (i+1)=0 ∧ u i=11+backCarry d N (i+1) ∧
        r i=3+2*backCarry d N (i+1)+backCarry u N (i+1)) ∨
     (d i=6 ∧ carry d (i+1)=0 ∧ u i=13+backCarry d N (i+1) ∧
        r i=7+2*backCarry d N (i+1)+backCarry u N (i+1)) ∨
     (d i=9 ∧ carry d (i+1)=1 ∧ backCarry d N (i+1)=0 ∧
        u i=9 ∧ r i=0 ∧ backCarry u N (i+1)=1))) ∧
    (1≤s i ∧ s i≤11 ∧ w i≤9 ∧
    (q i=0 ∨ q i=3 ∨ q i=4 ∨ q i=5 ∨ q i=8 ∨ q i=9 ∨
      q i=12 ∨ q i=13 ∨ q i=14 ∨ q i=17 ∨ q i=18) ∧
    (carry q (i+1)=0 → i+1<N) ∧
    ((s i≤10 ∧ carry q (i+1)=backCarry q N i ∧
        q i+1=s i+9*backCarry q N i ∧
        (s i=1 → q i=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0) ∧
        (s i=10 → backCarry q N i=0 → backCarry q N (i+1)=0)) ∨
      (s i=11 ∧ q i=9 ∧ carry q (i+1)=0 ∧
        backCarry q N i=1 ∧ backCarry q N (i+1)=1)) ∧
    ((backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0 ∧
        s i=1 ∧ carry s (i+1)=0 ∧ carry v (i+1)=0 ∧
        v i=3+backCarry s (N+1) (i+1) ∧
        w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)) ∨
      (backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=1 ∧
        ((s i=4 ∧ carry s (i+1)=0 ∧
          ((backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=1 ∧
              v i=9 ∧ carry v (i+1)=0 ∧ w i=9) ∨
           (backCarry s (N+1) (i+1)=1 ∧ v i=10 ∧
              carry v (i+1)=1 ∧ w i=backCarry v (N+1) (i+1)))) ∨
         (s i=5 ∧ carry s (i+1)=0 ∧ carry v (i+1)=1 ∧
            v i=11+backCarry s (N+1) (i+1) ∧
            w i=2+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)) ∨
         (s i=6 ∧ carry s (i+1)=0 ∧ carry v (i+1)=1 ∧
            v i=13+backCarry s (N+1) (i+1) ∧
            w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)) ∨
         (s i=9 ∧ carry s (i+1)=1 ∧ carry v (i+1)=0 ∧
            backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=1 ∧
            v i=9 ∧ w i=9))) ∨
      (backCarry s (N+1) i=1 ∧ backCarry v (N+1) i=0 ∧
        ((s i=9 ∧ carry s (i+1)=1 ∧ carry v (i+1)=0 ∧
            backCarry s (N+1) (i+1)=1 ∧ v i=0 ∧
            w i=backCarry v (N+1) (i+1)) ∨
         (s i=10 ∧ carry s (i+1)=1 ∧ carry v (i+1)=0 ∧
            v i=1+backCarry s (N+1) (i+1) ∧
            w i=2+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)) ∨
         (s i=11 ∧ carry s (i+1)=1 ∧ carry v (i+1)=0 ∧
            v i=3+backCarry s (N+1) (i+1) ∧
            w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1)))))) ∧
    q i=2*r i+backCarry r N (i+1) ∧
    (d i=5 → backCarry u N (i+1)=1) ∧
    ((d i=4 ∧ u i=9 ∧ r i=0 ∧ q i=0 ∧ s i=1 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=4 ∧ u i=10 ∧ r i=1 ∧ q i=3 ∧ s i=4 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1) ∨
      (d i=4 ∧ u i=10 ∧ r i=2 ∧ q i=4 ∧ s i=5 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=4 ∧ u i=10 ∧ r i=2 ∧ q i=5 ∧ s i=6 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=5 ∧ u i=11 ∧ r i=4 ∧ q i=8 ∧ s i=9 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=5 ∧ u i=11 ∧ r i=4 ∧ q i=9 ∧ s i=10 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=5 ∧ u i=11 ∧ r i=4 ∧ q i=9 ∧ s i=11 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=5 ∧ u i=12 ∧ r i=6 ∧ q i=12 ∧ s i=4 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=5 ∧ u i=12 ∧ r i=6 ∧ q i=13 ∧ s i=5 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=6 ∧ u i=13 ∧ r i=7 ∧ q i=14 ∧ s i=6 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0) ∨
      (d i=6 ∧ u i=13 ∧ r i=8 ∧ q i=17 ∧ s i=9 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=6 ∧ u i=14 ∧ r i=9 ∧ q i=18 ∧ s i=10 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0) ∨
      (d i=9 ∧ u i=9 ∧ r i=0 ∧ q i=0 ∧ s i=1 ∧ carry d (i+1)=1 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0)) := by
  have hRange := NongrowingOneOneFutureRange.nongrowing_one_one_zero_reflected_range
    d u r N i hd hu hr hRoom.2 ⟨hDNG,hUNG⟩ ⟨hDU,hUR⟩ hDURLow hDURBack
  have hA := GrowingOneFreeFutureBacks.growing_one_free_future_ports
    q s v w N i hq hs hv hw hRoom hQGrow hSNG hVNG hQS hSV hVW
    hQPrevious hQSVLow hQWBack hGuard
  have hDB := back_bit d N (i+1) hd
  have hUB := back_bit u N (i+1) hu
  have hRB := back_bit r N (i+1) hr
  have hQB := back_bit q N i hq
  have hDOptions : backCarry d N (i+1)=0 ∨ backCarry d N (i+1)=1 := by omega
  have hUOptions : backCarry u N (i+1)=0 ∨ backCarry u N (i+1)=1 := by omega
  have hROptions : backCarry r N (i+1)=0 ∨ backCarry r N (i+1)=1 := by omega
  have hQOptions := hA.2.2.2.1
  have hQShape := hA.2.2.2.2.2.1
  have hQLower := column_equation q i
  rw [hQSVLow.1] at hQLower
  have hRQBalance := nongrowing_balance r N i hr hRoom.2 hRNG
  rw [hRQ,hDURLow.2.2,hDURBack.2.2,hRange.2.2.2.2.1] at hRQBalance
  have hRQExact : q i=2*r i+backCarry r N (i+1) := by omega
  have hDURQ : (d i=4 ∧ u i=9 ∧ r i=0 ∧ q i=0 ∧ carry d (i+1)=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=4 ∧ u i=10 ∧ r i=1 ∧ q i=3 ∧ carry d (i+1)=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1) ∨
      (d i=4 ∧ u i=10 ∧ r i=2 ∧ q i=4 ∧ carry d (i+1)=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=4 ∧ u i=10 ∧ r i=2 ∧ q i=5 ∧ carry d (i+1)=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=5 ∧ u i=11 ∧ r i=4 ∧ q i=8 ∧ carry d (i+1)=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=5 ∧ u i=11 ∧ r i=4 ∧ q i=9 ∧ carry d (i+1)=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=5 ∧ u i=12 ∧ r i=6 ∧ q i=12 ∧ carry d (i+1)=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=5 ∧ u i=12 ∧ r i=6 ∧ q i=13 ∧ carry d (i+1)=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=6 ∧ u i=13 ∧ r i=7 ∧ q i=14 ∧ carry d (i+1)=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0) ∨
      (d i=6 ∧ u i=13 ∧ r i=8 ∧ q i=17 ∧ carry d (i+1)=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=6 ∧ u i=14 ∧ r i=9 ∧ q i=18 ∧ carry d (i+1)=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0) ∨
      (d i=9 ∧ u i=9 ∧ r i=0 ∧ q i=0 ∧ carry d (i+1)=1 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) := by
    clear hA hQShape hQLower hQB
    rcases hRange.2.2.2.2.2.2 with h4 | h5 | h6 | h9
    · rcases hDOptions with ha | ha <;>
        rcases hUOptions with hb | hb <;>
        rcases hROptions with hc | hc
      · omega
      · omega
      · exact Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
      · omega
      · omega
      · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)))
    · rcases hDOptions with ha | ha <;>
        rcases hUOptions with hb | hb <;>
        rcases hROptions with hc | hc
      · omega
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)))))
      · omega
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)))))))
    · rcases hDOptions with ha | ha <;>
        rcases hUOptions with hb | hb <;>
        rcases hROptions with hc | hc
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩))))))))
      · omega
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩))))))))))
      · omega
      · omega
      · omega
    · rcases hDOptions with ha | ha <;>
        rcases hUOptions with hb | hb <;>
        rcases hROptions with hc | hc
      · omega
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)))))))))))
      · omega
      · omega
      · omega
      · omega
      · omega
  have hD5Back : d i=5 → backCarry u N (i+1)=1 := by
    intro hFive
    clear hA hRange hQShape hQLower hRQBalance hRQExact hQOptions
    rcases hDURQ with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 <;> omega
  have hJoined : (d i=4 ∧ u i=9 ∧ r i=0 ∧ q i=0 ∧ s i=1 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=4 ∧ u i=10 ∧ r i=1 ∧ q i=3 ∧ s i=4 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=1) ∨
      (d i=4 ∧ u i=10 ∧ r i=2 ∧ q i=4 ∧ s i=5 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=4 ∧ u i=10 ∧ r i=2 ∧ q i=5 ∧ s i=6 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=5 ∧ u i=11 ∧ r i=4 ∧ q i=8 ∧ s i=9 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=5 ∧ u i=11 ∧ r i=4 ∧ q i=9 ∧ s i=10 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=5 ∧ u i=11 ∧ r i=4 ∧ q i=9 ∧ s i=11 ∧ carry d (i+1)=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=5 ∧ u i=12 ∧ r i=6 ∧ q i=12 ∧ s i=4 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) ∨
      (d i=5 ∧ u i=12 ∧ r i=6 ∧ q i=13 ∧ s i=5 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=6 ∧ u i=13 ∧ r i=7 ∧ q i=14 ∧ s i=6 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0) ∨
      (d i=6 ∧ u i=13 ∧ r i=8 ∧ q i=17 ∧ s i=9 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1) ∨
      (d i=6 ∧ u i=14 ∧ r i=9 ∧ q i=18 ∧ s i=10 ∧ carry d (i+1)=0 ∧ carry q (i+1)=1 ∧ backCarry q N i=1 ∧ backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0) ∨
      (d i=9 ∧ u i=9 ∧ r i=0 ∧ q i=0 ∧ s i=1 ∧ carry d (i+1)=1 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧ backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=0) := by
    clear hA hRange hRQBalance hRQExact hQOptions
    rcases hDURQ with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11
    · rcases hQShape with hSmall | hEleven
      · exact Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
      · omega
    · rcases hQShape with hSmall | hEleven
      · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)
      · omega
    · rcases hQShape with hSmall | hEleven
      · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩))
      · omega
    · rcases hQShape with hSmall | hEleven
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)))
      · omega
    · rcases hQShape with hSmall | hEleven
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩))))
      · omega
    · rcases hQShape with hSmall | hEleven
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩))))))
    · rcases hQShape with hSmall | hEleven
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)))))))
      · omega
    · rcases hQShape with hSmall | hEleven
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩))))))))
      · omega
    · rcases hQShape with hSmall | hEleven
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)))))))))
      · omega
    · rcases hQShape with hSmall | hEleven
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩))))))))))
      · omega
    · rcases hQShape with hSmall | hEleven
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)))))))))))
      · omega
    · rcases hQShape with hSmall | hEleven
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩))))))))))))
      · omega
  exact ⟨hRange,hA,hRQExact,hD5Back,hJoined⟩

#print axioms P196.Direct196Nongrowth.GrowingOneFreeFutureJoinedRange.growing_one_free_future_joined_range
end P196.Direct196Nongrowth.GrowingOneFreeFutureJoinedRange
