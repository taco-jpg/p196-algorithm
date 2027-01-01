private theorem actual_room_clock
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[10,6,10,7,7,7,11]) :
    14≤n ∧ 21≤t := by
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canU
  have three : 3≤n := by omega
  have lowerWidth : t+11≤4*n := by omega
  have upperWidth : 2*n≤t+7 := by omega
  have ad := canonical_admissible _ _ _ can
  have h0 : columnSum d n 0=10 :=
    congrArg (fun w : List Nat => w.getD 0 0) head
  have h1 : columnSum d n 1=6 :=
    congrArg (fun w : List Nat => w.getD 1 0) head
  have h2 : columnSum d n 2=10 :=
    congrArg (fun w : List Nat => w.getD 2 0) head
  have h3 : columnSum d n 3=7 :=
    congrArg (fun w : List Nat => w.getD 3 0) head
  have h4 : columnSum d n 4=7 :=
    congrArg (fun w : List Nat => w.getD 4 0) head
  have h5 : columnSum d n 5=7 :=
    congrArg (fun w : List Nat => w.getD 5 0) head
  have h6 : columnSum d n 6=11 :=
    congrArg (fun w : List Nat => w.getD 6 0) head
  have room : 14≤n := by
    by_cases large : 14≤n
    · exact large
    have small : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
    rcases small with hn | hn | hn | hn | hn | hn | hn | hn | hn | hn | hn
    · have middle := h1
      rw [hn] at middle
      change d 1+d 1=6 at middle
      have digitZero : d 0≤9 := can.2.1 0 (by omega)
      have valueEq : value d 3=orbit 196 t := by
        simpa only [hn] using can.2.2.2
      change ((0+d 0*1)+d 1*10)+d 2*100=orbit 196 t at valueEq
      have early : t=0 ∨ t=1 := by omega
      rcases early with atZero | atOne
      · rw [atZero] at valueEq
        change ((0+d 0*1)+d 1*10)+d 2*100=196 at valueEq
        omega
      · rw [atOne,Lychrel196.first_steps.1] at valueEq
        omega
    · have symmetric := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=3 by omega,h0,h3] at symmetric
      omega
    · have symmetric := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=4 by omega,h0,h4] at symmetric
      omega
    · have symmetric := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=5 by omega,h0,h5] at symmetric
      omega
    · have symmetric := ad.2.2.2.1 0 (by omega)
      rw [show n-1-0=6 by omega,h0,h6] at symmetric
      omega
    · have symmetric := ad.2.2.2.1 1 (by omega)
      rw [show n-1-1=6 by omega,h1,h6] at symmetric
      omega
    · have symmetric := ad.2.2.2.1 2 (by omega)
      rw [show n-1-2=6 by omega,h2,h6] at symmetric
      omega
    · have symmetric := ad.2.2.2.1 3 (by omega)
      rw [show n-1-3=6 by omega,h3,h6] at symmetric
      omega
    · have symmetric := ad.2.2.2.1 4 (by omega)
      rw [show n-1-4=6 by omega,h4,h6] at symmetric
      omega
    · have symmetric := ad.2.2.2.1 5 (by omega)
      rw [show n-1-5=6 by omega,h5,h6] at symmetric
      omega
    · have center := ad.2.2.2.2 6 (by omega) (by omega)
      rw [h6] at center
      omega
  exact ⟨room,by omega⟩

