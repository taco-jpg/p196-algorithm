import P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackEightDeparture
open P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance
open P196.Direct196Nongrowth.OneLowTwoBackThreeFourNine
open P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance
open P196.Direct196Nongrowth.OneLowTwoBackSevenFourReturn
open P196.Direct196Nongrowth.OneLowTwoBackSevenNineTenReturn
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen
open P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete
open P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows
open P196.Direct196Nongrowth.OneLowTwoBackFourteenPhysicalCore
open P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing
set_option autoImplicit false

example
    (e u : Nat → Nat) (E L start q selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ b, b<L → nextColumns e E b=u b)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : q+1<E)
    (hRows : ((((u q))=11 ∧ ((nextColumns u L q))=4 ∧ ((nextColumns (nextColumns u L) L q))=9 ∧ ((MirroredThirdRow u L q))=9 ∧ ((carry u (L-(q+1))))=1 ∧ ((carry (nextColumns u L) (L-(q+1))))=0 ∧ ((carry (nextColumns (nextColumns u L) L) (L-(q+1))))=1 ∧ ((carry u (q+1)))=1 ∧ ((carry (nextColumns u L) (q+1)))=0 ∧ ((carry (nextColumns (nextColumns u L) L) (q+1)))=0) ∨
  (((u q))=12 ∧ ((nextColumns u L q))=6 ∧ ((nextColumns (nextColumns u L) L q))=14 ∧ ((MirroredThirdRow u L q))=9 ∧ ((carry u (L-(q+1))))=1 ∧ ((carry (nextColumns u L) (L-(q+1))))=1 ∧ ((carry (nextColumns (nextColumns u L) L) (L-(q+1))))=1 ∧ ((carry u (q+1)))=1 ∧ ((carry (nextColumns u L) (q+1)))=0 ∧ ((carry (nextColumns (nextColumns u L) L) (q+1)))=1) ∨
  (((u q))=13 ∧ ((nextColumns u L q))=7 ∧ ((nextColumns (nextColumns u L) L q))=15 ∧ ((MirroredThirdRow u L q))=10 ∧ ((carry u (L-(q+1))))=0 ∧ ((carry (nextColumns u L) (L-(q+1))))=0 ∧ ((carry (nextColumns (nextColumns u L) L) (L-(q+1))))=0 ∧ ((carry u (q+1)))=1 ∧ ((carry (nextColumns u L) (q+1)))=0 ∧ ((carry (nextColumns (nextColumns u L) L) (q+1)))=1) ∨
  (((u q))=13 ∧ ((nextColumns u L q))=7 ∧ ((nextColumns (nextColumns u L) L q))=15 ∧ ((MirroredThirdRow u L q))=11 ∧ ((carry u (L-(q+1))))=0 ∧ ((carry (nextColumns u L) (L-(q+1))))=0 ∧ ((carry (nextColumns (nextColumns u L) L) (L-(q+1))))=1 ∧ ((carry u (q+1)))=1 ∧ ((carry (nextColumns u L) (q+1)))=0 ∧ ((carry (nextColumns (nextColumns u L) L) (q+1)))=1) ∨
  (((u q))=13 ∧ ((nextColumns u L q))=8 ∧ ((nextColumns (nextColumns u L) L q))=17 ∧ ((MirroredThirdRow u L q))=14 ∧ ((carry u (L-(q+1))))=1 ∧ ((carry (nextColumns u L) (L-(q+1))))=0 ∧ ((carry (nextColumns (nextColumns u L) L) (L-(q+1))))=0 ∧ ((carry u (q+1)))=1 ∧ ((carry (nextColumns u L) (q+1)))=0 ∧ ((carry (nextColumns (nextColumns u L) L) (q+1)))=1) ∨
  (((u q))=14 ∧ ((nextColumns u L q))=9 ∧ ((nextColumns (nextColumns u L) L q))=9 ∧ ((MirroredThirdRow u L q))=9 ∧ ((carry u (L-(q+1))))=0 ∧ ((carry (nextColumns u L) (L-(q+1))))=0 ∧ ((carry (nextColumns (nextColumns u L) L) (L-(q+1))))=1 ∧ ((carry u (q+1)))=1 ∧ ((carry (nextColumns u L) (q+1)))=1 ∧ ((carry (nextColumns (nextColumns u L) L) (q+1)))=0)))
    (hIncoming : (((u) (q)=11 ∧ (e) (q)=5+9*carry (e) ((E)-(q)) ∧ carry (e) ((q)+1)=carry (e) ((E)-(q)) ∧
    (((e) (q)=5 ∧ carry (e) ((E)-(q))=0 ∧ carry (e) ((q)+1)=0) ∨
      ((e) (q)=14 ∧ carry (e) ((E)-(q))=1 ∧ carry (e) ((q)+1)=1))) ∨
  ((u) (q)=12 ∧ (e) (q)=6+9*carry (e) ((E)-(q)) ∧ carry (e) ((q)+1)=carry (e) ((E)-(q)) ∧
    (((e) (q)=6 ∧ carry (e) ((E)-(q))=0 ∧ carry (e) ((q)+1)=0) ∨
      ((e) (q)=15 ∧ carry (e) ((E)-(q))=1 ∧ carry (e) ((q)+1)=1))) ∨
  ((u) (q)=13 ∧ (e) (q)=7+9*carry (e) ((E)-(q)) ∧ carry (e) ((q)+1)=carry (e) ((E)-(q)) ∧
    (((e) (q)=7 ∧ carry (e) ((E)-(q))=0 ∧ carry (e) ((q)+1)=0) ∨
      ((e) (q)=16 ∧ carry (e) ((E)-(q))=1 ∧ carry (e) ((q)+1)=1))) ∨
  ((u) (q)=14 ∧ (e) (q)=8+9*carry (e) ((E)-(q)) ∧ carry (e) ((q)+1)=carry (e) ((E)-(q)) ∧
    (((e) (q)=8 ∧ carry (e) ((E)-(q))=0 ∧ carry (e) ((q)+1)=0) ∨
      ((e) (q)=17 ∧ carry (e) ((E)-(q))=1 ∧ carry (e) ((q)+1)=1)))))
    (hStart : start≤q) (hBefore : q≤selected)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14)
    (hPrefix : ∀ j, start≤j → j<selected → MirroredThirdRow u L j=9)
    (hTwelve : u q=12) :
    False := by
  simpa only [MirroredOneLowRows,MirroredOneLowIncoming] using (P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing.physical_one_low_twelve_impossible e u E L start q selected he hu hEL heg heu hU0 hT0 hR0 hRoom hRows hIncoming hStart hBefore hExit hPrefix hTwelve)

example
    (e u : Nat → Nat) (E L start s selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ b, b<L → nextColumns e E b=u b)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hStart : start≤s) (hStrict : s<selected) (hSelectedL : selected<L)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14)
    (hPrefix : ∀ j, start≤j → j<selected → MirroredThirdRow u L j=9)
    (hPoint : (let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  (s)<(E) ∧ (u) (s)=15 ∧ T (s)=12 ∧ R (s)=4 ∧ Q (s)=9 ∧
  carry (u) ((L)-((s)+1))=1 ∧ carry T ((L)-((s)+1))=0 ∧ carry R ((L)-((s)+1))=1 ∧
  carry (u) ((s)+1)=1 ∧ carry T ((s)+1)=1 ∧ carry R ((s)+1)=0 ∧
  (e) (s)=6+9*carry (e) ((E)-(s)) ∧ carry (e) ((s)+1)=carry (e) ((E)-(s)) ∧
  (((e) (s)=6 ∧ carry (e) ((E)-(s))=0 ∧ carry (e) ((s)+1)=0) ∨
    ((e) (s)=15 ∧ carry (e) ((E)-(s))=1 ∧ carry (e) ((s)+1)=1)) ∧
  (s)+1≤(selected) ∧
  (((s)+1=(E) ∧ carry (u) 2=1) ∨ (s)+1<(E)) ∧
  (s)+1<(E) ∧
  (carry T 2=1 → (s)+2<(E)) ∧
  ((u) 1=7 → carry (u) 2=0 ∧ carry T 2=1 ∧ (s)+2<(E))))
    (hTTwo : carry (nextColumns u L) 2=1) :
    (let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  (s)<(E) ∧ (u) (s)=15 ∧ T (s)=12 ∧ R (s)=4 ∧ Q (s)=9 ∧
  carry (u) ((L)-((s)+1))=1 ∧ carry T ((L)-((s)+1))=0 ∧ carry R ((L)-((s)+1))=1 ∧
  carry (u) ((s)+1)=1 ∧ carry T ((s)+1)=1 ∧ carry R ((s)+1)=0 ∧
  (e) (s)=6+9*carry (e) ((E)-(s)) ∧ carry (e) ((s)+1)=carry (e) ((E)-(s)) ∧
  (((e) (s)=6 ∧ carry (e) ((E)-(s))=0 ∧ carry (e) ((s)+1)=0) ∨
    ((e) (s)=15 ∧ carry (e) ((E)-(s))=1 ∧ carry (e) ((s)+1)=1)) ∧
  (s)+1≤(selected) ∧
  (((s)+1=(E) ∧ carry (u) 2=1) ∨ (s)+1<(E)) ∧
  (s)+1<(E) ∧
  (carry T 2=1 → (s)+2<(E)) ∧
  ((u) 1=7 → carry (u) 2=0 ∧ carry T 2=1 ∧ (s)+2<(E))) ∧
    (let q := (s)+1
  let Q := MirroredThirdRow (u) (L)
  (selected)<(L) ∧ (Q (selected)=10 ∨ Q (selected)=11 ∨ Q (selected)=14) ∧
  (∀ j, (start)≤j → j<(selected) → Q j=9) ∧
  q<(E) ∧ q+1<(E) ∧ q≤(selected) ∧ (selected)-q<(selected)-(s) ∧
  (let q := ((s))+1
  let T := nextColumns ((u)) ((L))
  let R := nextColumns T ((L))
  let Q := nextColumns R ((L))
  ((e)) ((s))=6+9*carry ((e)) (((E))-((s))) ∧ carry ((e)) q=carry ((e)) (((E))-((s))) ∧
  ((((e)) ((s))=6 ∧ carry ((e)) (((E))-((s)))=0 ∧ carry ((e)) q=0) ∨
    (((e)) ((s))=15 ∧ carry ((e)) (((E))-((s)))=1 ∧ carry ((e)) q=1)) ∧
  ((((((u)) q))=11 ∧ ((T q))=4 ∧ ((R q))=9 ∧ ((Q q))=9 ∧ ((carry ((u)) (((L))-(q+1))))=1 ∧ ((carry T (((L))-(q+1))))=0 ∧ ((carry R (((L))-(q+1))))=1 ∧ ((carry ((u)) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=0) ∨
  (((((u)) q))=12 ∧ ((T q))=6 ∧ ((R q))=14 ∧ ((Q q))=9 ∧ ((carry ((u)) (((L))-(q+1))))=1 ∧ ((carry T (((L))-(q+1))))=1 ∧ ((carry R (((L))-(q+1))))=1 ∧ ((carry ((u)) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=1) ∨
  (((((u)) q))=13 ∧ ((T q))=7 ∧ ((R q))=15 ∧ ((Q q))=10 ∧ ((carry ((u)) (((L))-(q+1))))=0 ∧ ((carry T (((L))-(q+1))))=0 ∧ ((carry R (((L))-(q+1))))=0 ∧ ((carry ((u)) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=1) ∨
  (((((u)) q))=13 ∧ ((T q))=7 ∧ ((R q))=15 ∧ ((Q q))=11 ∧ ((carry ((u)) (((L))-(q+1))))=0 ∧ ((carry T (((L))-(q+1))))=0 ∧ ((carry R (((L))-(q+1))))=1 ∧ ((carry ((u)) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=1) ∨
  (((((u)) q))=13 ∧ ((T q))=8 ∧ ((R q))=17 ∧ ((Q q))=14 ∧ ((carry ((u)) (((L))-(q+1))))=1 ∧ ((carry T (((L))-(q+1))))=0 ∧ ((carry R (((L))-(q+1))))=0 ∧ ((carry ((u)) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=1) ∨
  (((((u)) q))=14 ∧ ((T q))=9 ∧ ((R q))=9 ∧ ((Q q))=9 ∧ ((carry ((u)) (((L))-(q+1))))=0 ∧ ((carry T (((L))-(q+1))))=0 ∧ ((carry R (((L))-(q+1))))=1 ∧ ((carry ((u)) (q+1)))=1 ∧ ((carry T (q+1)))=1 ∧ ((carry R (q+1)))=0)) ∧
  (((((u))) (q)=11 ∧ (((e))) (q)=5+9*carry (((e))) ((((E)))-(q)) ∧ carry (((e))) ((q)+1)=carry (((e))) ((((E)))-(q)) ∧
    (((((e))) (q)=5 ∧ carry (((e))) ((((E)))-(q))=0 ∧ carry (((e))) ((q)+1)=0) ∨
      ((((e))) (q)=14 ∧ carry (((e))) ((((E)))-(q))=1 ∧ carry (((e))) ((q)+1)=1))) ∨
  ((((u))) (q)=12 ∧ (((e))) (q)=6+9*carry (((e))) ((((E)))-(q)) ∧ carry (((e))) ((q)+1)=carry (((e))) ((((E)))-(q)) ∧
    (((((e))) (q)=6 ∧ carry (((e))) ((((E)))-(q))=0 ∧ carry (((e))) ((q)+1)=0) ∨
      ((((e))) (q)=15 ∧ carry (((e))) ((((E)))-(q))=1 ∧ carry (((e))) ((q)+1)=1))) ∨
  ((((u))) (q)=13 ∧ (((e))) (q)=7+9*carry (((e))) ((((E)))-(q)) ∧ carry (((e))) ((q)+1)=carry (((e))) ((((E)))-(q)) ∧
    (((((e))) (q)=7 ∧ carry (((e))) ((((E)))-(q))=0 ∧ carry (((e))) ((q)+1)=0) ∨
      ((((e))) (q)=16 ∧ carry (((e))) ((((E)))-(q))=1 ∧ carry (((e))) ((q)+1)=1))) ∨
  ((((u))) (q)=14 ∧ (((e))) (q)=8+9*carry (((e))) ((((E)))-(q)) ∧ carry (((e))) ((q)+1)=carry (((e))) ((((E)))-(q)) ∧
    (((((e))) (q)=8 ∧ carry (((e))) ((((E)))-(q))=0 ∧ carry (((e))) ((q)+1)=0) ∨
      ((((e))) (q)=17 ∧ carry (((e))) ((((E)))-(q))=1 ∧ carry (((e))) ((q)+1)=1))))) ∧ (u) q≠12 ∧
  ((q<(selected) ∧ ((u) q=11 ∨ (u) q=14)) ∨ (q=(selected) ∧ (u) q=13))) := by
  simpa only [SevenStrictFifteenProfile,SevenFifteenFollowingProfile,MirroredFourteenFollowingProfile,MirroredOneLowRows,MirroredOneLowIncoming] using (P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing.physical_seven_fifteen_following e u E L start s selected he hu hEL heg heu hU0 hT0 hR0 hStart hStrict hSelectedL hExit hPrefix hPoint hTTwo)

example





    (e u : Nat → Nat) (E L start i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hMatched : carry e i=carry e (E-(i-1)))
    (hEight : u i=8)
    (hFirst : u 0=1)
    (hStart : start≤i) (hBetween : i≤selected) (hSelectedL : selected<L)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hPrefix : ∀ j, start≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    (((((((let k := (((((((i)))))))+1
  let T := nextColumns (((((((u))))))) (((((((L)))))))
  let R := nextColumns T (((((((L)))))))
  let Q := nextColumns R (((((((L)))))))
  ((((((((((e)))))))) ((((((((i))))))))=0 ∧ carry ((((((((e)))))))) (((((((((E))))))))-((((((((i)))))))))=0 ∧ carry ((((((((e)))))))) (((((((((i))))))))+1)=0) ∨
    (((((((((e)))))))) ((((((((i))))))))=9 ∧ carry ((((((((e)))))))) (((((((((E))))))))-((((((((i)))))))))=1 ∧ carry ((((((((e)))))))) (((((((((E))))))))-(((((((((i))))))))+1))=1 ∧ carry ((((((((e)))))))) (((((((((i))))))))+1)=1 ∧
      ((((((((e)))))))) (((((((((i))))))))-1)=17 ∧ carry ((((((((e)))))))) (((((((((E))))))))-(((((((((i))))))))-1))=1 ∧ carry ((((((((e)))))))) ((((((((i))))))))=1)) ∧
  (((((((((((u))))))) (((((((i)))))))))=4 ∧ ((T (((((((i)))))))))=9 ∧ ((R (((((((i)))))))))=9 ∧ ((Q (((((((i)))))))))=9 ∧ ((carry (((((((u))))))) ((((((((L)))))))-((((((((i)))))))+1))))=0 ∧ ((carry T ((((((((L)))))))-((((((((i)))))))+1))))=1 ∧ ((carry R ((((((((L)))))))-((((((((i)))))))+1))))=1) ∨
  ((((((((((u))))))) (((((((i)))))))))=6 ∧ ((T (((((((i)))))))))=14 ∧ ((R (((((((i)))))))))=9 ∧ ((Q (((((((i)))))))))=9 ∧ ((carry (((((((u))))))) ((((((((L)))))))-((((((((i)))))))+1))))=1 ∧ ((carry T ((((((((L)))))))-((((((((i)))))))+1))))=1 ∧ ((carry R ((((((((L)))))))-((((((((i)))))))+1))))=1) ∨
  ((((((((((u))))))) (((((((i)))))))))=8 ∧ ((T (((((((i)))))))))=17 ∧ ((R (((((((i)))))))))=14 ∧ ((Q (((((((i)))))))))=9 ∧ ((carry (((((((u))))))) ((((((((L)))))))-((((((((i)))))))+1))))=0 ∧ ((carry T ((((((((L)))))))-((((((((i)))))))+1))))=0 ∧ ((carry R ((((((((L)))))))-((((((((i)))))))+1))))=1) ∨
  ((((((((((u))))))) (((((((i)))))))))=8 ∧ ((T (((((((i)))))))))=17 ∧ ((R (((((((i)))))))))=15 ∧ ((Q (((((((i)))))))))=10 ∧ ((carry (((((((u))))))) ((((((((L)))))))-((((((((i)))))))+1))))=0 ∧ ((carry T ((((((((L)))))))-((((((((i)))))))+1))))=1 ∧ ((carry R ((((((((L)))))))-((((((((i)))))))+1))))=0) ∨
  ((((((((((u))))))) (((((((i)))))))))=8 ∧ ((T (((((((i)))))))))=17 ∧ ((R (((((((i)))))))))=15 ∧ ((Q (((((((i)))))))))=11 ∧ ((carry (((((((u))))))) ((((((((L)))))))-((((((((i)))))))+1))))=0 ∧ ((carry T ((((((((L)))))))-((((((((i)))))))+1))))=1 ∧ ((carry R ((((((((L)))))))-((((((((i)))))))+1))))=1) ∨
  ((((((((((u))))))) (((((((i)))))))))=8 ∧ ((T (((((((i)))))))))=18 ∧ ((R (((((((i)))))))))=17 ∧ ((Q (((((((i)))))))))=14 ∧ ((carry (((((((u))))))) ((((((((L)))))))-((((((((i)))))))+1))))=1 ∧ ((carry T ((((((((L)))))))-((((((((i)))))))+1))))=1 ∧ ((carry R ((((((((L)))))))-((((((((i)))))))+1))))=0) ∨
  ((((((((((u))))))) (((((((i)))))))))=9 ∧ ((T (((((((i)))))))))=9 ∧ ((R (((((((i)))))))))=9 ∧ ((Q (((((((i)))))))))=9 ∧ ((carry (((((((u))))))) ((((((((L)))))))-((((((((i)))))))+1))))=0 ∧ ((carry T ((((((((L)))))))-((((((((i)))))))+1))))=1 ∧ ((carry R ((((((((L)))))))-((((((((i)))))))+1))))=1)) ∧
  carry (((((((u))))))) ((((((((i)))))))+1)=((((((((u))))))) (((((((i)))))))+1)/10 ∧ carry T ((((((((i)))))))+1)=T (((((((i)))))))/10 ∧ carry R ((((((((i)))))))+1)=R (((((((i)))))))/10 ∧
  (Q (((((((selected)))))))=10 ∨ Q (((((((selected)))))))=11 ∨ Q (((((((selected)))))))=14) ∧
  (∀ j, (((((((start)))))))≤j → j<(((((((selected))))))) → Q j=9) ∧
  (((((((((i)))))))=(((((((selected))))))) ∧ (((((((((((u))))))) (((((((i)))))))))=8 ∧ ((T (((((((i)))))))))=17 ∧ ((R (((((((i)))))))))=15 ∧ ((Q (((((((i)))))))))=10 ∧ ((carry (((((((u))))))) ((((((((L)))))))-((((((((i)))))))+1))))=0 ∧ ((carry T ((((((((L)))))))-((((((((i)))))))+1))))=1 ∧ ((carry R ((((((((L)))))))-((((((((i)))))))+1))))=0) ∨
    ((((((((((u))))))) (((((((i)))))))))=8 ∧ ((T (((((((i)))))))))=17 ∧ ((R (((((((i)))))))))=15 ∧ ((Q (((((((i)))))))))=11 ∧ ((carry (((((((u))))))) ((((((((L)))))))-((((((((i)))))))+1))))=0 ∧ ((carry T ((((((((L)))))))-((((((((i)))))))+1))))=1 ∧ ((carry R ((((((((L)))))))-((((((((i)))))))+1))))=1) ∨
    ((((((((((u))))))) (((((((i)))))))))=8 ∧ ((T (((((((i)))))))))=18 ∧ ((R (((((((i)))))))))=17 ∧ ((Q (((((((i)))))))))=14 ∧ ((carry (((((((u))))))) ((((((((L)))))))-((((((((i)))))))+1))))=1 ∧ ((carry T ((((((((L)))))))-((((((((i)))))))+1))))=1 ∧ ((carry R ((((((((L)))))))-((((((((i)))))))+1))))=0))) ∨
   ((((((((i)))))))<(((((((selected))))))) ∧ k≤(((((((selected))))))) ∧ k<(((((((E))))))) ∧ (((((((selected)))))))-k<(((((((selected)))))))-(((((((i))))))) ∧
    (let k := ((((((((i))))))))+1
  let T := nextColumns ((((((((u)))))))) ((((((((L))))))))
  let R := nextColumns T ((((((((L))))))))
  let Q := nextColumns R ((((((((L))))))))
  ((((((((u)))))))) ((((((((i))))))))=8 ∧ T ((((((((i))))))))=17 ∧ R ((((((((i))))))))=14 ∧ Q ((((((((i))))))))=9 ∧
  carry ((((((((u)))))))) (((((((((L))))))))-k)=0 ∧ carry T (((((((((L))))))))-k)=0 ∧ carry R (((((((((L))))))))-k)=1 ∧
  carry ((((((((u)))))))) k=0 ∧ carry T k=1 ∧ carry R k=1 ∧
  (((((((((((e))))))))) (((((((((i)))))))))=0 ∧ carry (((((((((e))))))))) ((((((((((E)))))))))-(((((((((i))))))))))=0 ∧ carry (((((((((e))))))))) ((((((((((i)))))))))+1)=0) ∨
    ((((((((((e))))))))) (((((((((i)))))))))=9 ∧ carry (((((((((e))))))))) ((((((((((E)))))))))-(((((((((i))))))))))=1 ∧ carry (((((((((e))))))))) ((((((((((E)))))))))-((((((((((i)))))))))+1))=1 ∧ carry (((((((((e))))))))) ((((((((((i)))))))))+1)=1 ∧
      (((((((((e))))))))) ((((((((((i)))))))))-1)=17 ∧ carry (((((((((e))))))))) ((((((((((E)))))))))-((((((((((i)))))))))-1))=1 ∧ carry (((((((((e))))))))) (((((((((i)))))))))=1)) ∧
  ((((((((((((u)))))))) k))=3 ∧ ((T k))=6 ∧ ((R k))=14 ∧ ((Q k))=9 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-(k+1))))=0 ∧ ((carry T (((((((((L))))))))-(k+1))))=1 ∧ ((carry R (((((((((L))))))))-(k+1))))=0) ∨
    (((((((((((u)))))))) k))=3 ∧ ((T k))=6 ∧ ((R k))=14 ∧ ((Q k))=10 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-(k+1))))=0 ∧ ((carry T (((((((((L))))))))-(k+1))))=1 ∧ ((carry R (((((((((L))))))))-(k+1))))=1) ∨
    (((((((((((u)))))))) k))=3 ∧ ((T k))=7 ∧ ((R k))=15 ∧ ((Q k))=11 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-(k+1))))=1 ∧ ((carry T (((((((((L))))))))-(k+1))))=0 ∧ ((carry R (((((((((L))))))))-(k+1))))=0) ∨
    (((((((((((u)))))))) k))=3 ∧ ((T k))=7 ∧ ((R k))=16 ∧ ((Q k))=14 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-(k+1))))=1 ∧ ((carry T (((((((((L))))))))-(k+1))))=1 ∧ ((carry R (((((((((L))))))))-(k+1))))=1)) ∧
  ((((((((u)))))))) k=3 ∧ carry ((((((((u)))))))) (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1 ∧
  ((((((((e)))))))) k=3+9*carry ((((((((e)))))))) (((((((((E))))))))-k) ∧ carry ((((((((e)))))))) (k+1)=carry ((((((((e)))))))) (((((((((E))))))))-k) ∧
  ((((((((((e)))))))) k=3 ∧ carry ((((((((e)))))))) (((((((((E))))))))-k)=0 ∧ carry ((((((((e)))))))) (k+1)=0) ∨
   (((((((((e)))))))) k=12 ∧ carry ((((((((e)))))))) (((((((((E))))))))-k)=1 ∧ carry ((((((((e)))))))) (k+1)=1)) ∧
  (((((((((e)))))))) ((((((((i))))))))=9 → ((((((((e)))))))) k=12 ∧ carry ((((((((e)))))))) (((((((((E))))))))-k)=1 ∧ carry ((((((((e)))))))) (k+1)=1)) ∧
    ((k<(((((((selected))))))) ∧ (((((((u))))))) k=3 ∧ T k=6 ∧ R k=14 ∧ Q k=9 ∧
        carry (((((((u))))))) ((((((((L)))))))-(k+1))=0 ∧ carry T ((((((((L)))))))-(k+1))=1 ∧ carry R ((((((((L)))))))-(k+1))=0) ∨
     (k=(((((((selected))))))) ∧ (((((((((((u))))))) k))=3 ∧ ((T k))=6 ∧ ((R k))=14 ∧ ((Q k))=10 ∧ ((carry (((((((u))))))) ((((((((L)))))))-(k+1))))=0 ∧ ((carry T ((((((((L)))))))-(k+1))))=1 ∧ ((carry R ((((((((L)))))))-(k+1))))=1) ∨
    ((((((((((u))))))) k))=3 ∧ ((T k))=7 ∧ ((R k))=15 ∧ ((Q k))=11 ∧ ((carry (((((((u))))))) ((((((((L)))))))-(k+1))))=1 ∧ ((carry T ((((((((L)))))))-(k+1))))=0 ∧ ((carry R ((((((((L)))))))-(k+1))))=0) ∨
    ((((((((((u))))))) k))=3 ∧ ((T k))=7 ∧ ((R k))=16 ∧ ((Q k))=14 ∧ ((carry (((((((u))))))) ((((((((L)))))))-(k+1))))=1 ∧ ((carry T ((((((((L)))))))-(k+1))))=1 ∧ ((carry R ((((((((L)))))))-(k+1))))=1))))))) ∧
  (((((((i))))))+1<((((((selected)))))) →
    let p := ((((((i))))))+1
    let j := p+1
    let T := nextColumns ((((((u)))))) ((((((L))))))
    let R := nextColumns T ((((((L))))))
    let Q := nextColumns R ((((((L))))))
    (let j := (p)+1
  let T := nextColumns (((((((u))))))) (((((((L)))))))
  let R := nextColumns T (((((((L)))))))
  let Q := nextColumns R (((((((L)))))))
  (((((((u))))))) (p)=3 ∧ T (p)=6 ∧ R (p)=14 ∧ Q (p)=9 ∧ j<(((((((E))))))) ∧
  (((((((e))))))) (p)=3+9*carry (((((((e))))))) ((((((((E)))))))-(p)) ∧ carry (((((((e))))))) j=carry (((((((e))))))) ((((((((E)))))))-(p)) ∧
  carry (((((((u))))))) j=0 ∧ carry T j=0 ∧ carry R j=1 ∧
  carry (((((((u))))))) ((((((((L)))))))-j)=0 ∧ carry T ((((((((L)))))))-j)=1 ∧ carry R ((((((((L)))))))-j)=0 ∧
  (((((((((((u))))))) j))=4 ∧ ((T j))=9 ∧ ((R j))=9 ∧ ((Q j))=9 ∧ ((carry (((((((u))))))) ((((((((L)))))))-(j+1))))=1 ∧ ((carry T ((((((((L)))))))-(j+1))))=1 ∧ ((carry R ((((((((L)))))))-(j+1))))=0) ∨
  ((((((((((u))))))) j))=6 ∧ ((T j))=12 ∧ ((R j))=4 ∧ ((Q j))=9 ∧ ((carry (((((((u))))))) ((((((((L)))))))-(j+1))))=0 ∧ ((carry T ((((((((L)))))))-(j+1))))=0 ∧ ((carry R ((((((((L)))))))-(j+1))))=0) ∨
  ((((((((((u))))))) j))=7 ∧ ((T j))=14 ∧ ((R j))=9 ∧ ((Q j))=9 ∧ ((carry (((((((u))))))) ((((((((L)))))))-(j+1))))=0 ∧ ((carry T ((((((((L)))))))-(j+1))))=1 ∧ ((carry R ((((((((L)))))))-(j+1))))=0) ∨
  ((((((((((u))))))) j))=6 ∧ ((T j))=12 ∧ ((R j))=4 ∧ ((Q j))=10 ∧ ((carry (((((((u))))))) ((((((((L)))))))-(j+1))))=0 ∧ ((carry T ((((((((L)))))))-(j+1))))=0 ∧ ((carry R ((((((((L)))))))-(j+1))))=1) ∨
  ((((((((((u))))))) j))=6 ∧ ((T j))=12 ∧ ((R j))=5 ∧ ((Q j))=11 ∧ ((carry (((((((u))))))) ((((((((L)))))))-(j+1))))=0 ∧ ((carry T ((((((((L)))))))-(j+1))))=1 ∧ ((carry R ((((((((L)))))))-(j+1))))=0) ∨
  ((((((((((u))))))) j))=6 ∧ ((T j))=13 ∧ ((R j))=6 ∧ ((Q j))=14 ∧ ((carry (((((((u))))))) ((((((((L)))))))-(j+1))))=1 ∧ ((carry T ((((((((L)))))))-(j+1))))=0 ∧ ((carry R ((((((((L)))))))-(j+1))))=1)) ∧
  (((((((e))))))) j=((((((((u))))))) j-3)+9*carry (((((((e))))))) ((((((((E)))))))-j) ∧ carry (((((((e))))))) (j+1)=carry (((((((e))))))) ((((((((E)))))))-j) ∧
  carry (((((((u))))))) (j+1)=(((((((u))))))) j/10 ∧ carry T (j+1)=T j/10 ∧
  carry R (j+1)=(R j+1)/10) ∧ j≤((((((selected)))))) ∧ ((((((selected))))))-j<((((((selected))))))-p ∧
    ((j<((((((selected)))))) ∧ Q j=9 ∧
        ((((((((((u)))))) j))=4 ∧ ((T j))=9 ∧ ((R j))=9 ∧ ((carry ((((((u)))))) (((((((L))))))-(j+1))))=1 ∧ ((carry T (((((((L))))))-(j+1))))=1 ∧ ((carry R (((((((L))))))-(j+1))))=0) ∨
  (((((((((u)))))) j))=6 ∧ ((T j))=12 ∧ ((R j))=4 ∧ ((carry ((((((u)))))) (((((((L))))))-(j+1))))=0 ∧ ((carry T (((((((L))))))-(j+1))))=0 ∧ ((carry R (((((((L))))))-(j+1))))=0) ∨
  (((((((((u)))))) j))=7 ∧ ((T j))=14 ∧ ((R j))=9 ∧ ((carry ((((((u)))))) (((((((L))))))-(j+1))))=0 ∧ ((carry T (((((((L))))))-(j+1))))=1 ∧ ((carry R (((((((L))))))-(j+1))))=0)) ∧
        (((((((u)))))) j=6 → j+1=((((((selected)))))) ∧ ((((((selected))))))=((((((E)))))) ∧
          ((((((u)))))) (j+1)=1 ∧ T (j+1)=2 ∧ R (j+1)=5 ∧ Q (j+1)=10) ∧
        (((((((u)))))) 1=7 → ((((((u)))))) j≠6)) ∨
     (j=((((((selected)))))) ∧ ((((((((((u)))))) j))=6 ∧ ((T j))=12 ∧ ((R j))=4 ∧ ((Q j))=10 ∧ ((carry ((((((u)))))) (((((((L))))))-(j+1))))=0 ∧ ((carry T (((((((L))))))-(j+1))))=0 ∧ ((carry R (((((((L))))))-(j+1))))=1) ∨
  (((((((((u)))))) j))=6 ∧ ((T j))=12 ∧ ((R j))=5 ∧ ((Q j))=11 ∧ ((carry ((((((u)))))) (((((((L))))))-(j+1))))=0 ∧ ((carry T (((((((L))))))-(j+1))))=1 ∧ ((carry R (((((((L))))))-(j+1))))=0) ∨
  (((((((((u)))))) j))=6 ∧ ((T j))=13 ∧ ((R j))=6 ∧ ((Q j))=14 ∧ ((carry ((((((u)))))) (((((((L))))))-(j+1))))=1 ∧ ((carry T (((((((L))))))-(j+1))))=0 ∧ ((carry R (((((((L))))))-(j+1))))=1)))))) ∧
  ((((((i)))))+2<(((((selected))))) → (((((u))))) ((((((i)))))+2)=4 →
    let j := (((((i)))))+2
    let k := j+1
    (let k := (j)+1
  let T := nextColumns ((((((u)))))) ((((((L))))))
  let R := nextColumns T ((((((L))))))
  let Q := nextColumns R ((((((L))))))
  k<((((((E)))))) ∧ ((((((u)))))) k≤11 ∧ ((((((u)))))) k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧
  carry ((((((u)))))) (((((((L))))))-(k+1))=1 ∧ carry T (((((((L))))))-(k+1))=1 ∧ carry R (((((((L))))))-(k+1))=0 ∧
  carry ((((((u)))))) (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1 ∧
  ((((((e)))))) (j)=1+9*carry ((((((e)))))) (((((((E))))))-(j)) ∧ carry ((((((e)))))) k=carry ((((((e)))))) (((((((E))))))-(j)) ∧
  ((((((e)))))) k=8+9*carry ((((((e)))))) (((((((E))))))-k) ∧ carry ((((((e)))))) (k+1)=carry ((((((e)))))) (((((((E))))))-k)) ∧
    k<(((((selected))))) ∧ (((((selected)))))-k<(((((selected)))))-j)) ∧
  (((((i))))+2<((((selected)))) → ((((u)))) (((((i))))+2)=7 →
    let j := ((((i))))+2
    let k := j+1
    let T := nextColumns ((((u)))) ((((L))))
    let R := nextColumns T ((((L))))
    let Q := nextColumns R ((((L))))
    (let k := (j)+1
  let T := nextColumns (((((u))))) (((((L)))))
  let R := nextColumns T (((((L)))))
  let Q := nextColumns R (((((L)))))
  (((((u))))) (j)=7 ∧ T (j)=14 ∧ R (j)=9 ∧ Q (j)=9 ∧ k<(((((E))))) ∧
  (((((e))))) (j)=4+9*carry (((((e))))) ((((((E)))))-(j)) ∧ carry (((((e))))) k=carry (((((e))))) ((((((E)))))-(j)) ∧
  carry (((((u))))) k=0 ∧ carry T k=1 ∧ carry R k=1 ∧
  carry (((((u))))) ((((((L)))))-k)=0 ∧ carry T ((((((L)))))-k)=1 ∧ carry R ((((((L)))))-k)=0 ∧
  (((((((((u))))) k))=5 ∧ ((T k))=11 ∧ ((R k))=4 ∧ ((Q k))=9 ∧ ((carry (((((u))))) ((((((L)))))-(k+1))))=1 ∧ ((carry T ((((((L)))))-(k+1))))=1 ∧ ((carry R ((((((L)))))-(k+1))))=0) ∨
  ((((((((u))))) k))=7 ∧ ((T k))=14 ∧ ((R k))=9 ∧ ((Q k))=9 ∧ ((carry (((((u))))) ((((((L)))))-(k+1))))=0 ∧ ((carry T ((((((L)))))-(k+1))))=0 ∧ ((carry R ((((((L)))))-(k+1))))=0) ∨
  ((((((((u))))) k))=5 ∧ ((T k))=11 ∧ ((R k))=4 ∧ ((Q k))=10 ∧ ((carry (((((u))))) ((((((L)))))-(k+1))))=1 ∧ ((carry T ((((((L)))))-(k+1))))=1 ∧ ((carry R ((((((L)))))-(k+1))))=1) ∨
  ((((((((u))))) k))=6 ∧ ((T k))=12 ∧ ((R k))=5 ∧ ((Q k))=11 ∧ ((carry (((((u))))) ((((((L)))))-(k+1))))=0 ∧ ((carry T ((((((L)))))-(k+1))))=0 ∧ ((carry R ((((((L)))))-(k+1))))=0) ∨
  ((((((((u))))) k))=6 ∧ ((T k))=12 ∧ ((R k))=6 ∧ ((Q k))=14 ∧ ((carry (((((u))))) ((((((L)))))-(k+1))))=0 ∧ ((carry T ((((((L)))))-(k+1))))=1 ∧ ((carry R ((((((L)))))-(k+1))))=1)) ∧
  (((((e))))) k=((((((u))))) k-4)+9*carry (((((e))))) ((((((E)))))-k) ∧ carry (((((e))))) (k+1)=carry (((((e))))) ((((((E)))))-k) ∧
  carry (((((u))))) (k+1)=(((((u))))) k/10 ∧ carry T (k+1)=(T k+1)/10 ∧
  carry R (k+1)=(R k+1)/10) ∧ k≤((((selected)))) ∧ ((((selected))))-k<((((selected))))-j ∧
    ((k<((((selected)))) ∧ ((((u)))) k=7 ∧ T k=14 ∧ R k=9 ∧ Q k=9 ∧
        carry ((((u)))) (((((L))))-(k+1))=0 ∧ carry T (((((L))))-(k+1))=0 ∧ carry R (((((L))))-(k+1))=0 ∧
        carry ((((u)))) (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=1 ∧
        ((((e)))) k=3+9*carry ((((e)))) (((((E))))-k) ∧ carry ((((e)))) (k+1)=carry ((((e)))) (((((E))))-k)) ∨
     (k=((((selected)))) ∧ ((((((((u)))) k))=5 ∧ ((T k))=11 ∧ ((R k))=4 ∧ ((Q k))=10 ∧ ((carry ((((u)))) (((((L))))-(k+1))))=1 ∧ ((carry T (((((L))))-(k+1))))=1 ∧ ((carry R (((((L))))-(k+1))))=1) ∨
  (((((((u)))) k))=6 ∧ ((T k))=12 ∧ ((R k))=5 ∧ ((Q k))=11 ∧ ((carry ((((u)))) (((((L))))-(k+1))))=0 ∧ ((carry T (((((L))))-(k+1))))=0 ∧ ((carry R (((((L))))-(k+1))))=0) ∨
  (((((((u)))) k))=6 ∧ ((T k))=12 ∧ ((R k))=6 ∧ ((Q k))=14 ∧ ((carry ((((u)))) (((((L))))-(k+1))))=0 ∧ ((carry T (((((L))))-(k+1))))=1 ∧ ((carry R (((((L))))-(k+1))))=1)))))) ∧
  ((((i)))+3<(((selected))) → (((u))) ((((i)))+2)=7 →
    let k := (((i)))+3
    let ell := k+1
    (let ell := (k)+1
  let T := nextColumns ((((u)))) ((((L))))
  let R := nextColumns T ((((L))))
  let Q := nextColumns R ((((L))))
  ((((e)))) 0=10 ∧ ell<((((E)))) ∧ 2≤((((u)))) ell ∧
  ((((u)))) ell=4 ∧ T ell=9 ∧ R ell=9 ∧ Q ell=9 ∧
  carry ((((u)))) (((((L))))-(ell+1))=1 ∧ carry T (((((L))))-(ell+1))=0 ∧ carry R (((((L))))-(ell+1))=0 ∧
  carry ((((u)))) (ell+1)=0 ∧ carry T (ell+1)=1 ∧ carry R (ell+1)=1 ∧
  ((((e)))) (k)=3+9*carry ((((e)))) (((((E))))-(k)) ∧ carry ((((e)))) ell=carry ((((e)))) (((((E))))-(k)) ∧
  ((((e)))) ell=1+9*carry ((((e)))) (((((E))))-ell) ∧ carry ((((e)))) (ell+1)=carry ((((e)))) (((((E))))-ell)) ∧
    ell<(((selected))) ∧ (((selected)))-ell<(((selected)))-k)) ∧
  (((i))+3<((selected)) → ((u)) (((i))+2)=7 →
    (let ell := ((((i))+3))+1
  let T := nextColumns (((u))) (((L)))
  let R := nextColumns T (((L)))
  let Q := nextColumns R (((L)))
  (((e))) 0=10 ∧ ell<(((E))) ∧ 2≤(((u))) ell ∧
  (((u))) ell=4 ∧ T ell=9 ∧ R ell=9 ∧ Q ell=9 ∧
  carry (((u))) ((((L)))-(ell+1))=1 ∧ carry T ((((L)))-(ell+1))=0 ∧ carry R ((((L)))-(ell+1))=0 ∧
  carry (((u))) (ell+1)=0 ∧ carry T (ell+1)=1 ∧ carry R (ell+1)=1 ∧
  (((e))) ((((i))+3))=3+9*carry (((e))) ((((E)))-((((i))+3))) ∧ carry (((e))) ell=carry (((e))) ((((E)))-((((i))+3))) ∧
  (((e))) ell=1+9*carry (((e))) ((((E)))-ell) ∧ carry (((e))) (ell+1)=carry (((e))) ((((E)))-ell)) ∧
    (let ell := ((((i))+3))+1
  let m := ell+1
  let T := nextColumns (((u))) (((L)))
  m<(((E))) ∧ m≤(((selected))) ∧ (((selected)))-m<(((selected)))-ell ∧
  9≤(((u))) m ∧ (((u))) m≤11 ∧ (let T := nextColumns ((((u)))) ((((L))))
  let R := nextColumns T ((((L))))
  let Q := nextColumns R ((((L))))
  (((((u)))) (m)=9 ∧ T (m)=9 ∧ R (m)=9 ∧ Q (m)=9 ∧ carry ((((u)))) (((((L))))-((m)+1))=1 ∧ carry T (((((L))))-((m)+1))=0 ∧ carry R (((((L))))-((m)+1))=0 ∧ carry ((((u)))) ((m)+1)=0 ∧ carry T ((m)+1)=1 ∧ carry R ((m)+1)=1) ∨
  (((((u)))) (m)=10 ∧ T (m)=1 ∧ R (m)=4 ∧ Q (m)=9 ∧ carry ((((u)))) (((((L))))-((m)+1))=1 ∧ carry T (((((L))))-((m)+1))=1 ∧ carry R (((((L))))-((m)+1))=0 ∧ carry ((((u)))) ((m)+1)=1 ∧ carry T ((m)+1)=0 ∧ carry R ((m)+1)=0) ∨
  (((((u)))) (m)=10 ∧ T (m)=1 ∧ R (m)=4 ∧ Q (m)=10 ∧ carry ((((u)))) (((((L))))-((m)+1))=1 ∧ carry T (((((L))))-((m)+1))=1 ∧ carry R (((((L))))-((m)+1))=1 ∧ carry ((((u)))) ((m)+1)=1 ∧ carry T ((m)+1)=0 ∧ carry R ((m)+1)=0) ∨
  (((((u)))) (m)=11 ∧ T (m)=2 ∧ R (m)=5 ∧ Q (m)=11 ∧ carry ((((u)))) (((((L))))-((m)+1))=0 ∧ carry T (((((L))))-((m)+1))=0 ∧ carry R (((((L))))-((m)+1))=0 ∧ carry ((((u)))) ((m)+1)=1 ∧ carry T ((m)+1)=0 ∧ carry R ((m)+1)=0) ∨
  (((((u)))) (m)=11 ∧ T (m)=2 ∧ R (m)=6 ∧ Q (m)=14 ∧ carry ((((u)))) (((((L))))-((m)+1))=0 ∧ carry T (((((L))))-((m)+1))=1 ∧ carry R (((((L))))-((m)+1))=1 ∧ carry ((((u)))) ((m)+1)=1 ∧ carry T ((m)+1)=0 ∧ carry R ((m)+1)=0)) ∧
  (let Q := MirroredThirdRow ((((u)))) ((((L))))
  ((m)<((((selected)))) ∧ (((((u)))) (m)=9 ∨ ((((u)))) (m)=10)) ∨
  ((m)=((((selected)))) ∧
    ((((((u)))) (m)=10 ∧ Q (m)=10) ∨ (((((u)))) (m)=11 ∧ Q (m)=11) ∨ (((((u)))) (m)=11 ∧ Q (m)=14)))) ∧
  ((((u))) 1=7 → carry (((u))) 2=0 ∧ carry T 2=1) ∧
  ((((u))) m=9 → (let s := (m)+1
  let T := nextColumns ((((u)))) ((((L))))
  (let T := nextColumns (((((u))))) (((((L)))))
  let R := nextColumns T (((((L)))))
  let Q := nextColumns R (((((L)))))
  ((((((u))))) ((m))=9 ∧ T ((m))=9 ∧ R ((m))=9 ∧ Q ((m))=9 ∧ carry (((((u))))) ((((((L)))))-(((m))+1))=1 ∧ carry T ((((((L)))))-(((m))+1))=0 ∧ carry R ((((((L)))))-(((m))+1))=0 ∧ carry (((((u))))) (((m))+1)=0 ∧ carry T (((m))+1)=1 ∧ carry R (((m))+1)=1)) ∧ (m)<((((selected)))) ∧
  ((((e)))) (m)=8+9*carry ((((e)))) (((((E))))-(m)) ∧ carry ((((e)))) ((m)+1)=carry ((((e)))) (((((E))))-(m)) ∧
  ((((((e)))) (m)=8 ∧ carry ((((e)))) (((((E))))-(m))=0 ∧ carry ((((e)))) ((m)+1)=0) ∨
    (((((e)))) (m)=17 ∧ carry ((((e)))) (((((E))))-(m))=1 ∧ carry ((((e)))) ((m)+1)=1)) ∧
  s<((((E)))) ∧ s≤((((selected)))) ∧ ((((selected))))-s<((((selected))))-(m) ∧
  (carry T 2=1 → (let Q := nextColumns (nextColumns (nextColumns (((((u))))) (((((L)))))) (((((L)))))) (((((L)))))
  (((s))+1<((((((E)))))) ∧ ((((((u)))))) ((s))≠10 ∧ ((((((u)))))) ((s))≠12 ∧
  (((let T := nextColumns ((((((((u)))))))) ((((((((L))))))))
  let R := nextColumns T ((((((((L))))))))
  let Q := nextColumns R ((((((((L))))))))
  (((((((((u)))))))) ((((s))))=9 ∧ T ((((s))))=9 ∧ R ((((s))))=9 ∧ Q ((((s))))=9 ∧ carry ((((((((u)))))))) (((((((((L))))))))-(((((s))))+1))=1 ∧ carry T (((((((((L))))))))-(((((s))))+1))=0 ∧ carry R (((((((((L))))))))-(((((s))))+1))=0 ∧ carry ((((((((u)))))))) (((((s))))+1)=0 ∧ carry T (((((s))))+1)=1 ∧ carry R (((((s))))+1)=1)) ∧ (((s)))+1<(((((((E))))))) ∧ (((s)))+2<(((((((E))))))) ∧
  (((((((e))))))) (((s)))=1+9*carry (((((((e))))))) ((((((((E)))))))-(((s)))) ∧ carry (((((((e))))))) ((((s)))+1)=carry (((((((e))))))) ((((((((E)))))))-(((s)))) ∧
  (((((((((e))))))) (((s)))=1 ∧ carry (((((((e))))))) ((((((((E)))))))-(((s))))=0 ∧ carry (((((((e))))))) ((((s)))+1)=0) ∨
    ((((((((e))))))) (((s)))=10 ∧ carry (((((((e))))))) ((((((((E)))))))-(((s))))=1 ∧ carry (((((((e))))))) ((((s)))+1)=1))) ∨
    ((let T := nextColumns ((((((((u)))))))) ((((((((L))))))))
  let R := nextColumns T ((((((((L))))))))
  let Q := nextColumns R ((((((((L))))))))
  (((((((((u)))))))) ((((s))))=11 ∧ T ((((s))))=2 ∧ R ((((s))))=5 ∧ Q ((((s))))=11 ∧ carry ((((((((u)))))))) (((((((((L))))))))-(((((s))))+1))=0 ∧ carry T (((((((((L))))))))-(((((s))))+1))=0 ∧ carry R (((((((((L))))))))-(((((s))))+1))=0 ∧ carry ((((((((u)))))))) (((((s))))+1)=1 ∧ carry T (((((s))))+1)=0 ∧ carry R (((((s))))+1)=0) ∨
  (((((((((u)))))))) ((((s))))=11 ∧ T ((((s))))=2 ∧ R ((((s))))=6 ∧ Q ((((s))))=14 ∧ carry ((((((((u)))))))) (((((((((L))))))))-(((((s))))+1))=0 ∧ carry T (((((((((L))))))))-(((((s))))+1))=1 ∧ carry R (((((((((L))))))))-(((((s))))+1))=1 ∧ carry ((((((((u)))))))) (((((s))))+1)=1 ∧ carry T (((((s))))+1)=0 ∧ carry R (((((s))))+1)=0)) ∧
  (((((((e))))))) (((s)))=3+9*carry (((((((e))))))) ((((((((E)))))))-(((s)))) ∧ carry (((((((e))))))) ((((s)))+1)=carry (((((((e))))))) ((((((((E)))))))-(((s)))) ∧
  (((((((((e))))))) (((s)))=3 ∧ carry (((((((e))))))) ((((((((E)))))))-(((s))))=0 ∧ carry (((((((e))))))) ((((s)))+1)=0) ∨
    ((((((((e))))))) (((s)))=12 ∧ carry (((((((e))))))) ((((((((E)))))))-(((s))))=1 ∧ carry (((((((e))))))) ((((s)))+1)=1))) ∨
    (((((((u)))))) ((s))=14 ∧ (let T := nextColumns (((((((u))))))) (((((((L)))))))
  let R := nextColumns T (((((((L)))))))
  let Q := nextColumns R (((((((L)))))))
  (let T := nextColumns ((((((((u)))))))) ((((((((L))))))))
  let R := nextColumns T ((((((((L))))))))
  let Q := nextColumns R ((((((((L))))))))
  ((((s))))+1<((((((((E)))))))) ∧ ((((s))))+2<((((((((E)))))))) ∧ ((((((((u)))))))) ((((s))))=14 ∧ T ((((s))))=9 ∧ R ((((s))))=9 ∧ Q ((((s))))=9 ∧
  carry ((((((((u)))))))) (((((((((L))))))))-(((((s))))+1))=1 ∧ carry T (((((((((L))))))))-(((((s))))+1))=0 ∧ carry R (((((((((L))))))))-(((((s))))+1))=0 ∧
  carry ((((((((u)))))))) (((((s))))+1)=1 ∧ carry T (((((s))))+1)=1 ∧ carry R (((((s))))+1)=1 ∧
  ((((((((e)))))))) ((((s))))=6+9*carry ((((((((e)))))))) (((((((((E))))))))-((((s))))) ∧ carry ((((((((e)))))))) (((((s))))+1)=carry ((((((((e)))))))) (((((((((E))))))))-((((s))))) ∧
  ((((((((((e)))))))) ((((s))))=6 ∧ carry ((((((((e)))))))) (((((((((E))))))))-((((s)))))=0 ∧ carry ((((((((e)))))))) (((((s))))+1)=0) ∨
    (((((((((e)))))))) ((((s))))=15 ∧ carry ((((((((e)))))))) (((((((((E))))))))-((((s)))))=1 ∧ carry ((((((((e)))))))) (((((s))))+1)=1))) ∧
  ((Q ((((s)))+1)=9 ∨ Q ((((s)))+1)=10 ∨ Q ((((s)))+1)=11 ∨ Q ((((s)))+1)=14) →
    (let T := nextColumns ((((((((u)))))))) ((((((((L))))))))
  let R := nextColumns T ((((((((L))))))))
  let Q := nextColumns R ((((((((L))))))))
  ((((((((((((u)))))))) (((((s)))+1))))=10 ∧ ((T (((((s)))+1))))=1 ∧ ((R (((((s)))+1))))=4 ∧ ((Q (((((s)))+1))))=9 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry T (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry R (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry ((((((((u)))))))) ((((((s)))+1))+1)))=1 ∧ ((carry T ((((((s)))+1))+1)))=0 ∧ ((carry R ((((((s)))+1))+1)))=0) ∨
  (((((((((((u)))))))) (((((s)))+1))))=10 ∧ ((T (((((s)))+1))))=1 ∧ ((R (((((s)))+1))))=4 ∧ ((Q (((((s)))+1))))=10 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry T (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry R (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry ((((((((u)))))))) ((((((s)))+1))+1)))=1 ∧ ((carry T ((((((s)))+1))+1)))=0 ∧ ((carry R ((((((s)))+1))+1)))=0) ∨
  (((((((((((u)))))))) (((((s)))+1))))=10 ∧ ((T (((((s)))+1))))=2 ∧ ((R (((((s)))+1))))=5 ∧ ((Q (((((s)))+1))))=11 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry T (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry R (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry ((((((((u)))))))) ((((((s)))+1))+1)))=1 ∧ ((carry T ((((((s)))+1))+1)))=0 ∧ ((carry R ((((((s)))+1))+1)))=0) ∨
  (((((((((((u)))))))) (((((s)))+1))))=10 ∧ ((T (((((s)))+1))))=2 ∧ ((R (((((s)))+1))))=6 ∧ ((Q (((((s)))+1))))=14 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry T (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry R (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry ((((((((u)))))))) ((((((s)))+1))+1)))=1 ∧ ((carry T ((((((s)))+1))+1)))=0 ∧ ((carry R ((((((s)))+1))+1)))=0) ∨
  (((((((((((u)))))))) (((((s)))+1))))=11 ∧ ((T (((((s)))+1))))=4 ∧ ((R (((((s)))+1))))=9 ∧ ((Q (((((s)))+1))))=9 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry T (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry R (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry ((((((((u)))))))) ((((((s)))+1))+1)))=1 ∧ ((carry T ((((((s)))+1))+1)))=0 ∧ ((carry R ((((((s)))+1))+1)))=1) ∨
  (((((((((((u)))))))) (((((s)))+1))))=14 ∧ ((T (((((s)))+1))))=9 ∧ ((R (((((s)))+1))))=9 ∧ ((Q (((((s)))+1))))=9 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry T (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry R (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry ((((((((u)))))))) ((((((s)))+1))+1)))=1 ∧ ((carry T ((((((s)))+1))+1)))=1 ∧ ((carry R ((((((s)))+1))+1)))=1)) ∧
  (let beta := carry (((((((((e))))))))) ((((((((((E)))))))))-((((((s)))+1))))
  let ell := carry (((((((((e))))))))) (((((((s)))+1)))+1)
  ((((((((((u))))))))) ((((((s)))+1)))=10 ∧ (((((((((e))))))))) ((((((s)))+1)))=4+9*beta ∧ ell=beta ∧
    (((((((((((e))))))))) ((((((s)))+1)))=4 ∧ beta=0 ∧ ell=0) ∨ ((((((((((e))))))))) ((((((s)))+1)))=13 ∧ beta=1 ∧ ell=1))) ∨
  ((((((((((u))))))))) ((((((s)))+1)))=11 ∧ (((((((((e))))))))) ((((((s)))+1)))=5+9*beta ∧ ell=beta ∧
    (((((((((((e))))))))) ((((((s)))+1)))=5 ∧ beta=0 ∧ ell=0) ∨ ((((((((((e))))))))) ((((((s)))+1)))=14 ∧ beta=1 ∧ ell=1))) ∨
  ((((((((((u))))))))) ((((((s)))+1)))=14 ∧ (((((((((e))))))))) ((((((s)))+1)))=8+9*beta ∧ ell=beta ∧
    (((((((((((e))))))))) ((((((s)))+1)))=8 ∧ beta=0 ∧ ell=0) ∨ ((((((((((e))))))))) ((((((s)))+1)))=17 ∧ beta=1 ∧ ell=1))))) ∧
    ((((((((u))))))) ((((s)))+1)=14 → (let T := nextColumns ((((((((u)))))))) ((((((((L))))))))
  let R := nextColumns T ((((((((L))))))))
  let Q := nextColumns R ((((((((L))))))))
  (((((s)))+2))<((((((((E)))))))) ∧ ((((((((u)))))))) (((((s)))+2))=9 ∧ T (((((s)))+2))=9 ∧ R (((((s)))+2))=9 ∧ Q (((((s)))+2))=9 ∧
  carry ((((((((u)))))))) (((((s)))+2))=1 ∧ carry ((((((((u)))))))) (((((((((L))))))))-(((((s)))+2)))=0 ∧
  carry T (((((s)))+2))=1 ∧ carry T (((((((((L))))))))-(((((s)))+2)))=0 ∧
  carry R (((((s)))+2))=1 ∧ carry R (((((((((L))))))))-(((((s)))+2)))=0 ∧
  carry ((((((((u)))))))) (((((((((L))))))))-((((((s)))+2))+1))=0 ∧ carry T (((((((((L))))))))-((((((s)))+2))+1))=0 ∧ carry R (((((((((L))))))))-((((((s)))+2))+1))=0 ∧
  carry ((((((((u)))))))) ((((((s)))+2))+1)=1 ∧ carry T ((((((s)))+2))+1)=1 ∧ carry R ((((((s)))+2))+1)=1 ∧
  ((((((((e)))))))) (((((s)))+2))=1+9*carry ((((((((e)))))))) (((((((((E))))))))-(((((s)))+2))) ∧ carry ((((((((e)))))))) ((((((s)))+2))+1)=carry ((((((((e)))))))) (((((((((E))))))))-(((((s)))+2))) ∧
  ((((((((((e)))))))) (((((s)))+2))=1 ∧ carry ((((((((e)))))))) (((((((((E))))))))-(((((s)))+2)))=0 ∧ carry ((((((((e)))))))) ((((((s)))+2))+1)=0) ∨
    (((((((((e)))))))) (((((s)))+2))=10 ∧ carry ((((((((e)))))))) (((((((((E))))))))-(((((s)))+2)))=1 ∧ carry ((((((((e)))))))) ((((((s)))+2))+1)=1))))))))) ∧
  (((((selected)))))<(((((L))))) ∧ (Q (((((selected)))))=10 ∨ Q (((((selected)))))=11 ∨ Q (((((selected)))))=14) ∧
  (∀ j, (s)≤j → j<(((((selected))))) → Q j=9) ∧
  (((s)<(((((selected))))) ∧ ((((((u))))) (s)=9 ∨ (((((u))))) (s)=14)) ∨
    ((s)=(((((selected))))) ∧ (((((u))))) (s)=11 ∧ (Q (s)=11 ∨ Q (s)=14))))) ∧
  (((((u)))) 1=7 → (let Q := nextColumns (nextColumns (nextColumns (((((u))))) (((((L)))))) (((((L)))))) (((((L)))))
  (((s))+1<((((((E)))))) ∧ ((((((u)))))) ((s))≠10 ∧ ((((((u)))))) ((s))≠12 ∧
  (((let T := nextColumns ((((((((u)))))))) ((((((((L))))))))
  let R := nextColumns T ((((((((L))))))))
  let Q := nextColumns R ((((((((L))))))))
  (((((((((u)))))))) ((((s))))=9 ∧ T ((((s))))=9 ∧ R ((((s))))=9 ∧ Q ((((s))))=9 ∧ carry ((((((((u)))))))) (((((((((L))))))))-(((((s))))+1))=1 ∧ carry T (((((((((L))))))))-(((((s))))+1))=0 ∧ carry R (((((((((L))))))))-(((((s))))+1))=0 ∧ carry ((((((((u)))))))) (((((s))))+1)=0 ∧ carry T (((((s))))+1)=1 ∧ carry R (((((s))))+1)=1)) ∧ (((s)))+1<(((((((E))))))) ∧ (((s)))+2<(((((((E))))))) ∧
  (((((((e))))))) (((s)))=1+9*carry (((((((e))))))) ((((((((E)))))))-(((s)))) ∧ carry (((((((e))))))) ((((s)))+1)=carry (((((((e))))))) ((((((((E)))))))-(((s)))) ∧
  (((((((((e))))))) (((s)))=1 ∧ carry (((((((e))))))) ((((((((E)))))))-(((s))))=0 ∧ carry (((((((e))))))) ((((s)))+1)=0) ∨
    ((((((((e))))))) (((s)))=10 ∧ carry (((((((e))))))) ((((((((E)))))))-(((s))))=1 ∧ carry (((((((e))))))) ((((s)))+1)=1))) ∨
    ((let T := nextColumns ((((((((u)))))))) ((((((((L))))))))
  let R := nextColumns T ((((((((L))))))))
  let Q := nextColumns R ((((((((L))))))))
  (((((((((u)))))))) ((((s))))=11 ∧ T ((((s))))=2 ∧ R ((((s))))=5 ∧ Q ((((s))))=11 ∧ carry ((((((((u)))))))) (((((((((L))))))))-(((((s))))+1))=0 ∧ carry T (((((((((L))))))))-(((((s))))+1))=0 ∧ carry R (((((((((L))))))))-(((((s))))+1))=0 ∧ carry ((((((((u)))))))) (((((s))))+1)=1 ∧ carry T (((((s))))+1)=0 ∧ carry R (((((s))))+1)=0) ∨
  (((((((((u)))))))) ((((s))))=11 ∧ T ((((s))))=2 ∧ R ((((s))))=6 ∧ Q ((((s))))=14 ∧ carry ((((((((u)))))))) (((((((((L))))))))-(((((s))))+1))=0 ∧ carry T (((((((((L))))))))-(((((s))))+1))=1 ∧ carry R (((((((((L))))))))-(((((s))))+1))=1 ∧ carry ((((((((u)))))))) (((((s))))+1)=1 ∧ carry T (((((s))))+1)=0 ∧ carry R (((((s))))+1)=0)) ∧
  (((((((e))))))) (((s)))=3+9*carry (((((((e))))))) ((((((((E)))))))-(((s)))) ∧ carry (((((((e))))))) ((((s)))+1)=carry (((((((e))))))) ((((((((E)))))))-(((s)))) ∧
  (((((((((e))))))) (((s)))=3 ∧ carry (((((((e))))))) ((((((((E)))))))-(((s))))=0 ∧ carry (((((((e))))))) ((((s)))+1)=0) ∨
    ((((((((e))))))) (((s)))=12 ∧ carry (((((((e))))))) ((((((((E)))))))-(((s))))=1 ∧ carry (((((((e))))))) ((((s)))+1)=1))) ∨
    (((((((u)))))) ((s))=14 ∧ (let T := nextColumns (((((((u))))))) (((((((L)))))))
  let R := nextColumns T (((((((L)))))))
  let Q := nextColumns R (((((((L)))))))
  (let T := nextColumns ((((((((u)))))))) ((((((((L))))))))
  let R := nextColumns T ((((((((L))))))))
  let Q := nextColumns R ((((((((L))))))))
  ((((s))))+1<((((((((E)))))))) ∧ ((((s))))+2<((((((((E)))))))) ∧ ((((((((u)))))))) ((((s))))=14 ∧ T ((((s))))=9 ∧ R ((((s))))=9 ∧ Q ((((s))))=9 ∧
  carry ((((((((u)))))))) (((((((((L))))))))-(((((s))))+1))=1 ∧ carry T (((((((((L))))))))-(((((s))))+1))=0 ∧ carry R (((((((((L))))))))-(((((s))))+1))=0 ∧
  carry ((((((((u)))))))) (((((s))))+1)=1 ∧ carry T (((((s))))+1)=1 ∧ carry R (((((s))))+1)=1 ∧
  ((((((((e)))))))) ((((s))))=6+9*carry ((((((((e)))))))) (((((((((E))))))))-((((s))))) ∧ carry ((((((((e)))))))) (((((s))))+1)=carry ((((((((e)))))))) (((((((((E))))))))-((((s))))) ∧
  ((((((((((e)))))))) ((((s))))=6 ∧ carry ((((((((e)))))))) (((((((((E))))))))-((((s)))))=0 ∧ carry ((((((((e)))))))) (((((s))))+1)=0) ∨
    (((((((((e)))))))) ((((s))))=15 ∧ carry ((((((((e)))))))) (((((((((E))))))))-((((s)))))=1 ∧ carry ((((((((e)))))))) (((((s))))+1)=1))) ∧
  ((Q ((((s)))+1)=9 ∨ Q ((((s)))+1)=10 ∨ Q ((((s)))+1)=11 ∨ Q ((((s)))+1)=14) →
    (let T := nextColumns ((((((((u)))))))) ((((((((L))))))))
  let R := nextColumns T ((((((((L))))))))
  let Q := nextColumns R ((((((((L))))))))
  ((((((((((((u)))))))) (((((s)))+1))))=10 ∧ ((T (((((s)))+1))))=1 ∧ ((R (((((s)))+1))))=4 ∧ ((Q (((((s)))+1))))=9 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry T (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry R (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry ((((((((u)))))))) ((((((s)))+1))+1)))=1 ∧ ((carry T ((((((s)))+1))+1)))=0 ∧ ((carry R ((((((s)))+1))+1)))=0) ∨
  (((((((((((u)))))))) (((((s)))+1))))=10 ∧ ((T (((((s)))+1))))=1 ∧ ((R (((((s)))+1))))=4 ∧ ((Q (((((s)))+1))))=10 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry T (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry R (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry ((((((((u)))))))) ((((((s)))+1))+1)))=1 ∧ ((carry T ((((((s)))+1))+1)))=0 ∧ ((carry R ((((((s)))+1))+1)))=0) ∨
  (((((((((((u)))))))) (((((s)))+1))))=10 ∧ ((T (((((s)))+1))))=2 ∧ ((R (((((s)))+1))))=5 ∧ ((Q (((((s)))+1))))=11 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry T (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry R (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry ((((((((u)))))))) ((((((s)))+1))+1)))=1 ∧ ((carry T ((((((s)))+1))+1)))=0 ∧ ((carry R ((((((s)))+1))+1)))=0) ∨
  (((((((((((u)))))))) (((((s)))+1))))=10 ∧ ((T (((((s)))+1))))=2 ∧ ((R (((((s)))+1))))=6 ∧ ((Q (((((s)))+1))))=14 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry T (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry R (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry ((((((((u)))))))) ((((((s)))+1))+1)))=1 ∧ ((carry T ((((((s)))+1))+1)))=0 ∧ ((carry R ((((((s)))+1))+1)))=0) ∨
  (((((((((((u)))))))) (((((s)))+1))))=11 ∧ ((T (((((s)))+1))))=4 ∧ ((R (((((s)))+1))))=9 ∧ ((Q (((((s)))+1))))=9 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-((((((s)))+1))+1))))=1 ∧ ((carry T (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry R (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry ((((((((u)))))))) ((((((s)))+1))+1)))=1 ∧ ((carry T ((((((s)))+1))+1)))=0 ∧ ((carry R ((((((s)))+1))+1)))=1) ∨
  (((((((((((u)))))))) (((((s)))+1))))=14 ∧ ((T (((((s)))+1))))=9 ∧ ((R (((((s)))+1))))=9 ∧ ((Q (((((s)))+1))))=9 ∧ ((carry ((((((((u)))))))) (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry T (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry R (((((((((L))))))))-((((((s)))+1))+1))))=0 ∧ ((carry ((((((((u)))))))) ((((((s)))+1))+1)))=1 ∧ ((carry T ((((((s)))+1))+1)))=1 ∧ ((carry R ((((((s)))+1))+1)))=1)) ∧
  (let beta := carry (((((((((e))))))))) ((((((((((E)))))))))-((((((s)))+1))))
  let ell := carry (((((((((e))))))))) (((((((s)))+1)))+1)
  ((((((((((u))))))))) ((((((s)))+1)))=10 ∧ (((((((((e))))))))) ((((((s)))+1)))=4+9*beta ∧ ell=beta ∧
    (((((((((((e))))))))) ((((((s)))+1)))=4 ∧ beta=0 ∧ ell=0) ∨ ((((((((((e))))))))) ((((((s)))+1)))=13 ∧ beta=1 ∧ ell=1))) ∨
  ((((((((((u))))))))) ((((((s)))+1)))=11 ∧ (((((((((e))))))))) ((((((s)))+1)))=5+9*beta ∧ ell=beta ∧
    (((((((((((e))))))))) ((((((s)))+1)))=5 ∧ beta=0 ∧ ell=0) ∨ ((((((((((e))))))))) ((((((s)))+1)))=14 ∧ beta=1 ∧ ell=1))) ∨
  ((((((((((u))))))))) ((((((s)))+1)))=14 ∧ (((((((((e))))))))) ((((((s)))+1)))=8+9*beta ∧ ell=beta ∧
    (((((((((((e))))))))) ((((((s)))+1)))=8 ∧ beta=0 ∧ ell=0) ∨ ((((((((((e))))))))) ((((((s)))+1)))=17 ∧ beta=1 ∧ ell=1))))) ∧
    ((((((((u))))))) ((((s)))+1)=14 → (let T := nextColumns ((((((((u)))))))) ((((((((L))))))))
  let R := nextColumns T ((((((((L))))))))
  let Q := nextColumns R ((((((((L))))))))
  (((((s)))+2))<((((((((E)))))))) ∧ ((((((((u)))))))) (((((s)))+2))=9 ∧ T (((((s)))+2))=9 ∧ R (((((s)))+2))=9 ∧ Q (((((s)))+2))=9 ∧
  carry ((((((((u)))))))) (((((s)))+2))=1 ∧ carry ((((((((u)))))))) (((((((((L))))))))-(((((s)))+2)))=0 ∧
  carry T (((((s)))+2))=1 ∧ carry T (((((((((L))))))))-(((((s)))+2)))=0 ∧
  carry R (((((s)))+2))=1 ∧ carry R (((((((((L))))))))-(((((s)))+2)))=0 ∧
  carry ((((((((u)))))))) (((((((((L))))))))-((((((s)))+2))+1))=0 ∧ carry T (((((((((L))))))))-((((((s)))+2))+1))=0 ∧ carry R (((((((((L))))))))-((((((s)))+2))+1))=0 ∧
  carry ((((((((u)))))))) ((((((s)))+2))+1)=1 ∧ carry T ((((((s)))+2))+1)=1 ∧ carry R ((((((s)))+2))+1)=1 ∧
  ((((((((e)))))))) (((((s)))+2))=1+9*carry ((((((((e)))))))) (((((((((E))))))))-(((((s)))+2))) ∧ carry ((((((((e)))))))) ((((((s)))+2))+1)=carry ((((((((e)))))))) (((((((((E))))))))-(((((s)))+2))) ∧
  ((((((((((e)))))))) (((((s)))+2))=1 ∧ carry ((((((((e)))))))) (((((((((E))))))))-(((((s)))+2)))=0 ∧ carry ((((((((e)))))))) ((((((s)))+2))+1)=0) ∨
    (((((((((e)))))))) (((((s)))+2))=10 ∧ carry ((((((((e)))))))) (((((((((E))))))))-(((((s)))+2)))=1 ∧ carry ((((((((e)))))))) ((((((s)))+2))+1)=1))))))))) ∧
  (((((selected)))))<(((((L))))) ∧ (Q (((((selected)))))=10 ∨ Q (((((selected)))))=11 ∨ Q (((((selected)))))=14) ∧
  (∀ j, (s)≤j → j<(((((selected))))) → Q j=9) ∧
  (((s)<(((((selected))))) ∧ ((((((u))))) (s)=9 ∨ (((((u))))) (s)=14)) ∨
    ((s)=(((((selected))))) ∧ (((((u))))) (s)=11 ∧ (Q (s)=11 ∨ Q (s)=14))))))) ∧
  ((((u))) m=10 → (let s := (m)+1
  let Q := MirroredThirdRow ((((u)))) ((((L))))
  ((((e)))) (m)=9+9*carry ((((e)))) (((((E))))-(m)) ∧ carry ((((e)))) ((m)+1)=carry ((((e)))) (((((E))))-(m)) ∧
  ((((((e)))) (m)=9 ∧ carry ((((e)))) (((((E))))-(m))=0 ∧ carry ((((e)))) ((m)+1)=0) ∨
    (((((e)))) (m)=18 ∧ carry ((((e)))) (((((E))))-(m))=1 ∧ carry ((((e)))) ((m)+1)=1)) ∧
  (((m)=((((selected)))) ∧ Q (m)=10) ∨
    ((m)<((((selected)))) ∧ (let T := nextColumns (((((u))))) (((((L)))))
  let R := nextColumns T (((((L)))))
  let Q := nextColumns R (((((L)))))
  ((((((u))))) ((m))=10 ∧ T ((m))=1 ∧ R ((m))=4 ∧ Q ((m))=9 ∧ carry (((((u))))) ((((((L)))))-(((m))+1))=1 ∧ carry T ((((((L)))))-(((m))+1))=1 ∧ carry R ((((((L)))))-(((m))+1))=0 ∧ carry (((((u))))) (((m))+1)=1 ∧ carry T (((m))+1)=0 ∧ carry R (((m))+1)=0)) ∧ s<((((E)))) ∧ s≤((((selected)))) ∧
      ((((selected))))-s<((((selected))))-(m) ∧
      ((s=((((selected)))) ∧ (Q s=10 ∨ Q s=11 ∨ Q s=14)) ∨
        (s<((((selected)))) ∧ (let T := nextColumns (((((u))))) (((((L)))))
  let R := nextColumns T (((((L)))))
  let Q := nextColumns R (((((L)))))
  (s)<(((((E))))) ∧ (((((u))))) (s)=15 ∧ T (s)=12 ∧ R (s)=4 ∧ Q (s)=9 ∧
  carry (((((u))))) ((((((L)))))-((s)+1))=1 ∧ carry T ((((((L)))))-((s)+1))=0 ∧ carry R ((((((L)))))-((s)+1))=1 ∧
  carry (((((u))))) ((s)+1)=1 ∧ carry T ((s)+1)=1 ∧ carry R ((s)+1)=0 ∧
  (((((e))))) (s)=6+9*carry (((((e))))) ((((((E)))))-(s)) ∧ carry (((((e))))) ((s)+1)=carry (((((e))))) ((((((E)))))-(s)) ∧
  (((((((e))))) (s)=6 ∧ carry (((((e))))) ((((((E)))))-(s))=0 ∧ carry (((((e))))) ((s)+1)=0) ∨
    ((((((e))))) (s)=15 ∧ carry (((((e))))) ((((((E)))))-(s))=1 ∧ carry (((((e))))) ((s)+1)=1)) ∧
  (s)+1≤(((((selected))))) ∧
  (((s)+1=(((((E))))) ∧ carry (((((u))))) 2=1) ∨ (s)+1<(((((E)))))) ∧
  (s)+1<(((((E))))) ∧
  (carry T 2=1 → (s)+2<(((((E)))))) ∧
  ((((((u))))) 1=7 → carry (((((u))))) 2=0 ∧ carry T 2=1 ∧ (s)+2<(((((E)))))))))))))))) ∧
  ((i)+3<(selected) → (u) ((i)+2)=7 → (u) ((i)+5)=10 → (i)+6<(selected) →
    (let T := nextColumns ((u)) ((L))
  let R := nextColumns T ((L))
  let Q := nextColumns R ((L))
  (((i)+6))<((E)) ∧ ((u)) (((i)+6))=15 ∧ T (((i)+6))=12 ∧ R (((i)+6))=4 ∧ Q (((i)+6))=9 ∧
  carry ((u)) (((L))-((((i)+6))+1))=1 ∧ carry T (((L))-((((i)+6))+1))=0 ∧ carry R (((L))-((((i)+6))+1))=1 ∧
  carry ((u)) ((((i)+6))+1)=1 ∧ carry T ((((i)+6))+1)=1 ∧ carry R ((((i)+6))+1)=0 ∧
  ((e)) (((i)+6))=6+9*carry ((e)) (((E))-(((i)+6))) ∧ carry ((e)) ((((i)+6))+1)=carry ((e)) (((E))-(((i)+6))) ∧
  ((((e)) (((i)+6))=6 ∧ carry ((e)) (((E))-(((i)+6)))=0 ∧ carry ((e)) ((((i)+6))+1)=0) ∨
    (((e)) (((i)+6))=15 ∧ carry ((e)) (((E))-(((i)+6)))=1 ∧ carry ((e)) ((((i)+6))+1)=1)) ∧
  (((i)+6))+1≤((selected)) ∧
  (((((i)+6))+1=((E)) ∧ carry ((u)) 2=1) ∨ (((i)+6))+1<((E))) ∧
  (((i)+6))+1<((E)) ∧
  (carry T 2=1 → (((i)+6))+2<((E))) ∧
  (((u)) 1=7 → carry ((u)) 2=0 ∧ carry T 2=1 ∧ (((i)+6))+2<((E)))) ∧
    (carry (nextColumns (u) (L)) 2=1 →
      (let q := (((i)+6))+1
  let Q := MirroredThirdRow ((u)) ((L))
  ((selected))<((L)) ∧ (Q ((selected))=10 ∨ Q ((selected))=11 ∨ Q ((selected))=14) ∧
  (∀ j, ((start))≤j → j<((selected)) → Q j=9) ∧
  q<((E)) ∧ q+1<((E)) ∧ q≤((selected)) ∧ ((selected))-q<((selected))-(((i)+6)) ∧
  (let q := ((((i)+6)))+1
  let T := nextColumns (((u))) (((L)))
  let R := nextColumns T (((L)))
  let Q := nextColumns R (((L)))
  (((e))) ((((i)+6)))=6+9*carry (((e))) ((((E)))-((((i)+6)))) ∧ carry (((e))) q=carry (((e))) ((((E)))-((((i)+6)))) ∧
  (((((e))) ((((i)+6)))=6 ∧ carry (((e))) ((((E)))-((((i)+6))))=0 ∧ carry (((e))) q=0) ∨
    ((((e))) ((((i)+6)))=15 ∧ carry (((e))) ((((E)))-((((i)+6))))=1 ∧ carry (((e))) q=1)) ∧
  (((((((u))) q))=11 ∧ ((T q))=4 ∧ ((R q))=9 ∧ ((Q q))=9 ∧ ((carry (((u))) ((((L)))-(q+1))))=1 ∧ ((carry T ((((L)))-(q+1))))=0 ∧ ((carry R ((((L)))-(q+1))))=1 ∧ ((carry (((u))) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=0) ∨
  ((((((u))) q))=12 ∧ ((T q))=6 ∧ ((R q))=14 ∧ ((Q q))=9 ∧ ((carry (((u))) ((((L)))-(q+1))))=1 ∧ ((carry T ((((L)))-(q+1))))=1 ∧ ((carry R ((((L)))-(q+1))))=1 ∧ ((carry (((u))) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=1) ∨
  ((((((u))) q))=13 ∧ ((T q))=7 ∧ ((R q))=15 ∧ ((Q q))=10 ∧ ((carry (((u))) ((((L)))-(q+1))))=0 ∧ ((carry T ((((L)))-(q+1))))=0 ∧ ((carry R ((((L)))-(q+1))))=0 ∧ ((carry (((u))) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=1) ∨
  ((((((u))) q))=13 ∧ ((T q))=7 ∧ ((R q))=15 ∧ ((Q q))=11 ∧ ((carry (((u))) ((((L)))-(q+1))))=0 ∧ ((carry T ((((L)))-(q+1))))=0 ∧ ((carry R ((((L)))-(q+1))))=1 ∧ ((carry (((u))) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=1) ∨
  ((((((u))) q))=13 ∧ ((T q))=8 ∧ ((R q))=17 ∧ ((Q q))=14 ∧ ((carry (((u))) ((((L)))-(q+1))))=1 ∧ ((carry T ((((L)))-(q+1))))=0 ∧ ((carry R ((((L)))-(q+1))))=0 ∧ ((carry (((u))) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=1) ∨
  ((((((u))) q))=14 ∧ ((T q))=9 ∧ ((R q))=9 ∧ ((Q q))=9 ∧ ((carry (((u))) ((((L)))-(q+1))))=0 ∧ ((carry T ((((L)))-(q+1))))=0 ∧ ((carry R ((((L)))-(q+1))))=1 ∧ ((carry (((u))) (q+1)))=1 ∧ ((carry T (q+1)))=1 ∧ ((carry R (q+1)))=0)) ∧
  ((((((u)))) (q)=11 ∧ ((((e)))) (q)=5+9*carry ((((e)))) (((((E))))-(q)) ∧ carry ((((e)))) ((q)+1)=carry ((((e)))) (((((E))))-(q)) ∧
    ((((((e)))) (q)=5 ∧ carry ((((e)))) (((((E))))-(q))=0 ∧ carry ((((e)))) ((q)+1)=0) ∨
      (((((e)))) (q)=14 ∧ carry ((((e)))) (((((E))))-(q))=1 ∧ carry ((((e)))) ((q)+1)=1))) ∨
  (((((u)))) (q)=12 ∧ ((((e)))) (q)=6+9*carry ((((e)))) (((((E))))-(q)) ∧ carry ((((e)))) ((q)+1)=carry ((((e)))) (((((E))))-(q)) ∧
    ((((((e)))) (q)=6 ∧ carry ((((e)))) (((((E))))-(q))=0 ∧ carry ((((e)))) ((q)+1)=0) ∨
      (((((e)))) (q)=15 ∧ carry ((((e)))) (((((E))))-(q))=1 ∧ carry ((((e)))) ((q)+1)=1))) ∨
  (((((u)))) (q)=13 ∧ ((((e)))) (q)=7+9*carry ((((e)))) (((((E))))-(q)) ∧ carry ((((e)))) ((q)+1)=carry ((((e)))) (((((E))))-(q)) ∧
    ((((((e)))) (q)=7 ∧ carry ((((e)))) (((((E))))-(q))=0 ∧ carry ((((e)))) ((q)+1)=0) ∨
      (((((e)))) (q)=16 ∧ carry ((((e)))) (((((E))))-(q))=1 ∧ carry ((((e)))) ((q)+1)=1))) ∨
  (((((u)))) (q)=14 ∧ ((((e)))) (q)=8+9*carry ((((e)))) (((((E))))-(q)) ∧ carry ((((e)))) ((q)+1)=carry ((((e)))) (((((E))))-(q)) ∧
    ((((((e)))) (q)=8 ∧ carry ((((e)))) (((((E))))-(q))=0 ∧ carry ((((e)))) ((q)+1)=0) ∨
      (((((e)))) (q)=17 ∧ carry ((((e)))) (((((E))))-(q))=1 ∧ carry ((((e)))) ((q)+1)=1))))) ∧ ((u)) q≠12 ∧
  ((q<((selected)) ∧ (((u)) q=11 ∨ ((u)) q=14)) ∨ (q=((selected)) ∧ ((u)) q=13)))) ∧
    ((u) 1=7 → (let q := (((i)+6))+1
  let Q := MirroredThirdRow ((u)) ((L))
  ((selected))<((L)) ∧ (Q ((selected))=10 ∨ Q ((selected))=11 ∨ Q ((selected))=14) ∧
  (∀ j, ((start))≤j → j<((selected)) → Q j=9) ∧
  q<((E)) ∧ q+1<((E)) ∧ q≤((selected)) ∧ ((selected))-q<((selected))-(((i)+6)) ∧
  (let q := ((((i)+6)))+1
  let T := nextColumns (((u))) (((L)))
  let R := nextColumns T (((L)))
  let Q := nextColumns R (((L)))
  (((e))) ((((i)+6)))=6+9*carry (((e))) ((((E)))-((((i)+6)))) ∧ carry (((e))) q=carry (((e))) ((((E)))-((((i)+6)))) ∧
  (((((e))) ((((i)+6)))=6 ∧ carry (((e))) ((((E)))-((((i)+6))))=0 ∧ carry (((e))) q=0) ∨
    ((((e))) ((((i)+6)))=15 ∧ carry (((e))) ((((E)))-((((i)+6))))=1 ∧ carry (((e))) q=1)) ∧
  (((((((u))) q))=11 ∧ ((T q))=4 ∧ ((R q))=9 ∧ ((Q q))=9 ∧ ((carry (((u))) ((((L)))-(q+1))))=1 ∧ ((carry T ((((L)))-(q+1))))=0 ∧ ((carry R ((((L)))-(q+1))))=1 ∧ ((carry (((u))) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=0) ∨
  ((((((u))) q))=12 ∧ ((T q))=6 ∧ ((R q))=14 ∧ ((Q q))=9 ∧ ((carry (((u))) ((((L)))-(q+1))))=1 ∧ ((carry T ((((L)))-(q+1))))=1 ∧ ((carry R ((((L)))-(q+1))))=1 ∧ ((carry (((u))) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=1) ∨
  ((((((u))) q))=13 ∧ ((T q))=7 ∧ ((R q))=15 ∧ ((Q q))=10 ∧ ((carry (((u))) ((((L)))-(q+1))))=0 ∧ ((carry T ((((L)))-(q+1))))=0 ∧ ((carry R ((((L)))-(q+1))))=0 ∧ ((carry (((u))) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=1) ∨
  ((((((u))) q))=13 ∧ ((T q))=7 ∧ ((R q))=15 ∧ ((Q q))=11 ∧ ((carry (((u))) ((((L)))-(q+1))))=0 ∧ ((carry T ((((L)))-(q+1))))=0 ∧ ((carry R ((((L)))-(q+1))))=1 ∧ ((carry (((u))) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=1) ∨
  ((((((u))) q))=13 ∧ ((T q))=8 ∧ ((R q))=17 ∧ ((Q q))=14 ∧ ((carry (((u))) ((((L)))-(q+1))))=1 ∧ ((carry T ((((L)))-(q+1))))=0 ∧ ((carry R ((((L)))-(q+1))))=0 ∧ ((carry (((u))) (q+1)))=1 ∧ ((carry T (q+1)))=0 ∧ ((carry R (q+1)))=1) ∨
  ((((((u))) q))=14 ∧ ((T q))=9 ∧ ((R q))=9 ∧ ((Q q))=9 ∧ ((carry (((u))) ((((L)))-(q+1))))=0 ∧ ((carry T ((((L)))-(q+1))))=0 ∧ ((carry R ((((L)))-(q+1))))=1 ∧ ((carry (((u))) (q+1)))=1 ∧ ((carry T (q+1)))=1 ∧ ((carry R (q+1)))=0)) ∧
  ((((((u)))) (q)=11 ∧ ((((e)))) (q)=5+9*carry ((((e)))) (((((E))))-(q)) ∧ carry ((((e)))) ((q)+1)=carry ((((e)))) (((((E))))-(q)) ∧
    ((((((e)))) (q)=5 ∧ carry ((((e)))) (((((E))))-(q))=0 ∧ carry ((((e)))) ((q)+1)=0) ∨
      (((((e)))) (q)=14 ∧ carry ((((e)))) (((((E))))-(q))=1 ∧ carry ((((e)))) ((q)+1)=1))) ∨
  (((((u)))) (q)=12 ∧ ((((e)))) (q)=6+9*carry ((((e)))) (((((E))))-(q)) ∧ carry ((((e)))) ((q)+1)=carry ((((e)))) (((((E))))-(q)) ∧
    ((((((e)))) (q)=6 ∧ carry ((((e)))) (((((E))))-(q))=0 ∧ carry ((((e)))) ((q)+1)=0) ∨
      (((((e)))) (q)=15 ∧ carry ((((e)))) (((((E))))-(q))=1 ∧ carry ((((e)))) ((q)+1)=1))) ∨
  (((((u)))) (q)=13 ∧ ((((e)))) (q)=7+9*carry ((((e)))) (((((E))))-(q)) ∧ carry ((((e)))) ((q)+1)=carry ((((e)))) (((((E))))-(q)) ∧
    ((((((e)))) (q)=7 ∧ carry ((((e)))) (((((E))))-(q))=0 ∧ carry ((((e)))) ((q)+1)=0) ∨
      (((((e)))) (q)=16 ∧ carry ((((e)))) (((((E))))-(q))=1 ∧ carry ((((e)))) ((q)+1)=1))) ∨
  (((((u)))) (q)=14 ∧ ((((e)))) (q)=8+9*carry ((((e)))) (((((E))))-(q)) ∧ carry ((((e)))) ((q)+1)=carry ((((e)))) (((((E))))-(q)) ∧
    ((((((e)))) (q)=8 ∧ carry ((((e)))) (((((E))))-(q))=0 ∧ carry ((((e)))) ((q)+1)=0) ∨
      (((((e)))) (q)=17 ∧ carry ((((e)))) (((((E))))-(q))=1 ∧ carry ((((e)))) ((q)+1)=1))))) ∧ ((u)) q≠12 ∧
  ((q<((selected)) ∧ (((u)) q=11 ∨ ((u)) q=14)) ∨ (q=((selected)) ∧ ((u)) q=13)))))) := by
  simpa only [SevenFifteenFollowingSelectedProgress,SevenNineTenSelectedProgress,SevenFourReturnSelectedProgress,SevenSelectedProgress,ThreeFourNineSelectedProgress,ThreeSelectedProgress,EightSelectedProgress,EightAncestor,BoundaryRows,CurrentSelectedRows,EightDepartureProfile,DepartureRows,DepartureSelectedRows,ThreeAdvanceProfile,ThreeNextRows,ThreeStrictRows,ThreeExitRows,OneTenOneOneZeroNineProfile,SevenAdvanceProfile,SevenNextRows,SevenExitRows,SevenFourReturnProfile,SevenNineTenLinks,SevenFourNextRows,SevenFourNextPosition,SevenNineBranch,SevenFourNinePoint,SevenKnownNineContinuation,CompleteZeroOneOneBoundary,CompleteZeroOneOneNine,ZeroOneOneNineRow,CompleteZeroOneOneEleven,ZeroOneOneElevenRows,EightSeventeenFourteenFollowingProfile,EightSeventeenFourteenSeed,OneOneOneIncomingProfile,OneOneOneRows,OneOneOneIncomingCases,OneOneOneNineReturn,SevenTenBranch,SevenFourStrictTenPoint,SevenStrictFifteenProfile,SevenFifteenFollowingProfile,MirroredFourteenFollowingProfile,MirroredOneLowRows,MirroredOneLowIncoming] using (P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing.selected_eight_three_seven_fifteen_following e u E L start i selected he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst hStart hBetween hSelectedL hExit hPrefix)

#print axioms P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing.physical_one_low_twelve_impossible
#print axioms P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing.physical_seven_fifteen_following
#print axioms P196.Direct196Nongrowth.OneLowTwoBackSevenFifteenFollowing.selected_eight_three_seven_fifteen_following
