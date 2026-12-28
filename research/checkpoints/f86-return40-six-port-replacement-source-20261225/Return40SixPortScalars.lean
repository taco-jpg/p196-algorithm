import Lean.Elab.Tactic.Omega

namespace P196.Research.Return40SixPortScalars
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

-- New source-only replacement. The former 4647-byte local draft is unrecovered.
-- The two reused proof bodies below remain uncompiled pending scalar source.
private theorem low_middle_large_forces_sixteen_or_seventeen (u t r q a b c : Nat)
    (hu : 5≤u) (hc : c≤1) (uh : (u+a)/10=0) (th : (t+b)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : q=16 ∨ q=17 := by
  have us : u+a<10 := by clear et er eq th; omega
  have ts : t+b<10 := by clear et er eq uh; omega
  have u9 : u=9 := by
    by_cases small : u≤8
    · have up : u+1<10 := by omega
      rw [Nat.mod_eq_of_lt up,Nat.mod_eq_of_lt us] at et
      clear uh th er eq
      omega
    · clear et er eq uh th
      omega
  have a0 : a=0 := by clear et er eq uh th; omega
  have t9 : t=9 := by simpa only [u9,a0,Nat.reduceAdd,Nat.reduceMod] using et
  have b0 : b=0 := by clear et er eq uh th; omega
  have r18 : r=18 := by simpa only [t9,b0,Nat.reduceAdd,Nat.reduceMod] using er
  have cm : (18+c)%10=8+c := by omega
  rw [r18,cm] at eq
  simp only [Nat.reduceMod] at eq
  clear et er uh th
  omega

theorem incoming_two_eleven (z p low back delta u : Nat)
    (hz : z ≤ 18) (hp : p = 2 ∨ p = 11)
    (hb : back ≤ 1) (hd : delta ≤ 1)
    (hl : low = p / 10)
    (eh : back = (z + delta) / 10)
    (hu : u = 10 ∨ u = 11)
    (e : u = (z + low) % 10 + (p + back) % 10) :
    (u = 10 ∧ (z = 8 ∨ z = 17)) ∨
    (u = 11 ∧ ((p = 2 ∧ z = 9 ∧ low = 0 ∧ back = 0) ∨ z = 18)) := by
  have bits : back = 0 ∨ back = 1 := by omega
  rcases hp with rfl | rfl
  · simp only [Nat.reduceDiv] at hl
    subst low
    rcases bits with rfl | rfl
    · have zs : z < 10 := by omega
      simp only [Nat.add_zero, Nat.mod_eq_of_lt zs, Nat.reduceMod] at e
      omega
    · have z9 : 9 ≤ z := by omega
      by_cases he : z = 9
      · subst z
        simp only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at e
        omega
      · have z10 : 10 ≤ z := by omega
        have zm : z % 10 = z - 10 := by
          rw [Nat.mod_eq_sub_mod z10]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod, zm] at e
        omega
  · simp only [Nat.reduceDiv] at hl
    subst low
    rcases bits with rfl | rfl
    · have zs : z ≤ 9 := by omega
      by_cases he : z = 9
      · subst z
        simp only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod] at e
        omega
      · have zp : z + 1 < 10 := by omega
        simp only [Nat.add_zero, Nat.mod_eq_of_lt zp, Nat.reduceMod] at e
        omega
    · have zp : 10 ≤ z + 1 := by omega
      have zm : (z + 1) % 10 = z + 1 - 10 := by
        rw [Nat.mod_eq_sub_mod zp]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [Nat.reduceAdd, Nat.reduceMod, zm] at e
      omega

theorem triple_000_small (u t r a b c : Nat)
    (uh : (u+a)/10=0) (th : (t+b)/10=0) (rh : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10) : u≤1 := by
  have us : u+a<10 := by clear et er th rh; omega
  have ts : t+b<10 := by clear et er uh rh; omega
  have rs : r<10 := by clear et er uh th; omega
  have tsmall : t<10 := by omega
  rw [Nat.mod_eq_of_lt tsmall,Nat.mod_eq_of_lt ts] at er
  have t4 : t≤4 := by clear et uh th rh; omega
  have une : u≠9 := by
    intro he
    have a0 : a=0 := by clear et er uh th rh; omega
    have t9 : t=9 := by simpa only [he,a0,Nat.reduceAdd,Nat.reduceMod] using et
    omega
  have up : u+1<10 := by clear et er uh th rh; omega
  rw [Nat.mod_eq_of_lt up,Nat.mod_eq_of_lt us] at et
  clear uh th rh er
  omega

theorem low_ut_future_support_bound (u t r q a b c : Nat)
    (hc : c ≤ 1)
    (uh : (u + a) / 10 = 0) (th : (t + b) / 10 = 0)
    (et : t = (u + 1) % 10 + (u + a) % 10)
    (er : r = t % 10 + (t + b) % 10)
    (eq : q = r % 10 + (r + c) % 10)
    (hs : q = 1 ∨ q = 6 ∨ q = 10 ∨ q = 15) : u ≤ 7 := by
  by_cases small : u ≤ 7
  · exact small
  · have hu : 5 ≤ u := by omega
    have hq := low_middle_large_forces_sixteen_or_seventeen
      u t r q a b c hu hc uh th et er eq
    omega

theorem tail_eight_seventeen_eighteen_lower (p low z back u : Nat)
    (hz : z = 8 ∨ z = 17 ∨ z = 18) (hb : back ≤ 1)
    (e : u = (p + low) % 10 + (z + back) % 10) : 7 ≤ u := by
  have bits : back = 0 ∨ back = 1 := by omega
  rcases hz with rfl | rfl | rfl <;>
    rcases bits with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at e <;> omega

theorem eighteen_tail_eight (p low back u : Nat)
    (hb : back ≤ 1)
    (e : u = (p + low) % 10 + (18 + back) % 10) : 8 ≤ u := by
  have bits : back = 0 ∨ back = 1 := by omega
  rcases bits with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at e <;> omega

#print axioms incoming_two_eleven
#print axioms triple_000_small
#print axioms low_ut_future_support_bound
#print axioms tail_eight_seventeen_eighteen_lower
#print axioms eighteen_tail_eight
end P196.Research.Return40SixPortScalars
