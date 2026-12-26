import P196.Bands.Interfaces.InterfaceSymmetry.Complement

/-! REPORT_205 D7: complement-reflection symmetry determines the exact
return displacement, because distinct tails have no translation period. -/

namespace PaperInterfaceSymmetry

open Agent109 PaperRunRewrite PaperIsolatedInterfaces

theorem doubled_velocity (ds : List Bool) (u : Profile) (hd : u.low≠u.high)
    (k v : Int) (hs : complementRow (reflect u.row)=shiftRow k u.row)
    (hr : (run ds u).row=shiftRow v u.row) : 2*v=overflows ds := by
  have h1 : (run ds (complemented u.reflected)).row=shiftRow (k+v) u.row := by
    calc
      _=(run ds (u.shift k)).row:=run_ext ds _ _ hs
      _=shiftRow (k+v) u.row:=translated_return_velocity ds u k v hr
  have h2:=run_complement_reflection ds u
  rw [hr,reflect_shift,complement_shift,hs,shift_add,shift_add] at h2
  have he:=translations_injective u hd (k+v) (overflows ds+-v+k) (h1.symm.trans h2)
  omega

theorem complementary_velocity (ds : List Bool) (u : Profile)
    (hc : u.high=18-u.low) (k v : Int)
    (hs : complementRow (reflect u.row)=shiftRow k u.row)
    (hr : (run ds u).row=shiftRow v u.row) : 2*v=overflows ds := by
  have hd : u.low≠u.high := by
    have hb:=u.low_bound
    have hn:=u.low_non9
    rw [hc]
    omega
  exact doubled_velocity ds u hd k v hs hr

theorem odd_overflows_exclude_return (ds : List Bool) (u : Profile) (hd : u.low≠u.high)
    (k : Int) (hs : complementRow (reflect u.row)=shiftRow k u.row)
    (ho : overflows ds%2=1) : ¬∃v,(run ds u).row=shiftRow v u.row := by
  rintro ⟨v,hv⟩
  have he:=doubled_velocity ds u hd k v hs hv
  omega

def sharp (c : Nat) (hc : c≤18) (hn : c≠9) : Profile where
  row:=fun i=>if i<0 then c else 18-c
  bounded:=fun i=>by split <;> omega
  lo:=0
  hi:=0
  ordered:=by omega
  low:=c
  high:=18-c
  low_non9:=hn
  high_non9:=by omega
  left_tail:=fun i hi=>by simp [hi]
  right_tail:=fun i hi=>by simp [show ¬i<0 by omega]

theorem sharp_complement_reflection (c : Nat) (hc : c≤18) (hn : c≠9) :
    complementRow (reflect (sharp c hc hn).row)=shiftRow 1 (sharp c hc hn).row := by
  funext i
  change 18-(if -i<0 then c else 18-c)=(if i-1<0 then c else 18-c)
  by_cases hi : i<1
  · rw [if_neg (show ¬ -i<0 by omega),if_pos (show i-1<0 by omega)]
    omega
  · rw [if_pos (show -i<0 by omega),if_neg (show ¬i-1<0 by omega)]

theorem sharp_return_velocity (ds : List Bool) (c : Nat) (hc : c≤18) (hn : c≠9)
    (v : Int) (hr : (run ds (sharp c hc hn)).row=shiftRow v (sharp c hc hn).row) :
    2*v=overflows ds :=
  complementary_velocity ds (sharp c hc hn) rfl 1 v (sharp_complement_reflection c hc hn) hr

end PaperInterfaceSymmetry

#print axioms PaperInterfaceSymmetry.doubled_velocity
#print axioms PaperInterfaceSymmetry.complementary_velocity
#print axioms PaperInterfaceSymmetry.odd_overflows_exclude_return
#print axioms PaperInterfaceSymmetry.sharp_complement_reflection
#print axioms PaperInterfaceSymmetry.sharp_return_velocity
