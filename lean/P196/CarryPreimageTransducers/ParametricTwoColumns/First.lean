import P196.CarryPreimageTransducers.ParametricRoot.Main
import P196.CarryPreimageTransducers.Repeated101100Exterior.Graph

/-! The first edge is the already classified parametric root history.
Its literal coefficient and cut-port formulas are derived for the second
edge construction, with no assumed temporal recurrence. -/

namespace P196.PaperParametricTwoColumns

open PaperRepeated101100 PaperRepeated101100Exterior

def base (r : Nat) : Nat := 2^(r+1)
def period (r : Nat) : Nat := 2*r+4
def clock (r t : Nat) : Bool := (PaperParametricRoot.schedule r).getD t false

theorem base_double (r : Nat) : base r=2*(2^r) := by simp [base,Nat.pow_succ,Nat.mul_comm]
theorem base_ge_four (r : Nat) (hr : 1≤r) : 4≤base r := by
  rw [base_double]
  have hp := PaperParametricRoot.power_two r hr
  omega

theorem binary_false (r : Nat) : PaperParametricRoot.binary (List.replicate r false)=0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [List.replicate_succ,PaperParametricRoot.binary,bit,ih]

theorem binary_true (r : Nat) : PaperParametricRoot.binary (List.replicate r true)=2^r-1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hp := PaperParametricRoot.pow_pos r
    simp only [List.replicate_succ,PaperParametricRoot.binary,bit,if_true,
      List.length_replicate,Nat.one_mul,ih,Nat.pow_succ]
    omega

theorem bits_false (r : Nat) : PaperParametricRoot.bits r 0=List.replicate r false := by
  have hh := PaperParametricRoot.bits_binary (List.replicate r false)
  simpa only [List.length_replicate,binary_false] using hh

theorem bits_true (r : Nat) : PaperParametricRoot.bits r (2^r-1)=List.replicate r true := by
  have hh := PaperParametricRoot.bits_binary (List.replicate r true)
  simpa only [List.length_replicate,binary_true] using hh

def firstCarries (r : Nat) (m : Bool) : List Bool :=
  m :: (List.replicate r true ++ true :: m :: List.replicate (r+1) false)

theorem diagonal_entry (r : Nat) : PaperParametricRoot.entry (2^r) (base r)=base r := by
  simp [PaperParametricRoot.entry,PaperParametricRoot.high,base_double]

theorem diagonal_carries (r : Nat) (m : Bool) :
    PaperParametricRoot.carryWord r (base r) m m=firstCarries r m := by
  simp [PaperParametricRoot.carryWord,PaperParametricRoot.low,PaperParametricRoot.high,
    firstCarries,base_double,bits_true,bits_false]

theorem first_run (r : Nat) (m : Bool) (hr : 1≤r) :
    Run (base r) (PaperParametricRoot.schedule r) (base r) (firstCarries r m) (base r) := by
  have hb := base_ge_four r hr
  have hh := PaperParametricRoot.constructed_history (base r) r m m (by omega) hr
    (Or.inl (base_double r))
  simpa only [diagonal_entry,diagonal_carries] using hh

def firstCoefficient (r : Nat) (m : Bool) : Nat → Nat :=
  trajectory (base r) (PaperParametricRoot.schedule r) (base r) (firstCarries r m)

def firstCarry (r : Nat) (m : Bool) (t : Nat) : Bool := (firstCarries r m).getD t false

theorem first_steps (r : Nat) (m : Bool) (hr : 1≤r) (t : Nat) (ht : t<period r) :
    CarryStep (base r) (clock r t) (firstCoefficient r m t) (firstCarry r m t)
      (firstCoefficient r m (t+1)) :=
  trajectory_steps (first_run r m hr) t (by simpa only [PaperParametricRoot.schedule_length,period] using ht)

theorem first_closed (r : Nat) (m : Bool) (hr : 1≤r) :
    firstCoefficient r m (period r)=firstCoefficient r m 0 := by
  have hh := trajectory_final (first_run r m hr)
  simpa only [PaperParametricRoot.schedule_length,firstCoefficient,period,trajectory_zero] using hh

theorem first_bounded (r : Nat) (m : Bool) (hr : 1≤r) (t : Nat) (ht : t≤period r) :
    firstCoefficient r m t≤2*base r-2 := by
  by_cases he : t<period r
  · exact (first_steps r m hr t he).1
  · have he : t=period r := by omega
    rw [he,first_closed r m hr]
    exact (first_steps r m hr 0 (by unfold period; omega)).1

theorem uniform_zero_value (b q x y : Nat) (c : Bool) (hb : 2≤b)
    (h : Run b (List.replicate q false) x (List.replicate q c) y)
    (t : Nat) (ht : t≤q) :
    trajectory b (List.replicate q false) x (List.replicate q c) t=
      2^t*x+PaperParametricRoot.binary (List.replicate t c) := by
  obtain ⟨z,us,vs,hcs,hlen,_,hp,_,hv⟩ := run_cut b (List.replicate q false) h t
    (by simpa using ht)
  have hu : us=List.replicate t c := by
    have hh := congrArg (List.take t) hcs
    rw [List.take_append_of_le_length (by omega),← hlen,List.take_length] at hh
    simpa only [List.take_replicate,hlen,Nat.min_eq_left ht] using hh.symm
  have hp' : Run b (List.replicate t false) x (List.replicate t c) z := by
    simpa only [List.take_replicate,Nat.min_eq_left ht,hu] using hp
  rw [hv]
  exact (PaperParametricRoot.zero_run_affine b t x z _ hb hp').2

theorem first_zero_run (r : Nat) (hr : 1≤r) :
    Run (base r) (List.replicate r false) 1 (List.replicate r true) (base r-1) := by
  have hb := base_ge_four r hr
  have hh := PaperParametricRoot.zero_run_of_affine (base r) 1 (base r-1)
    (List.replicate r true) (by omega) (by omega) (by
      have hp := PaperParametricRoot.pow_pos r
      rw [List.length_replicate,binary_true,base_double]
      omega)
  simpa only [List.length_replicate] using hh

theorem last_zero_run (r : Nat) (hr : 1≤r) :
    Run (base r) (List.replicate (r+1) false) 1 (List.replicate (r+1) false) (base r) := by
  have hb := base_ge_four r hr
  have hh := PaperParametricRoot.zero_run_of_affine (base r) 1 (base r)
    (List.replicate (r+1) false) (by omega) (by omega)
    (by simp [List.length_replicate,binary_false,base])
  simpa only [List.length_replicate] using hh

theorem first_after_head (r : Nat) (m : Bool) (t : Nat) :
    firstCoefficient r m (t+1)=
      trajectory (base r) (List.replicate r false ++ true::true::List.replicate (r+1) false)
        1 (List.replicate r true ++ true::m::List.replicate (r+1) false) t := by
  simp only [firstCoefficient,PaperParametricRoot.schedule,firstCarries,trajectory,next,
    if_true,Nat.mod_self,Nat.zero_add]

theorem first_initial (r : Nat) (m : Bool) : firstCoefficient r m 0=base r := rfl

theorem first_ones (r : Nat) (m : Bool) (hr : 1≤r) (j : Nat) (hj : j≤r) :
    firstCoefficient r m (j+1)=2^(j+1)-1 := by
  rw [first_after_head,trajectory_append_left (first_zero_run r hr) j (by simpa using hj),
    uniform_zero_value _ _ _ _ true (by have := base_ge_four r hr; omega)
      (first_zero_run r hr) j hj,binary_true,Nat.mul_one,Nat.pow_succ]
  have hp := PaperParametricRoot.pow_pos j
  omega

theorem first_middle (r : Nat) (m : Bool) (hr : 1≤r) : firstCoefficient r m (r+2)=base r := by
  rw [show r+2=(r+1)+1 by omega,first_after_head]
  have hh := trajectory_append_right (v := [true,true]++List.replicate (r+1) false)
    (ds := true::m::List.replicate (r+1) false) (first_zero_run r hr) 1
  simp only [List.length_replicate,List.cons_append,List.nil_append] at hh
  rw [hh]
  change next (base r) true (base r-1) true=base r
  have hb := base_ge_four r hr
  simp only [next,if_true,Nat.mod_eq_of_lt (by omega : base r-1<base r)]
  omega

theorem first_powers (r : Nat) (m : Bool) (hr : 1≤r) (j : Nat) (hj : j≤r+1) :
    firstCoefficient r m (r+3+j)=2^j := by
  rw [show r+3+j=(r+(j+2))+1 by omega,first_after_head]
  have hh := trajectory_append_right (v := [true,true]++List.replicate (r+1) false)
    (ds := true::m::List.replicate (r+1) false) (first_zero_run r hr) (j+2)
  simp only [List.length_replicate,List.cons_append,List.nil_append] at hh
  rw [hh]
  have hb := base_ge_four r hr
  have hn : next (base r) true (base r-1) true=base r := by
    simp only [next,if_true,Nat.mod_eq_of_lt (by omega : base r-1<base r)]
    omega
  have hn' : next (base r) true (base r) m=1 := by simp [next]
  simp only [show j+2=(j+1)+1 by omega,trajectory,hn,hn']
  rw [uniform_zero_value _ _ _ _ false (by omega) (last_zero_run r hr) j hj,binary_false]
  simp

end P196.PaperParametricTwoColumns
