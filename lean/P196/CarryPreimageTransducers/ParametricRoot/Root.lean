import P196.CarryPreimageTransducers.ParametricRoot.Parameters

/-! Every actual first column of 1 0^r 11 0^(r+1), including its complete
carry word. The two zero blocks and the forced middle are extracted from
the original transducer relation, not added as arithmetic hypotheses. -/

namespace P196.PaperParametricRoot

open PaperRepeated101100 PaperRootRun

def schedule (r : Nat) : List Bool :=
  true :: (List.replicate r false ++ true :: true :: List.replicate (r+1) false)

theorem schedule_length (r : Nat) : (schedule r).length=2*r+4 := by
  simp [schedule]
  omega

def carryWord (r b : Nat) (c d : Bool) : List Bool :=
  c :: (bits r (low (2^r) b) ++ true :: d :: bits (r+1) (high (2^r) b))

theorem carryWord_length (r b : Nat) (c d : Bool) :
    (carryWord r b c d).length=2*r+4 := by
  simp [carryWord,bits_length]
  omega

theorem run_cons {b x y z : Nat} {g c : Bool} {gs cs : List Bool}
    (h : CarryStep b g x c y) (hr : Run b gs y cs z) :
    Run b (g::gs) x (c::cs) z := by
  have he := ((carry_step_iff _ _ _ _ _).mp h).2.2.2
  change CarryStep b g x c (next b g x c) ∧ Run b gs (next b g x c) cs z
  rw [← he]
  exact ⟨h,hr⟩

theorem high_step (b x : Nat) (c : Bool) (hb : 2≤b)
    (hlo : b≤x) (hhi : x≤2*b-2) : CarryStep b true x c (x-b+1) := by
  have hc := bit_le c
  have hd : (x+bit c)/b=1 := (Nat.div_eq_iff (by omega)).mpr ⟨by omega,by omega⟩
  apply (carry_step_iff _ _ _ _ _).mpr
  refine ⟨hhi,by omega,hd,?_⟩
  simp only [next,if_true]
  rw [Nat.mod_eq_sub_mod hlo,Nat.mod_eq_of_lt (by omega)]

theorem boundary_step (b : Nat) (hb : 2≤b) : CarryStep b true (b-1) true b := by
  apply (carry_step_iff _ _ _ _ _).mpr
  refine ⟨by omega,by omega,?_,?_⟩
  · simp only [bit,if_true]
    rw [show b-1+1=b by omega,Nat.div_self (by omega)]
  · simp only [next,if_true]
    rw [Nat.mod_eq_of_lt (by omega : b-1<b)]
    omega

theorem zero_run_first (b q x y : Nat) (cs : List Bool) (hb : 2≤b)
    (hq : 0<q) (h : Run b (List.replicate q false) x cs y) : x<b := by
  cases q with
  | zero => omega
  | succ q => cases cs with
    | nil => exact False.elim h
    | cons c cs =>
      exact (nongrowth_description hb (carry_step_root h.1)).1

theorem root_decomposition (b r x : Nat) (cs : List Bool) (hb : 2≤b) (hr : 1≤r)
    (h : Run b (schedule r) x cs x) :
    ∃ c d us vs, cs=c::(us++true::d::vs) ∧ us.length=r ∧ vs.length=r+1 ∧
      b≤x ∧ x≤2*b-2 ∧
      Run b (List.replicate r false) (x-b+1) us (b-1) ∧
      Run b (List.replicate (r+1) false) 1 vs x := by
  cases cs with
  | nil => exact False.elim h
  | cons c cs =>
    have hh : CarryStep b true x c (next b true x c) ∧
      Run b (List.replicate r false ++ true::true::List.replicate (r+1) false)
        (next b true x c) cs x := h
    obtain ⟨m,us,ds,hcs,hfirst,hmiddle⟩ := run_split b (List.replicate r false)
      (true::true::List.replicate (r+1) false) hh.2
    have hul : us.length=r := by simpa using run_length hfirst
    have hlow := zero_run_first b r _ m us hb (by omega) hfirst
    have hstart : b≤x ∧ next b true x c=x-b+1 := by
      rcases overflow_description hb (carry_step_root hh.1) with hbad | hgood
      · omega
      · exact ⟨hgood.1,hgood.2.2⟩
    cases ds with
    | nil => exact False.elim hmiddle
    | cons d ds => cases ds with
      | nil => exact False.elim hmiddle.2
      | cons e vs =>
        have hlast : Run b (List.replicate (r+1) false)
            (next b true (next b true m d) e) vs x := hmiddle.2.2
        have hlastlow := zero_run_first b (r+1) _ x vs hb (by omega) hlast
        have hm := two_overflows hb hmiddle.1.1 (carry_step_root hmiddle.1)
          (carry_step_root hmiddle.2.1)
        have hreset : m=b-1 ∧ next b true m d=b ∧ next b true (next b true m d) e=1 := by
          rcases hm with hg | hg
          · exact hg
          · omega
        have hd : d=true := by
          have hq := ((carry_step_iff _ _ _ _ _).mp hmiddle.1).2.2.1
          rw [hreset.1] at hq
          cases d with
          | true => rfl
          | false =>
            simp only [bit,if_true,Bool.false_eq_true,if_false,Nat.add_zero,
              Nat.div_eq_of_lt (by omega : b-1<b)] at hq
            contradiction
        subst d
        refine ⟨c,e,us,vs,by rw [hcs],hul,?_,hstart.1,hh.1.1,?_,?_⟩
        · simpa using run_length hlast
        · simpa only [hstart.2,hreset.1] using hfirst
        · simpa only [hreset.2.2] using hlast

theorem root_parameters (b r x : Nat) (cs : List Bool) (hb : 2≤b) (hr : 1≤r)
    (h : Run b (schedule r) x cs x) :
    ∃ c d us vs, cs=c::(us++true::d::vs) ∧ us.length=r ∧ vs.length=r+1 ∧
      Parameters (2^r) b (x-b+1) (binary us) (binary vs) ∧
      x=2*(2^r)+binary vs := by
  obtain ⟨c,d,us,vs,hcs,hul,hvl,hbx,hbound,hfirst,hlast⟩ :=
    root_decomposition b r x cs hb hr h
  have hf := (zero_run_affine b r _ _ us hb hfirst).2
  have hl := (zero_run_affine b (r+1) _ _ vs hb hlast).2
  have hu := binary_bound us
  have hv := binary_bound vs
  rw [hul] at hu
  rw [hvl,Nat.pow_succ] at hv
  simp only [Nat.pow_succ,Nat.mul_one] at hl
  refine ⟨c,d,us,vs,hcs,hul,hvl,?_,by omega⟩
  refine ⟨by omega,hu,by omega,?_,by omega⟩
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem classified_history (b r x : Nat) (cs : List Bool) (hb : 2≤b) (hr : 1≤r)
    (h : Run b (schedule r) x cs x) :
    Allowed (2^r) b ∧ x=entry (2^r) b ∧ ∃ c d, cs=carryWord r b c d := by
  obtain ⟨c,d,us,vs,hcs,hul,hvl,hp,hx⟩ := root_parameters b r x cs hb hr h
  obtain ⟨ha,he,hu,hv⟩ := parameters_unique _ _ _ _ _ (power_two r hr) hp
  have hus : us=bits r (low (2^r) b) := by
    rw [← hu,← hul]
    exact (bits_binary us).symm
  have hvs : vs=bits (r+1) (high (2^r) b) := by
    rw [← hv,← hvl]
    exact (bits_binary vs).symm
  refine ⟨ha,by simpa only [entry,hv] using hx, c,d,?_⟩
  simp only [carryWord]
  rw [hcs,hus,hvs]

theorem constructed_history (b r : Nat) (c d : Bool) (hb : 2≤b) (hr : 1≤r)
    (ha : Allowed (2^r) b) :
    Run b (schedule r) (entry (2^r) b) (carryWord r b c d) (entry (2^r) b) := by
  have hpar := computed_parameters (2^r) b (power_two r hr) ha
  obtain ⟨hbf,hlo,hhi,hentry⟩ := allowed_bounds (2^r) b (power_two r hr) ha
  have hfirst : Run b (List.replicate r false) (small (2^r) b)
      (bits r (low (2^r) b)) (b-1) := by
    have he : 2^r*small (2^r) b+low (2^r) b=b-1 := by have := hpar.base; omega
    rw [← he]
    exact zero_run_bits b r _ _ hb hpar.low (by omega)
  have hlast : Run b (List.replicate (r+1) false) 1
      (bits (r+1) (high (2^r) b)) (entry (2^r) b) := by
    have he : 2^(r+1)*1+high (2^r) b=entry (2^r) b := by
      simp only [entry,Nat.pow_succ,Nat.mul_one,Nat.one_mul,Nat.mul_comm]
    rw [← he]
    exact zero_run_bits b (r+1) 1 _ hb (by simpa only [Nat.pow_succ,Nat.mul_comm] using hpar.high)
      (by rwa [he])
  have hmiddle := run_cons (boundary_step b hb)
    (run_cons (by simpa using high_step b b d hb (Nat.le_refl b) (by omega)) hlast)
  have hhead : CarryStep b true (entry (2^r) b) c (small (2^r) b) := by
    have hh := high_step b (entry (2^r) b) c hb hlo hhi
    have he : entry (2^r) b-b+1=small (2^r) b := by omega
    rwa [he] at hh
  exact run_cons hhead (run_append hfirst hmiddle)

theorem root_history_iff (b r x : Nat) (cs : List Bool) (hb : 2≤b) (hr : 1≤r) :
    Run b (schedule r) x cs x ↔
      Allowed (2^r) b ∧ x=entry (2^r) b ∧ ∃ c d, cs=carryWord r b c d := by
  constructor
  · exact classified_history b r x cs hb hr
  · rintro ⟨ha,rfl,c,d,rfl⟩
    exact constructed_history b r c d hb hr ha

end P196.PaperParametricRoot
