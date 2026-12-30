import P196.AdjacentDigitStatistics.TripleOnes.Blocks

/-! Arbitrary temporal concatenation and a faithful encoding of every carry history. -/

namespace P196.PaperTripleOnes

def schedule (r : Nat) : Nat → List Bool
  | 0 => []
  | k + 1 => block r ++ schedule r k

theorem schedule_length (r k : Nat) : (schedule r k).length = (r + 3) * k := by
  induction k with
  | zero => simp [schedule]
  | succ k ih => simp [schedule,block,ih,Nat.mul_succ]; omega

theorem nonempty_schedule_start (r k : Nat) {x y : Nat} {cs : List Bool}
    (h : Run (schedule r (k + 1)) x cs y) : x = 18 := by
  obtain ⟨_,_,_,_,ha,_⟩ := run_split (block r) (schedule r k) h
  exact block_forces_start r ha

theorem return_schedule_start (r k : Nat) {x : Nat} {cs : List Bool}
    (h : Run (schedule r k) x cs 18) : x = 18 := by
  cases k with
  | zero =>
    cases cs with
    | nil => exact h
    | cons c cs => simp [schedule,Run] at h
  | succ k => exact nonempty_schedule_start r k h

/-- Every nonempty repeated schedule closes only through an eighteen-to-eighteen block. -/
theorem closed_schedule_parameters (r k : Nat) (hk : 0 < k) {x : Nat} {cs : List Bool}
    (h : Run (schedule r k) x cs x) : r = 4 ∧ x = 18 := by
  cases k with
  | zero => omega
  | succ k =>
    have hx := nonempty_schedule_start r k h
    obtain ⟨m,a,b,_,ha,hb⟩ := run_split (block r) (schedule r k) h
    rw [hx] at hb
    have hm := return_schedule_start r k hb
    rw [hm] at ha
    have hc := (block_return_iff r x a).mp ha
    exact ⟨hc.2.1,hx⟩

/-- Each pair of free bits becomes the first and third carry of one seven-step block. -/
def encode : List Bool → List Bool
  | a :: b :: bs => loopCarry a b ++ encode bs
  | bs => bs

def decode : List Bool → List Bool
  | a :: _ :: b :: _ :: _ :: _ :: _ :: bs => a :: b :: decode bs
  | bs => bs

theorem decode_encode : ∀ bs : List Bool, decode (encode bs) = bs
  | [] => rfl
  | [a] => rfl
  | a :: b :: bs => by simp [encode,loopCarry,decode,decode_encode bs]

theorem encode_injective {a b : List Bool} (h : encode a = encode b) : a = b := by
  have he := congrArg decode h
  simpa only [decode_encode] using he

/-- All histories are obtained by independent binary choices in every time block. -/
theorem repeated_loop_encoding (k : Nat) (cs : List Bool) :
    Run (schedule 4 k) 18 cs 18 ↔
      ∃ bs : List Bool, bs.length = 2 * k ∧ cs = encode bs := by
  induction k generalizing cs with
  | zero =>
    constructor
    · intro h
      have he : cs = [] := by have hl := run_length h; simpa [schedule] using hl
      exact ⟨[],rfl,by simpa [encode] using he⟩
    · rintro ⟨bs,hlen,hcs⟩
      have he : bs = [] := List.length_eq_zero_iff.mp (by omega)
      subst bs
      simp only [encode] at hcs
      rw [hcs]
      rfl
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨m,a,b,hcs,ha,hb⟩ := run_split (block 4) (schedule 4 k) h
      have hm := return_schedule_start 4 k hb
      rw [hm] at ha hb
      obtain ⟨_,_,u,v,haeq⟩ := (block_return_iff 4 18 a).mp ha
      obtain ⟨bs,hlen,hbeq⟩ := (ih b).mp hb
      refine ⟨u :: v :: bs,?_,?_⟩
      · simp [hlen,Nat.mul_succ]
      · simp only [encode]
        rw [hcs,haeq,hbeq]
    · rintro ⟨bs,hlen,rfl⟩
      obtain ⟨a,bs,rfl⟩ := List.exists_cons_of_length_pos (show 0 < bs.length by omega)
      obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_length_pos (show 0 < bs.length by simp only [List.length_cons] at hlen; omega)
      have hrest : bs.length = 2 * k := by simp only [List.length_cons] at hlen; omega
      have hblock : Run (block 4) 18 (loopCarry a b) 18 :=
        (block_return_iff 4 18 (loopCarry a b)).mpr ⟨rfl,rfl,a,b,rfl⟩
      have htail : Run (schedule 4 k) 18 (encode bs) 18 := (ih _).mpr ⟨bs,hrest,rfl⟩
      exact run_append hblock htail

end P196.PaperTripleOnes
