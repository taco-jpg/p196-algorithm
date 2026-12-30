import P196.Automata.RootLanguages.Repeated101100.Blocks
import P196.Automata.OverflowWords.FirstCoordinate.F1Recurrence

/-! Arbitrarily many actual temporal blocks, with every carry choice counted. -/

namespace P196.PaperRepeated101100

def schedule : Nat → List Bool
  | 0 => []
  | k+1 => G++schedule k

theorem schedule_length (k : Nat) : (schedule k).length=6*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [schedule,G,ih,Nat.mul_succ]

theorem nonempty_start (b k : Nat) (hb : 2 ≤ b) {x y : Nat} {cs : List Bool}
    (h : Run b (schedule (k+1)) x cs y) : x=entry b := by
  obtain ⟨_,_,_,_,ha,_⟩ := run_split b G (schedule k) h
  exact (block_parameters hb ha).1

theorem returning_start (b k : Nat) (hb : 2 ≤ b) {x : Nat} {cs : List Bool}
    (h : Run b (schedule k) x cs (entry b)) : x=entry b := by
  cases k with
  | zero => cases cs with
    | nil => exact h
    | cons c cs => exact False.elim h
  | succ k => exact nonempty_start b k hb h

theorem nonempty_exit (b k : Nat) (hb : 2 ≤ b) {x y : Nat} {cs : List Bool}
    (h : Run b (schedule (k+1)) x cs y) : 4 ≤ y ∧ y ≤ 7 := by
  induction k generalizing x cs with
  | zero =>
    have hh : Run b G x cs y := by simpa [schedule] using h
    exact (block_parameters hb hh).2.2
  | succ k ih =>
    obtain ⟨_,_,_,_,_,ht⟩ := run_split b G (schedule (k+1)) h
    exact ih ht

/-- No coefficient-period hypothesis occurs here. Closure at an arbitrary
multiple of six forces the base and every block entrance. -/
theorem closed_parameters (b k : Nat) (hb : 2 ≤ b) (hk : 0 < k)
    {x : Nat} {cs : List Bool} (h : Run b (schedule k) x cs x) :
    Allowed b ∧ x=entry b := by
  cases k with
  | zero => omega
  | succ k =>
    have hx := nonempty_start b k hb h
    have he := nonempty_exit b k hb h
    exact ⟨allowed_of_entry_bounds hb (by omega) (by omega),hx⟩

def encode (b : Nat) : List Bool → List Bool
  | a::d::bs => loopCarry b a d ++ encode b bs
  | bs => bs

def decode : List Bool → List Bool
  | a::_::_::d::_::_::bs => a::d::decode bs
  | bs => bs

theorem decode_encode (b : Nat) : ∀ bs : List Bool, decode (encode b bs)=bs
  | [] => rfl
  | [a] => rfl
  | a::d::bs => by simp [encode,loopCarry,decode,decode_encode b bs]

theorem encode_injective (b : Nat) {a d : List Bool} (he : encode b a=encode b d) : a=d := by
  have h := congrArg decode he
  simpa only [decode_encode] using h

theorem repeated_loop_encoding (b : Nat) (hb : Allowed b) (k : Nat) (cs : List Bool) :
    Run b (schedule k) (entry b) cs (entry b) ↔
      ∃ bs : List Bool, bs.length=2*k ∧ cs=encode b bs := by
  have hbase : 2 ≤ b := by rcases hb with rfl | rfl | rfl <;> decide
  induction k generalizing cs with
  | zero =>
    constructor
    · intro h
      have he : cs=[] := by have hl := run_length h; simpa [schedule] using hl
      exact ⟨[],rfl,by simpa [encode] using he⟩
    · rintro ⟨bs,hlen,he⟩
      have hem : bs=[] := List.length_eq_zero_iff.mp (by omega)
      subst bs
      rw [he]
      rfl
  | succ k ih =>
    constructor
    · intro h
      obtain ⟨m,a,d,hcs,ha,hd⟩ := run_split b G (schedule k) h
      have hm := returning_start b k hbase hd
      rw [hm] at ha hd
      obtain ⟨u,v,he⟩ := (block_loop_iff b hb a).mp ha
      obtain ⟨bs,hlen,hdenc⟩ := (ih d).mp hd
      refine ⟨u::v::bs,?_,?_⟩
      · simp [hlen,Nat.mul_succ]
      · simp only [encode]
        rw [hcs,he,hdenc]
    · rintro ⟨bs,hlen,rfl⟩
      obtain ⟨a,bs,rfl⟩ := List.exists_cons_of_length_pos (show 0 < bs.length by omega)
      obtain ⟨d,bs,rfl⟩ := List.exists_cons_of_length_pos
        (show 0 < bs.length by simp only [List.length_cons] at hlen; omega)
      have hrest : bs.length=2*k := by simp only [List.length_cons] at hlen; omega
      exact run_append (loop_closed b hb a d) ((ih _).mpr ⟨bs,hrest,rfl⟩)

theorem closed_history_iff (b k x : Nat) (hb : 2 ≤ b) (hk : 0 < k) (cs : List Bool) :
    ClosedHistory b (schedule k) (x,cs) ↔
      Allowed b ∧ x=entry b ∧ Run b (schedule k) (entry b) cs (entry b) := by
  change (0 < x ∧ Run b (schedule k) x cs x) ↔ _
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨hbase,hx⟩ := closed_parameters b k hb hk h
    exact ⟨hbase,hx,by simpa only [hx] using h⟩
  · rintro ⟨ha,rfl,h⟩
    refine ⟨?_,h⟩
    rcases ha with rfl | rfl | rfl <;> decide

def histories (b k : Nat) : List (Nat × List Bool) :=
  if Allowed b then (F1.allWords (2*k)).map (fun bs => (entry b,encode b bs)) else []

theorem mem_histories (b k : Nat) (hb : 2 ≤ b) (hk : 0 < k) (h : Nat × List Bool) :
    h ∈ histories b k ↔ ClosedHistory b (schedule k) h := by
  rcases h with ⟨x,cs⟩
  rw [closed_history_iff b k x hb hk cs]
  by_cases ha : Allowed b
  · rw [repeated_loop_encoding b ha]
    simp only [histories,ha,if_true,List.mem_map,Prod.mk.injEq,true_and]
    constructor
    · rintro ⟨bs,hbs,he,hcs⟩
      exact ⟨he.symm,bs,F1.mem_allWords_length _ _ hbs,hcs.symm⟩
    · rintro ⟨rfl,bs,hlen,he⟩
      exact ⟨bs,by simpa only [hlen] using F1.mem_allWords bs,rfl,he.symm⟩
  · simp [histories,ha]

theorem histories_nodup (b k : Nat) : (histories b k).Nodup := by
  by_cases ha : Allowed b
  · simp only [histories,ha,if_true]
    exact List.Pairwise.map (fun bs => (entry b,encode b bs))
      (fun _ _ h he => h (encode_injective b (Prod.mk.inj he).2)) (F1.nodup_allWords (2*k))
  · simp [histories,ha]

theorem histories_length (b k : Nat) :
    (histories b k).length = if Allowed b then 4^k else 0 := by
  by_cases ha : Allowed b
  · simp only [histories,ha,if_true,List.length_map,F1.length_allWords]
    rw [Nat.pow_mul]
  · simp [histories,ha]

/-- Exact count of initial coefficient together with every high-carry bit;
the full coefficient itinerary is uniquely determined and recovered below. -/
theorem exact_history_count (b k : Nat) (hb : 2 ≤ b) (hk : 0 < k) :
    (histories b k).Nodup ∧
      (∀ h, h ∈ histories b k ↔ ClosedHistory b (schedule k) h) ∧
      (histories b k).length = if Allowed b then 4^k else 0 :=
  ⟨histories_nodup b k,mem_histories b k hb hk,histories_length b k⟩

theorem repeated_coefficients (b : Nat) (hb : Allowed b) (k : Nat) {cs : List Bool}
    (h : Run b (schedule k) (entry b) cs (entry b)) (t : Nat) (ht : t < 6*k) :
    trajectory b (schedule k) (entry b) cs t = (coefficients b).getD (t%6) 0 := by
  have hbase : 2 ≤ b := by rcases hb with rfl | rfl | rfl <;> decide
  induction k generalizing cs t with
  | zero => omega
  | succ k ih =>
    obtain ⟨m,a,d,hcs,ha,hd⟩ := run_split b G (schedule k) h
    have hm := returning_start b k hbase hd
    rw [hm] at ha hd
    obtain ⟨u,v,he⟩ := (block_loop_iff b hb a).mp ha
    rw [hcs]
    change trajectory b (G++schedule k) (entry b) (a++d) t = _
    by_cases hsmall : t < 6
    · rw [trajectory_append_left ha t (by change t ≤ 6; omega),he]
      rw [Nat.mod_eq_of_lt hsmall]
      exact loop_coefficients b hb u v ⟨t,hsmall⟩
    · have hlarge : t=6+(t-6) := by omega
      rw [hlarge]
      change trajectory b (G++schedule k) (entry b) (a++d) (G.length+(t-6)) = _
      rw [trajectory_append_right ha]
      have ht' : t-6 < 6*k := by omega
      rw [ih hd (t-6) ht']
      congr 1
      omega

/-- The six-periodic coefficient word is a conclusion, for every actual
time-closed history at every temporal multiple. -/
theorem history_coefficients (b k : Nat) (hb : 2 ≤ b) (hk : 0 < k)
    (h : Nat × List Bool) (hh : ClosedHistory b (schedule k) h) :
    Allowed b ∧ ∀ t, t < 6*k →
      trajectory b (schedule k) h.1 h.2 t = (coefficients b).getD (t%6) 0 := by
  obtain ⟨ha,hx,hr⟩ := (closed_history_iff b k h.1 hb hk h.2).mp hh
  refine ⟨ha,?_⟩
  intro t ht
  rw [hx]
  exact repeated_coefficients b ha k hr t ht

end P196.PaperRepeated101100
