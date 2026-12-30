import P196.CarryPreimageTransducers.Repeated101100.Counts

/-! Rotation is an invertible operation on actual positive closed histories.
Its coefficient at the cut is computed from the original transducer run. -/

namespace P196.PaperRepeated101100

def rotate {α : Type} (xs : List α) (n : Nat) : List α := xs.drop n ++ xs.take n

theorem rotate_length {α : Type} (xs : List α) (n : Nat) :
    (rotate xs n).length=xs.length := by
  simp only [rotate,List.length_append,List.length_drop,List.length_take]
  omega

theorem rotate_append {α : Type} (xs ys : List α) : rotate (xs++ys) xs.length=ys++xs := by
  simp [rotate]

theorem rotate_twice {α : Type} (xs : List α) (n : Nat) (_hn : n ≤ xs.length) :
    rotate (rotate xs n) (xs.length-n)=xs := by
  have he : xs.length-n=(xs.drop n).length := by simp
  rw [he]
  change rotate (xs.drop n++xs.take n) (xs.drop n).length=xs
  rw [rotate_append,List.take_append_drop]

def rotateHistory (b : Nat) (gs : List Bool) (n : Nat) (h : Nat × List Bool) : Nat × List Bool :=
  (trajectory b gs h.1 h.2 n,rotate h.2 n)

theorem run_cut (b : Nat) (gs : List Bool) {x y : Nat} {cs : List Bool}
    (h : Run b gs x cs y) (n : Nat) (hn : n ≤ gs.length) :
    ∃ m a d, cs=a++d ∧ a.length=n ∧ d.length=gs.length-n ∧
      Run b (gs.take n) x a m ∧ Run b (gs.drop n) m d y ∧
      trajectory b gs x cs n=m := by
  have hr : Run b (gs.take n++gs.drop n) x cs y := by simpa using h
  obtain ⟨m,a,d,he,ha,hd⟩ := run_split b (gs.take n) (gs.drop n) hr
  have hal : a.length=n := by
    rw [run_length ha,List.length_take,Nat.min_eq_left hn]
  have hdl : d.length=gs.length-n := by rw [run_length hd,List.length_drop]
  refine ⟨m,a,d,he,hal,hdl,ha,hd,?_⟩
  rw [← List.take_append_drop n gs,he]
  rw [trajectory_append_left ha n (by simp only [List.length_take,Nat.min_eq_left hn]; exact Nat.le_refl n)]
  have hv := trajectory_final ha
  simpa only [List.length_take,Nat.min_eq_left hn] using hv

theorem rotate_history_closed (b : Nat) (hb : 2 ≤ b) (gs : List Bool)
    (h : Nat × List Bool) (hh : ClosedHistory b gs h) (n : Nat) (hn : n ≤ gs.length) :
    ClosedHistory b (rotate gs n) (rotateHistory b gs n h) := by
  rcases h with ⟨x,cs⟩
  change 0 < x ∧ Run b gs x cs x at hh
  obtain ⟨hx,hr⟩ := hh
  obtain ⟨m,a,d,he,hal,_,ha,hd,hvalue⟩ := run_cut b gs hr n hn
  change 0 < trajectory b gs x cs n ∧
    Run b (rotate gs n) (trajectory b gs x cs n) (rotate cs n) (trajectory b gs x cs n)
  refine ⟨trajectory_positive hb hr hx n hn,?_⟩
  rw [hvalue,he,← hal,rotate_append]
  rw [hal]
  exact run_append hd ha

/-- Exact inverse on the complete coefficient/carry history, not merely on
the overflow word or the sequence of coefficients after erasing carries. -/
theorem rotate_history_inverse (b : Nat) (gs : List Bool) (h : Nat × List Bool)
    (hh : ClosedHistory b gs h) (n : Nat) (hn : n ≤ gs.length) :
    rotateHistory b (rotate gs n) (gs.length-n) (rotateHistory b gs n h)=h := by
  rcases h with ⟨x,cs⟩
  change 0 < x ∧ Run b gs x cs x at hh
  obtain ⟨m,a,d,he,hal,hdl,ha,hd,hvalue⟩ := run_cut b gs hh.2 n hn
  have hfirst : rotateHistory b gs n (x,cs)=(m,d++a) := by
    simp only [rotateHistory]
    rw [hvalue,he,← hal,rotate_append]
  rw [hfirst]
  apply Prod.ext
  · change trajectory b (gs.drop n++gs.take n) m (d++a) (gs.length-n)=x
    rw [show gs.length-n=(gs.drop n).length by simp]
    rw [trajectory_append_left hd _ (Nat.le_refl _),trajectory_final hd]
  · change rotate (d++a) (gs.length-n)=cs
    rw [← hdl,rotate_append,← he]

theorem rotation_image_iff (b : Nat) (hb : 2 ≤ b) (gs : List Bool)
    (n : Nat) (hn : n ≤ gs.length) (h : Nat × List Bool) :
    ClosedHistory b (rotate gs n) h ↔
      ∃ a, ClosedHistory b gs a ∧ h=rotateHistory b gs n a := by
  constructor
  · intro hh
    let a := rotateHistory b (rotate gs n) (gs.length-n) h
    have hback := rotate_history_closed b hb (rotate gs n) h hh (gs.length-n)
      (by rw [rotate_length]; omega)
    rw [rotate_twice gs n hn] at hback
    refine ⟨a,hback,?_⟩
    have he := rotate_history_inverse b (rotate gs n) h hh (gs.length-n)
      (by rw [rotate_length]; omega)
    rw [rotate_twice gs n hn,rotate_length,show gs.length-(gs.length-n)=n by omega] at he
    exact he.symm
  · rintro ⟨a,ha,rfl⟩
    exact rotate_history_closed b hb gs a ha n hn

theorem rotate_history_injective (b : Nat) (gs : List Bool) (n : Nat)
    (hn : n ≤ gs.length) (a d : Nat × List Bool)
    (ha : ClosedHistory b gs a) (hd : ClosedHistory b gs d)
    (he : rotateHistory b gs n a=rotateHistory b gs n d) : a=d := by
  have hi := congrArg (rotateHistory b (rotate gs n) (gs.length-n)) he
  rwa [rotate_history_inverse b gs a ha n hn,rotate_history_inverse b gs d hd n hn] at hi

theorem rotated_trajectory (b : Nat) (gs : List Bool) (h : Nat × List Bool)
    (hh : ClosedHistory b gs h) (n : Nat) (hn : n ≤ gs.length)
    (t : Nat) (ht : t < gs.length) :
    trajectory b (rotate gs n) (rotateHistory b gs n h).1 (rotateHistory b gs n h).2 t =
      trajectory b gs h.1 h.2 ((n+t)%gs.length) := by
  rcases h with ⟨x,cs⟩
  change 0 < x ∧ Run b gs x cs x at hh
  obtain ⟨m,a,d,he,hal,hdl,ha,hd,hvalue⟩ := run_cut b gs hh.2 n hn
  have hfirst : rotateHistory b gs n (x,cs)=(m,d++a) := by
    simp only [rotateHistory]
    rw [hvalue,he,← hal,rotate_append]
  rw [hfirst]
  change trajectory b (gs.drop n++gs.take n) m (d++a) t = trajectory b gs x cs _
  have horig (u : Nat) : trajectory b gs x cs u =
      trajectory b (gs.take n++gs.drop n) x (a++d) u := by
    rw [List.take_append_drop,← he]
  rw [horig]
  by_cases hsmall : t < gs.length-n
  · have hmod : (n+t)%gs.length=n+t := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    rw [trajectory_append_left hd t (by rw [List.length_drop]; omega)]
    have hv := trajectory_append_right (v := gs.drop n) (ds := d) ha t
    simpa only [List.length_take,Nat.min_eq_left hn] using hv.symm
  · let j := t-(gs.length-n)
    have htj : t=(gs.length-n)+j := by unfold j; omega
    have hj : j < gs.length := by unfold j; omega
    have hmod : (n+t)%gs.length=j := by
      rw [show n+t=gs.length+j by unfold j; omega]
      simp [Nat.add_mod,Nat.mod_eq_of_lt hj]
    rw [hmod,htj]
    rw [show gs.length-n=(gs.drop n).length by simp,trajectory_append_right hd]
    rw [trajectory_append_left ha j (by rw [List.length_take,Nat.min_eq_left hn]; unfold j; omega)]

def rotatedSchedule (k phase : Nat) : List Bool := rotate (schedule k) (phase%(6*k))
def rotatedHistories (b k phase : Nat) : List (Nat × List Bool) :=
  (histories b k).map (rotateHistory b (schedule k) (phase%(6*k)))

theorem phase_bound (k phase : Nat) (hk : 0 < k) : phase%(6*k) ≤ (schedule k).length := by
  rw [schedule_length]
  have hp : 0 < 6*k := Nat.mul_pos (by decide) hk
  exact Nat.le_of_lt (Nat.mod_lt _ hp)

theorem rotatedSchedule_length (k phase : Nat) : (rotatedSchedule k phase).length=6*k := by
  rw [rotatedSchedule,rotate_length,schedule_length]

theorem rotatedSchedule_native (k phase : Nat) (hk : 0 < k) :
    rotatedSchedule k phase=(schedule k).rotateLeft phase := by
  have hh : ¬ 6*k ≤ 1 := by omega
  simp [rotatedSchedule,rotate,List.rotateLeft,hh,schedule_length]

theorem mem_rotatedHistories (b k phase : Nat) (hb : 2 ≤ b) (hk : 0 < k)
    (h : Nat × List Bool) :
    h ∈ rotatedHistories b k phase ↔ ClosedHistory b (rotatedSchedule k phase) h := by
  rw [rotatedHistories,List.mem_map]
  change (∃ a, a ∈ histories b k ∧ rotateHistory b (schedule k) (phase%(6*k)) a=h) ↔ _
  rw [rotatedSchedule,rotation_image_iff b hb (schedule k) _ (phase_bound k phase hk)]
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨a,(mem_histories b k hb hk a).mp ha,he.symm⟩
  · rintro ⟨a,ha,he⟩
    exact ⟨a,(mem_histories b k hb hk a).mpr ha,he.symm⟩

theorem rotatedHistories_nodup (b k phase : Nat) (hb : 2 ≤ b) (hk : 0 < k) :
    (rotatedHistories b k phase).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem (p := histories_nodup b k)
  intro a d ha hd hne he
  apply hne
  exact rotate_history_injective b (schedule k) (phase%(6*k)) (phase_bound k phase hk)
    a d ((mem_histories b k hb hk a).mp ha) ((mem_histories b k hb hk d).mp hd) he

theorem rotatedHistories_length (b k phase : Nat) :
    (rotatedHistories b k phase).length = if Allowed b then 4^k else 0 := by
  simp only [rotatedHistories,List.length_map,histories_length]

/-- The source's exact count for every temporal rotation, all integer bases
at least two, and all positive repetition counts. -/
theorem exact_rotated_history_count (b k phase : Nat) (hb : 2 ≤ b) (hk : 0 < k) :
    (rotatedHistories b k phase).Nodup ∧
      (∀ h, h ∈ rotatedHistories b k phase ↔ ClosedHistory b (rotatedSchedule k phase) h) ∧
      (rotatedHistories b k phase).length = if Allowed b then 4^k else 0 :=
  ⟨rotatedHistories_nodup b k phase hb hk,mem_rotatedHistories b k phase hb hk,
    rotatedHistories_length b k phase⟩

/-- Every rotated history has the corresponding rotated six-periodic
coefficient word. No additional coefficient orbit appears for larger k. -/
theorem rotated_history_coefficients (b k phase : Nat) (hb : 2 ≤ b) (hk : 0 < k)
    (h : Nat × List Bool) (hh : ClosedHistory b (rotatedSchedule k phase) h) :
    Allowed b ∧ ∀ t, t < 6*k → trajectory b (rotatedSchedule k phase) h.1 h.2 t =
      (coefficients b).getD ((phase+t)%6) 0 := by
  obtain ⟨a,ha,he⟩ := (rotation_image_iff b hb (schedule k) (phase%(6*k))
    (phase_bound k phase hk) h).mp hh
  obtain ⟨hbase,hcoeff⟩ := history_coefficients b k hb hk a ha
  refine ⟨hbase,?_⟩
  intro t ht
  rw [he]
  change trajectory b (rotate (schedule k) (phase%(6*k)))
    (rotateHistory b (schedule k) (phase%(6*k)) a).1
    (rotateHistory b (schedule k) (phase%(6*k)) a).2 t = _
  rw [rotated_trajectory b (schedule k) a ha _ (phase_bound k phase hk) t
    (by rwa [schedule_length])]
  rw [hcoeff _ (by rw [schedule_length]; exact Nat.mod_lt _ (Nat.mul_pos (by decide) hk))]
  congr 1
  rw [schedule_length]
  have hdiv : 6 ∣ 6*k := ⟨k,rfl⟩
  rw [Nat.mod_mod_of_dvd _ hdiv]
  rw [Nat.add_mod,Nat.mod_mod_of_dvd _ hdiv,← Nat.add_mod]

theorem rotated_history_exists_iff (b k phase : Nat) (hb : 2 ≤ b) (hk : 0 < k) :
    (∃ h, ClosedHistory b (rotatedSchedule k phase) h) ↔ Allowed b := by
  constructor
  · rintro ⟨h,hh⟩
    exact (rotated_history_coefficients b k phase hb hk h hh).1
  · intro ha
    let cs := encode b (List.replicate (2*k) false)
    have hr : Run b (schedule k) (entry b) cs (entry b) :=
      (repeated_loop_encoding b ha k cs).mpr ⟨List.replicate (2*k) false,by simp,rfl⟩
    have hp : 0 < entry b := by rcases ha with rfl | rfl | rfl <;> decide
    exact ⟨rotateHistory b (schedule k) (phase%(6*k)) (entry b,cs),
      rotate_history_closed b hb (schedule k) (entry b,cs) ⟨hp,hr⟩ _ (phase_bound k phase hk)⟩

end P196.PaperRepeated101100
