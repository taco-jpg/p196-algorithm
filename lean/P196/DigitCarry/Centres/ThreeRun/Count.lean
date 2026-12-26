import P196.DigitCarry.Centres.ThreeRun.Normalize

/-! The number of maximal nonempty constant runs in a complete finite word. -/

namespace PaperThreeRun

def runCount : List Nat → Nat
  | [] => 0
  | [_] => 1
  | a::b::xs => runCount (b::xs) + if a=b then 0 else 1

theorem runCount_cons (a : Nat) (xs : List Nat) :
    runCount (a::xs) = runCount xs + if xs.head? = some a then 0 else 1 := by
  cases xs with
  | nil => simp [runCount]
  | cons b xs =>
    by_cases he : a=b
    · subst b; simp [runCount]
    · simp [runCount,he,Ne.symm he]

theorem runCount_pos (a : Nat) (xs : List Nat) : 0 < runCount (a::xs) := by
  induction xs generalizing a with
  | nil => simp [runCount]
  | cons b xs ih =>
    rw [runCount]
    have h := ih b
    split <;> omega

theorem runCount_zero_iff (xs : List Nat) : runCount xs = 0 ↔ xs=[] := by
  cases xs with
  | nil => simp [runCount]
  | cons a xs =>
    have h := runCount_pos a xs
    simp only [List.cons_ne_nil,iff_false]
    omega

theorem runCount_same (a : Nat) (xs : List Nat) :
    runCount (a::a::xs) = runCount (a::xs) := by simp [runCount]

theorem runCount_replicate_succ_append (a m : Nat) (xs : List Nat) :
    runCount (List.replicate (m+1) a ++ xs) = runCount (a::xs) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append]
    have he : List.replicate (m+1) a ++ xs = a :: (List.replicate m a ++ xs) := by
      simp [List.replicate_succ]
    rw [he,runCount_same]
    exact ih

theorem runCount_replicate (a m : Nat) :
    runCount (List.replicate m a) = if m=0 then 0 else 1 := by
  cases m with
  | zero => rfl
  | succ m =>
    have h := runCount_replicate_succ_append a m []
    simpa [runCount] using h

theorem runCount_replicate_append (a m : Nat) (xs : List Nat) :
    runCount (List.replicate m a ++ xs) =
      if m=0 then runCount xs else runCount xs + if xs.head? = some a then 0 else 1 := by
  cases m with
  | zero => simp
  | succ m => simp [runCount_replicate_succ_append,runCount_cons]

/-- Distinct adjacent blocks add one maximal run, even when the tail
contains repeated labels farther from the boundary. -/
theorem runCount_separated (a b m : Nat) (xs : List Nat)
    (hm : 0<m) (hab : a≠b) :
    runCount (List.replicate m a ++ b::xs) = runCount (b::xs)+1 := by
  rw [runCount_replicate_append,if_neg (by omega)]
  simp [Ne.symm hab]

theorem first_run_unique (a m n : Nat) (xs ys : List Nat)
    (hx : xs.head? ≠ some a) (hy : ys.head? ≠ some a)
    (he : List.replicate m a ++ xs = List.replicate n a ++ ys) :
    m=n ∧ xs=ys := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨rfl,he⟩
    | succ n =>
      have hh := congrArg List.head? he
      simp only [List.replicate_zero,List.nil_append,List.replicate_succ,
        List.cons_append,List.head?_cons] at hh
      exact False.elim (hx hh)
  | succ m ih =>
    cases n with
    | zero =>
      have hh := congrArg List.head? he
      simp only [List.replicate_zero,List.nil_append,List.replicate_succ,
        List.cons_append,List.head?_cons] at hh
      exact False.elim (hy hh.symm)
    | succ n =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq] at he
      obtain ⟨hmn,hxy⟩ := ih n he.2
      exact ⟨by omega,hxy⟩

theorem runCount_append_singleton (xs : List Nat) (a : Nat) :
    runCount (xs++[a]) = runCount xs + if xs.getLast?=some a then 0 else 1 := by
  induction xs with
  | nil => simp [runCount]
  | cons b xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append,List.nil_append,runCount,List.getLast?_cons,List.getLast?_nil]
      split <;> simp_all
    | cons c xs =>
      simp only [List.cons_append,runCount] at ih ⊢
      have hl : (b::c::xs).getLast?=(c::xs).getLast? := by simp
      rw [hl]
      omega

theorem runCount_reverse (xs : List Nat) : runCount xs.reverse=runCount xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons,runCount_append_singleton,ih,List.getLast?_reverse,runCount_cons]

abbrev Run := Nat × Nat

def expand : List Run → List Nat
  | [] => []
  | (a,m)::rs => List.replicate m a ++ expand rs

def Reduced : List Run → Prop
  | [] => True
  | (a,m)::rs => 0<m ∧ (expand rs).head? ≠ some a ∧ Reduced rs

def Positive (rs : List Run) : Prop := ∀ r ∈ rs, 0<r.2

theorem expand_head (a m : Nat) (rs : List Run) (hm : 0<m) :
    (expand ((a,m)::rs)).head?=some a := by
  cases m with
  | zero => omega
  | succ m => simp [expand,List.replicate_succ]

theorem reduced_positive (rs : List Run) (hr : Reduced rs) : Positive rs := by
  induction rs with
  | nil => simp [Positive]
  | cons r rs ih =>
    rcases r with ⟨a,m⟩
    intro s hs
    simp only [List.mem_cons] at hs
    rcases hs with hs | hs
    · subst s; exact hr.1
    · exact ih hr.2.2 s hs

theorem runCount_expand_le (rs : List Run) (hp : Positive rs) :
    runCount (expand rs) ≤ rs.length := by
  induction rs with
  | nil => simp [expand,runCount]
  | cons r rs ih =>
    rcases r with ⟨a,m⟩
    have hm := hp (a,m) (by simp)
    have hs : Positive rs := fun s hs => hp s (by simp [hs])
    have hh := ih hs
    rw [expand,runCount_replicate_append,if_neg (by omega)]
    simp only [List.length_cons]
    split <;> omega

theorem runCount_expand_eq_iff (rs : List Run) (hp : Positive rs) :
    runCount (expand rs)=rs.length ↔ Reduced rs := by
  induction rs with
  | nil => simp [expand,runCount,Reduced]
  | cons r rs ih =>
    rcases r with ⟨a,m⟩
    have hm := hp (a,m) (by simp)
    have hs : Positive rs := fun s hs => hp s (by simp [hs])
    have hle := runCount_expand_le rs hs
    have heq := ih hs
    rw [expand,runCount_replicate_append,if_neg (by omega)]
    simp only [List.length_cons,Reduced]
    constructor
    · intro he
      have hn : (expand rs).head? ≠ some a := by
        intro hz
        rw [if_pos hz] at he
        omega
      rw [if_neg hn] at he
      exact ⟨hm,hn,heq.mp (by omega)⟩
    · rintro ⟨_,hn,hr⟩
      rw [if_neg hn,heq.mpr hr]

theorem runCount_expand (rs : List Run) (hr : Reduced rs) :
    runCount (expand rs)=rs.length :=
  (runCount_expand_eq_iff rs (reduced_positive rs hr)).mpr hr

theorem reduced_exists (xs : List Nat) : ∃ rs, Reduced rs ∧ expand rs=xs := by
  induction xs using List.replicateRecOn with
  | h0 => exact ⟨[],True.intro,rfl⟩
  | hr a m hm =>
    exact ⟨[(a,m)],⟨hm,by simp [expand],True.intro⟩,by simp [expand]⟩
  | hi a b m xs hab hm ih =>
    obtain ⟨rs,hr,he⟩ := ih
    refine ⟨(a,m)::rs,⟨hm,?_,hr⟩,?_⟩
    · rw [he]
      simp [Ne.symm hab]
    · simp [expand,he]

theorem expand_append (rs ss : List Run) : expand (rs++ss)=expand rs++expand ss := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨a,m⟩
    simp [expand,ih,List.append_assoc]

theorem expand_reverse (rs : List Run) : expand rs.reverse=(expand rs).reverse := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨a,m⟩
    simp [List.reverse_cons,expand_append,expand,ih,List.reverse_append]

theorem reduced_reverse (rs : List Run) (hr : Reduced rs) : Reduced rs.reverse := by
  have hp : Positive rs.reverse := by
    intro r hm
    exact reduced_positive rs hr r (List.mem_reverse.mp hm)
  apply (runCount_expand_eq_iff rs.reverse hp).mp
  rw [expand_reverse,runCount_reverse,runCount_expand rs hr,List.length_reverse]

/-- Positive lengths and distinct adjacent labels make the maximal-run
decomposition unique, including its actual lengths. -/
theorem reduced_unique (rs ss : List Run) (hr : Reduced rs) (hs : Reduced ss)
    (he : expand rs=expand ss) : rs=ss := by
  induction rs generalizing ss with
  | nil =>
    cases ss with
    | nil => rfl
    | cons s ss =>
      rcases s with ⟨b,n⟩
      have hh := congrArg List.head? he
      rw [expand_head b n ss hs.1] at hh
      contradiction
  | cons r rs ih =>
    rcases r with ⟨a,m⟩
    cases ss with
    | nil =>
      have hh := congrArg List.head? he
      rw [expand_head a m rs hr.1] at hh
      contradiction
    | cons s ss =>
      rcases s with ⟨b,n⟩
      have hh := congrArg List.head? he
      rw [expand_head a m rs hr.1,expand_head b n ss hs.1] at hh
      have hab : a=b := Option.some.inj hh
      subst b
      obtain ⟨hmn,hrs⟩ := first_run_unique a m n (expand rs) (expand ss) hr.2.1 hs.2.1 he
      subst n
      rw [ih ss hr.2.2 hs.2.2 hrs]

theorem symmetric_reduced (xs : List Nat) (hs : xs.reverse=xs)
    (rs : List Run) (hr : Reduced rs) (he : expand rs=xs) : rs.reverse=rs := by
  apply reduced_unique _ _ (reduced_reverse rs hr) hr
  rw [expand_reverse,he,hs]

theorem runCount_three (a b u v : Nat) (hu : 0<u) (hv : 0<v) (hab : a≠b) :
    runCount (three a b u v)=3 := by
  let rs : List Run := [(a,u),(b,v),(a,u)]
  have hr : Reduced rs := by
    refine ⟨hu,?_,hv,?_,hu,?_,True.intro⟩
    · rw [expand_head b v [(a,u)] hv]
      simp [Ne.symm hab]
    · rw [expand_head a u [] hu]
      simp [hab]
    · simp [expand]
  have h := runCount_expand rs hr
  simpa [rs,expand,three] using h

/-- A symmetric nonempty word with fewer than five runs has exactly
one run or the literal three-run form with equal outer lengths. -/
theorem symmetric_small_shape (xs : List Nat) (hne : xs≠[])
    (hs : xs.reverse=xs) (hc : runCount xs≤4) :
    (∃ a L, 0<L ∧ xs=List.replicate L a) ∨
      ∃ a b u v, 0<u ∧ 0<v ∧ a≠b ∧ xs=three a b u v := by
  obtain ⟨rs,hr,he⟩ := reduced_exists xs
  have hlen : rs.length≤4 := by rw [← runCount_expand rs hr,he]; exact hc
  have hsym := symmetric_reduced xs hs rs hr he
  cases rs with
  | nil => exact False.elim (hne he.symm)
  | cons r rs =>
    rcases r with ⟨a,u⟩
    cases rs with
    | nil =>
      left
      refine ⟨a,u,hr.1,?_⟩
      simpa [expand] using he.symm
    | cons r rs =>
      rcases r with ⟨b,v⟩
      have hab : a≠b := by
        have hn := hr.2.1
        rw [expand_head b v rs hr.2.2.1] at hn
        intro hab
        exact hn (by rw [hab])
      cases rs with
      | nil =>
        have hh := congrArg List.head? hsym
        simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
          List.head?_cons,Option.some.injEq,Prod.mk.injEq] at hh
        exact False.elim (hab hh.1.symm)
      | cons r rs =>
        rcases r with ⟨c,w⟩
        cases rs with
        | nil =>
          have hh := congrArg List.head? hsym
          simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
            List.head?_cons,Option.some.injEq,Prod.mk.injEq] at hh
          obtain ⟨rfl,rfl⟩ := hh
          right
          refine ⟨a,b,u,v,hr.1,hr.2.2.1,hab,?_⟩
          simpa [expand,three] using he.symm
        | cons r rs =>
          rcases r with ⟨d,z⟩
          have hrs : rs=[] := by
            cases rs with
            | nil => rfl
            | cons r rs => simp at hlen
          subst rs
          have hh := congrArg (fun rs : List Run => rs.drop 1 |>.head?) hsym
          simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
            List.cons_append,List.drop_succ_cons,List.drop_zero,List.head?_cons,
            Option.some.injEq,Prod.mk.injEq] at hh
          have hn := hr.2.2.2.1
          rw [expand_head c w [(d,z)] hr.2.2.2.2.1] at hn
          exact False.elim (hn (by rw [hh.1]))

theorem symmetric_small_count (xs : List Nat) (hne : xs≠[])
    (hs : xs.reverse=xs) (hc : runCount xs≤4) : runCount xs=1 ∨ runCount xs=3 := by
  rcases symmetric_small_shape xs hne hs hc with ⟨a,L,hL,rfl⟩ | ⟨a,b,u,v,hu,hv,hab,rfl⟩
  · left
    rw [runCount_replicate,if_neg (by omega)]
  · right
    exact runCount_three a b u v hu hv hab

end PaperThreeRun
