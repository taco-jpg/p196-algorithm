import P196.TemplateCertificates.ClosedWalkBound.Alternating

/-! Row multilinearity and the integer divisibility form of Cramer's rule. -/

namespace PaperClosedWalkBound

def sumOn {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | a::as, f => f a+sumOn as f

theorem sumOn_congr {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ a, a∈xs → f a=g a) : sumOn xs f=sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [sumOn,sumOn,h a (by simp),ih (fun b hb => h b (by simp [hb]))]

theorem sumOn_zero {α : Type} (xs : List α) : sumOn xs (fun _ => 0)=0 := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [sumOn,ih,Int.zero_add]

theorem sumOn_add {α : Type} (xs : List α) (f g : α → Int) :
    sumOn xs (fun a => f a+g a)=sumOn xs f+sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [sumOn,ih]; omega

theorem sumOn_scale {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    sumOn xs (fun a => c*f a)=c*sumOn xs f := by
  induction xs with
  | nil => simp only [sumOn,Int.mul_zero]
  | cons a as ih => simp only [sumOn,ih,Int.mul_add]

theorem sumOn_append {α : Type} (xs ys : List α) (f : α → Int) :
    sumOn (xs++ys) f=sumOn xs f+sumOn ys f := by
  induction xs with
  | nil => simp only [List.nil_append,sumOn,Int.zero_add]
  | cons a as ih => simp only [List.cons_append,sumOn,ih,Int.add_assoc]

theorem sumOn_single {α : Type} [DecidableEq α] (xs : List α)
    (hn : xs.Nodup) (j : α) (v : Int) :
    sumOn xs (fun i => if i=j then v else 0)=if j∈xs then v else 0 := by
  induction xs with
  | nil => simp [sumOn]
  | cons a as ih =>
    have hp := List.nodup_cons.mp hn
    rw [sumOn,ih hp.2]
    by_cases ha : a=j
    · subst a
      simp [hp.1]
    · by_cases hj : j∈as <;> simp [ha,hj,Ne.symm ha]

theorem det_congr {α β : Type} (A B : α → β → Int)
    (rs : List α) (cs : List β)
    (h : ∀ r, r∈rs → ∀ c, c∈cs → A r c=B r c) :
    det A rs cs=det B rs cs := by
  induction rs generalizing cs with
  | nil => rfl
  | cons r rs ih =>
    rw [det,det]
    rw [contract_congr_coeff (A r) (B r) _ cs
      (fun c hc => h r (by simp) c hc)]
    apply contract_congr_body
    intro pre c post he
    apply ih
    intro i hi j hj
    apply h i (by simp [hi]) j
    rw [he]
    simp only [List.mem_append,List.mem_cons] at hj ⊢
    exact hj.elim Or.inl (fun hh => Or.inr (Or.inr hh))

def detRows {β : Type} (rs : List (β → Int)) (cs : List β) : Int :=
  det (fun f c => f c) rs cs

theorem detRows_map {α β : Type} (A : α → β → Int)
    (rs : List α) (cs : List β) : detRows (rs.map A) cs=det A rs cs := by
  induction rs generalizing cs with
  | nil => rfl
  | cons r rs ih =>
    change contract (A r) (detRows (rs.map A)) cs=contract (A r) (det A rs) cs
    have hh : detRows (rs.map A)=det A rs := by funext ts; exact ih ts
    rw [hh]

theorem detRows_zero {β : Type} (pre post : List (β → Int)) (cs : List β) :
    detRows (pre++(fun _ => 0)::post) cs=0 := by
  induction pre generalizing cs with
  | nil => exact contract_zero_coeff _ cs
  | cons r pre ih =>
    change contract r (detRows (pre++(fun _ => 0)::post)) cs=0
    have hh : detRows (pre++(fun _ => 0)::post)=fun _ => 0 := by
      funext ts; exact ih ts
    rw [hh,contract_zero]

theorem detRows_add {β : Type} (pre post : List (β → Int))
    (f g : β → Int) (cs : List β) :
    detRows (pre++(fun c => f c+g c)::post) cs =
      detRows (pre++f::post) cs+detRows (pre++g::post) cs := by
  induction pre generalizing cs with
  | nil => exact contract_add_coeff f g _ cs
  | cons r pre ih =>
    change contract r (detRows (pre++(fun c => f c+g c)::post)) cs =
      contract r (detRows (pre++f::post)) cs+contract r (detRows (pre++g::post)) cs
    have hh : detRows (pre++(fun c => f c+g c)::post)=
        fun ts => detRows (pre++f::post) ts+detRows (pre++g::post) ts := by
      funext ts; exact ih ts
    rw [hh,contract_add]

theorem detRows_scale {β : Type} (pre post : List (β → Int))
    (f : β → Int) (k : Int) (cs : List β) :
    detRows (pre++(fun c => k*f c)::post) cs = k*detRows (pre++f::post) cs := by
  induction pre generalizing cs with
  | nil => exact contract_scale_coeff f _ k cs
  | cons r pre ih =>
    change contract r (detRows (pre++(fun c => k*f c)::post)) cs =
      k*contract r (detRows (pre++f::post)) cs
    have hh : detRows (pre++(fun c => k*f c)::post)=
        fun ts => k*detRows (pre++f::post) ts := by
      funext ts; exact ih ts
    rw [hh,contract_scale]

theorem detRows_congr_row {β : Type} (pre post : List (β → Int))
    (f g : β → Int) (cs : List β) (h : ∀ c, c∈cs → f c=g c) :
    detRows (pre++f::post) cs=detRows (pre++g::post) cs := by
  induction pre generalizing cs with
  | nil => exact contract_congr_coeff f g _ cs h
  | cons r pre ih =>
    change contract r (detRows (pre++f::post)) cs =
      contract r (detRows (pre++g::post)) cs
    apply contract_congr_body
    intro as c bs he
    apply ih
    intro j hj
    apply h j
    rw [he]
    simp only [List.mem_append,List.mem_cons] at hj ⊢
    exact hj.elim Or.inl (fun hh => Or.inr (Or.inr hh))

theorem detRows_sum {α β : Type} (pre post : List (β → Int))
    (is : List α) (f : α → β → Int) (x : α → Int) (cs : List β) :
    detRows (pre++(fun c => sumOn is (fun i => x i*f i c))::post) cs =
      sumOn is (fun i => x i*detRows (pre++f i::post) cs) := by
  induction is with
  | nil => simp only [sumOn,detRows_zero]
  | cons i is ih =>
    simp only [sumOn]
    rw [detRows_add,detRows_scale,ih]

theorem det_duplicate_insert {α β : Type} (A : α → β → Int)
    (pre post : List α) (i : α) (cs : List β) (h : i∈pre ∨ i∈post) :
    det A (pre++i::post) cs=0 := by
  rcases h with hp | ht
  · obtain ⟨a,b,he⟩ := List.append_of_mem hp
    rw [he,List.append_assoc,List.cons_append]
    exact det_repeat A a b post i cs
  · obtain ⟨a,b,he⟩ := List.append_of_mem ht
    rw [he]
    exact det_repeat A pre a b i cs

theorem detRows_combination {α β : Type} [DecidableEq α]
    (A : α → β → Int) (pre post : List α) (j : α)
    (x : α → Int) (cs : List β) (hn : (pre++j::post).Nodup) :
    detRows (pre.map A++(fun c => sumOn (pre++j::post) (fun i => x i*A i c))::
        post.map A) cs = x j*det A (pre++j::post) cs := by
  rw [detRows_sum]
  have ht (i : α) : detRows (pre.map A++A i::post.map A) cs =
      det A (pre++i::post) cs := by
    rw [←List.map_cons,←List.map_append,detRows_map]
  simp only [ht]
  rw [sumOn_congr _ _ (fun i => if i=j then x j*det A (pre++j::post) cs else 0)]
  · rw [sumOn_single _ hn,if_pos (by simp)]
  · intro i hi
    by_cases hij : i=j
    · subst i; simp
    · rw [if_neg hij,det_duplicate_insert A pre post i cs (by
        simpa only [List.mem_append,List.mem_cons,hij,false_or] using hi),Int.mul_zero]

theorem cramer_divisibility {α β : Type} [DecidableEq β]
    (A : α → β → Int) (rs : List α) (cs : List β)
    (x : β → Int) (b : α → Int) (q : Int)
    (hn : cs.Nodup) (he : ∀ r, r∈rs → sumOn cs (fun c => A r c*x c)=q*b r)
    (j : β) (hj : j∈cs) : q ∣ det A rs cs*x j := by
  obtain ⟨pre,post,hcs⟩ := List.append_of_mem hj
  subst cs
  let B : β → α → Int := fun c r => A r c
  have hc := detRows_combination B pre post j x rs hn
  have hr : detRows (pre.map B++
      (fun r => sumOn (pre++j::post) (fun c => x c*B c r))::post.map B) rs =
      q*detRows (pre.map B++b::post.map B) rs := by
    rw [detRows_congr_row _ _ _ (fun r => q*b r) rs (by
      intro r hr
      simpa only [B,Int.mul_comm] using he r hr),detRows_scale]
  have hd : det B (pre++j::post) rs=det A rs (pre++j::post) :=
    (det_transpose A rs (pre++j::post)).symm
  rw [hc,hd] at hr
  refine ⟨detRows (pre.map B++b::post.map B) rs,?_⟩
  simpa only [Int.mul_comm] using hr

end PaperClosedWalkBound
