import Lean
namespace Fusion196.ResidueNinetyNineBorrow
set_option autoImplicit false
set_option warningAsError true

def val : List Int → Int
  | [] => 0
  | a :: as => a + 10 * val as
def revVal : List Int → Int
  | [] => 0
  | a :: as => a * (10 : Int) ^ as.length + revVal as
def diffDigits (p q b : Int) : List Int → List Int → List Int
  | d :: ds, c :: cs => (p-d-b+10*c) :: diffDigits q d c ds cs
  | _, _ => []

theorem diff_length (p q b : Int) (ds bs : List Int) (h : ds.length=bs.length) :
    (diffDigits p q b ds bs).length=ds.length := by
  induction ds generalizing p q b bs with
  | nil => cases bs <;> simp [diffDigits] at *
  | cons d ds ih =>
    cases bs with
    | nil => simp at h
    | cons c cs =>
      simp only [List.length_cons] at h ⊢
      simp only [diffDigits,List.length_cons]
      rw [ih q d c cs (by omega)]

theorem val_diff (p q b e g f : Int) (ds bs : List Int) (h : ds.length=bs.length) :
    val (diffDigits p q b (ds++[e,0]) (bs++[g,f])) =
      99*val (ds++[e,0])+p+10*q-b+(10:Int)^(ds.length+2)*(f-e) := by
  induction ds generalizing p q b bs with
  | nil =>
    cases bs with
    | nil => simp [diffDigits,val]; omega
    | cons c cs => simp at h
  | cons d ds ih =>
    cases bs with
    | nil => simp at h
    | cons c cs =>
      have hl : ds.length=cs.length := by simpa using h
      simp only [List.cons_append,diffDigits,val,List.length_cons]
      rw [ih q d c cs hl]
      simp only [show ds.length+1+2=ds.length+2+1 by omega, Int.pow_succ,
        Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      omega

theorem rev_diff (p q b e g f : Int) (ds bs : List Int) (h : ds.length=bs.length) :
    revVal (diffDigits p q b (ds++[e,0]) (bs++[g,f])) =
      (p-b)*(10:Int)^(ds.length+1)+q*(10:Int)^ds.length
      -99*revVal ds-10*e+990*revVal bs+99*g+10*f := by
  induction ds generalizing p q b bs with
  | nil =>
    cases bs with
    | nil => simp [diffDigits,revVal]; omega
    | cons c cs => simp at h
  | cons d ds ih =>
    cases bs with
    | nil => simp at h
    | cons c cs =>
      have hl : ds.length=cs.length := by simpa using h
      have ht := diff_length q d c (ds++[e,0]) (cs++[g,f]) (by simp [hl])
      simp only [List.cons_append,diffDigits,revVal,List.length_cons]
      rw [ih q d c cs hl, ht]
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
      simp only [← hl,show ds.length+1+1=ds.length+2 by omega,
        Int.pow_succ]
      simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.mul_assoc,
        Int.mul_comm,Int.mul_left_comm]
      have hD99 : d * ((10:Int)^ds.length * 99) = 99 * (d * (10:Int)^ds.length) := by
        rw [Int.mul_comm ((10:Int)^ds.length) 99,Int.mul_left_comm]
      have hD100 : d * (10 * (10 * (10:Int)^ds.length)) = 100 * (d * (10:Int)^ds.length) := by
        rw [← Int.mul_assoc 10 10 ((10:Int)^ds.length)]
        change d * (100 * (10:Int)^ds.length) = 100 * (d * (10:Int)^ds.length)
        rw [Int.mul_left_comm]
      have hC990 : c * ((10:Int)^ds.length * 990) = 990 * (c * (10:Int)^ds.length) := by
        rw [Int.mul_comm ((10:Int)^ds.length) 990,Int.mul_left_comm]
      have hC1000 : c * (10 * (10 * (10 * (10:Int)^ds.length))) = 1000 * (c * (10:Int)^ds.length) := by
        rw [← Int.mul_assoc 10 10 (10 * (10:Int)^ds.length)]
        rw [← Int.mul_assoc (10*10) 10 ((10:Int)^ds.length)]
        change c * (1000 * (10:Int)^ds.length) = 1000 * (c * (10:Int)^ds.length)
        rw [Int.mul_left_comm]
      have hC10 : c * (10 * (10:Int)^ds.length) = 10 * (c * (10:Int)^ds.length) := by
        rw [Int.mul_left_comm]
      simp only [hD99,hD100,hC990,hC1000,hC10]
      omega

theorem quotient_identity (ds bs : List Int) (e g : Int) (h : ds.length=bs.length) :
    val (diffDigits 0 0 0 (ds++[e,0]) (bs++[g,e])) =
      99*val (ds++[e,0]) ∧
    revVal (diffDigits 0 0 0 (ds++[e,0]) (bs++[g,e])) =
      99*(10*revVal bs+g-revVal ds) := by
  constructor
  · rw [val_diff 0 0 0 e g e ds bs h]; simp
  · rw [rev_diff 0 0 0 e g e ds bs h]
    simp only [Int.zero_sub,Int.zero_mul]
    omega

def borrowNext (p b d : Int) : Int := if p<d+b then 1 else 0
def Digit (d : Int) : Prop := 0≤d ∧ d≤9
theorem borrow_range (p b d : Int) (hp : Digit p) (hb : 0≤b ∧ b≤1) (hd : Digit d) :
    Digit (p-d-b+10*borrowNext p b d) := by
  simp only [Digit,borrowNext] at *
  split <;> omega
theorem borrowNext_bit (p b d : Int) : 0≤borrowNext p b d ∧ borrowNext p b d≤1 := by
  simp only [borrowNext]; split <;> omega
def borrowAfter (p q b : Int) : List Int → List Int
  | [] => []
  | d::ds => let c := borrowNext p b d
             c::borrowAfter q d c ds
theorem borrowAfter_length (p q b : Int) (ds : List Int) :
    (borrowAfter p q b ds).length=ds.length := by
  induction ds generalizing p q b with
  | nil => rfl
  | cons d ds ih => simp [borrowAfter,ih]
theorem generated_digits (p q b : Int) (hp : Digit p) (hq : Digit q) (hb : 0≤b ∧ b≤1)
    (ds : List Int) (hd : ∀ d∈ds,Digit d) :
    ∀ x∈diffDigits p q b ds (borrowAfter p q b ds),Digit x := by
  induction ds generalizing p q b with
  | nil => simp [diffDigits,borrowAfter]
  | cons d ds ih =>
    have hD := hd d (by simp)
    have hc := borrowNext_bit p b d
    have ht : ∀ x∈ds,Digit x := by
      intro x hx
      exact hd x (List.mem_cons_of_mem d hx)
    simp only [borrowAfter,diffDigits,List.mem_cons]
    intro x hx
    rcases hx with h | h
    · subst x
      exact borrow_range p b d hp hb hD
    · exact ih q d (borrowNext p b d) hq hD hc ht x h
theorem val_range (ds : List Int) (h : ∀ d∈ds, Digit d) :
    0≤val ds ∧ val ds<(10:Int)^ds.length := by
  induction ds with
  | nil => simp [val]
  | cons d ds ih =>
    have hd := h d (by simp)
    have ht := ih (by intro x hx; exact h x (List.mem_cons_of_mem d hx))
    simp only [Digit] at hd
    simp only [val,List.length_cons,Int.pow_succ]
    omega
theorem split_last {α : Type} (xs : List α) (h : xs≠[]) :
    ∃ ys x,xs=ys++[x] := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨[],a,rfl⟩
    | cons b bs =>
      obtain ⟨ys,x,he⟩ := ih (by simp)
      exact ⟨a::ys,x,by rw [List.cons_append,he]⟩
theorem generated_quotient (ds : List Int) (e : Int)
    (hd : ∀ d∈ds++[e,0],Digit d)
    (hn : 0≤99*val (ds++[e,0]) ∧ 99*val (ds++[e,0])<(10:Int)^(ds.length+2)) :
    ∃ bs : List Int, ∃ g : Int, bs.length=ds.length ∧
      borrowAfter 0 0 0 (ds++[e,0])=bs++[g,e] ∧
      val (diffDigits 0 0 0 (ds++[e,0]) (borrowAfter 0 0 0 (ds++[e,0]))) =
        99*val (ds++[e,0]) ∧
      revVal (diffDigits 0 0 0 (ds++[e,0]) (borrowAfter 0 0 0 (ds++[e,0]))) =
        99*(10*revVal bs+g-revVal ds) := by
  have bl := borrowAfter_length 0 0 0 (ds++[e,0])
  have hne : borrowAfter 0 0 0 (ds++[e,0])≠[] := by
    intro h
    rw [h] at bl
    simp at bl
  obtain ⟨zs,f,hz⟩ := split_last _ hne
  rw [hz] at bl
  have hzne : zs≠[] := by
    intro h
    rw [h] at bl
    simp at bl
  obtain ⟨bs,g,hb⟩ := split_last zs hzne
  rw [hb] at hz bl
  have hlen : bs.length=ds.length := by simp at bl; omega
  have hgd := generated_digits 0 0 0 (by simp [Digit]) (by simp [Digit]) (by decide) (ds++[e,0]) hd
  have hr := val_range _ hgd
  have hdl := diff_length 0 0 0 (ds++[e,0]) (borrowAfter 0 0 0 (ds++[e,0]))
    (by rw [borrowAfter_length])
  have hz' : borrowAfter 0 0 0 (ds++[e,0])=bs++[g,f] := by simpa only [List.append_assoc] using hz
  rw [hdl,hz',val_diff 0 0 0 e g f ds bs hlen.symm] at hr
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at hr
  change 0 ≤ 99*val (ds++[e,0])+0+10*0-0+(10:Int)^(ds.length+2)*(f-e) ∧
    99*val (ds++[e,0])+0+10*0-0+(10:Int)^(ds.length+2)*(f-e)<(10:Int)^(ds.length+2) at hr
  have hpow : 0≤(10:Int)^(ds.length+2) := Int.pow_nonneg (by decide)
  have hef : f=e := by
    by_cases h : f=e
    · exact h
    · by_cases hlt : f<e
      · have hm := Int.mul_le_mul_of_nonneg_left (show f-e≤-1 by omega) hpow
        simp at hm
        omega
      · have hm := Int.mul_le_mul_of_nonneg_left (show 1≤f-e by omega) hpow
        simp at hm
        omega
  subst f
  refine ⟨bs,g,hlen,hz',?_,?_⟩
  · rw [hz']; exact (quotient_identity ds bs e g hlen.symm).1
  · rw [hz']; exact (quotient_identity ds bs e g hlen.symm).2
#print axioms generated_quotient
#print axioms quotient_identity
#print axioms borrow_range
end Fusion196.ResidueNinetyNineBorrow
