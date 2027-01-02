import LastGrowthPump

set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Fusion196.CenteredNineLastGrowth
def cover (S T : List Nat) : Prop := ∀ n, n ∈ S → n ∈ T

def guard (t w mode : Nat) (S T : List Nat) : Bool :=
  S.all fun n => (edges t n w mode).all fun x => T.contains x

theorem cover_advance {t w mode : Nat} {S A B : List Nat}
    (h : cover S A) (g : guard t w mode A B = true) :
    cover (advance t w mode S) B := by
  intro x hx
  obtain ⟨n,hn,he⟩ := mem_advance.mp hx
  have ha := h n hn
  have gb := List.all_eq_true.mp g n ha
  exact List.contains_iff_mem.mp (List.all_eq_true.mp gb x he)

theorem cover_nil {xs : List Nat} (h : cover xs []) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons a as =>
    have he := h a (by simp)
    simp at he

def reject (t : Nat) (S : List Nat) : Bool :=
  S.all fun n => (edges t n 2 1).all fun z => (edges t z 10 2).isEmpty

theorem reject_of_cover {t r : Nat} {S : List Nat} (h : cover (iter t r) S)
    (g : reject t S = true) : accepted t r = false := by
  have hz : acceptedSet t r = [] := by
    apply cover_nil
    intro x hx
    obtain ⟨z,hz,hx⟩ := mem_advance.mp hx
    obtain ⟨n,hn,hz⟩ := mem_advance.mp hz
    have he := List.all_eq_true.mp (List.all_eq_true.mp g n (h n hn)) z hz
    rw [List.isEmpty_iff.mp he] at hx
    exact hx
  simp [accepted,hz]

theorem cover_self (xs : List Nat) : cover xs xs := by
  intro n h
  exact h

theorem iter_next_cover {t r : Nat} {A B : List Nat}
    (h : cover (iter t r) A) (g : guard t 9 0 A B = true) :
    cover (iter t (r+1)) B := cover_advance h g

def S2_0 : List Nat := [12138,12159,25578,25599]
theorem s2_0 : cover (iter 2 0) S2_0 := by
  have h : iter 2 0 = S2_0 := by decide
  rw [h]
  exact cover_self _

def S2_1 : List Nat := [3480,3501,5030,9240,9261,10790,16920,16941,18470,22680,22701,24230]
theorem guard2_1 : guard 2 9 0 S2_0 S2_1 = true := by decide
theorem s2_1 : cover (iter 2 1) S2_1 := iter_next_cover s2_0 guard2_1

def S2_2 : List Nat := [1009,2378,2399,4418,4439,6769,8138,8159,10178,10199,14449,15818,15839,17858,17879,20209,21578,21599,23618,23639]
theorem guard2_2 : guard 2 9 0 S2_1 S2_2 = true := by decide
theorem s2_2 : cover (iter 2 2) S2_2 := iter_next_cover s2_1 guard2_2

def S2_3 : List Nat := [4280,4301,5390,5640,5661,10040,10061,11150,11400,11421,13430,17720,17741,18830,19080,19101,23480,23501,24590,24840,24861]
theorem guard2_3 : guard 2 9 0 S2_2 S2_3 = true := by decide
theorem s2_3 : cover (iter 2 3) S2_3 := iter_next_cover s2_2 guard2_3

def S2_4 : List Nat := [2409,3778,3799,4049,8169,9538,9559,9809,15849,17218,17239,17489,21609,22978,22999,23249]
theorem guard2_4 : guard 2 9 0 S2_3 S2_4 = true := by decide
theorem s2_4 : cover (iter 2 4) S2_4 := iter_next_cover s2_3 guard2_4

def S2_5 : List Nat := [4320,4341,6030,6280,6301,10080,10101,11790,12040,12061,17760,17781,23520,23541,25230,25480,25501]
theorem guard2_5 : guard 2 9 0 S2_4 S2_5 = true := by decide
theorem s2_5 : cover (iter 2 5) S2_5 := iter_next_cover s2_4 guard2_5

def S2_6 : List Nat := [1769,3138,3159,3409,3769,5298,5319,7529,8898,8919,9169,9529,11058,11079,15209,16578,16599,16849,17209,18738,18759,20969,22338,22359,22609,22969,24498,24519]
theorem guard2_6 : guard 2 9 0 S2_5 S2_6 = true := by decide
theorem s2_6 : cover (iter 2 6) S2_6 := iter_next_cover s2_5 guard2_6

def S2_7 : List Nat := [4960,4981,6280,6301,10720,10741,12040,12061,13070,13320,13341,18400,18421,24160,24181,25480,25501]
theorem guard2_7 : guard 2 9 0 S2_6 S2_7 = true := by decide
theorem s2_7 : cover (iter 2 7) S2_7 := iter_next_cover s2_6 guard2_7

def S2_8 : List Nat := [1769,3129,3138,3159,3409,4658,4679,7529,8889,8898,8919,9169,10418,10439,15209,16569,16578,16599,16849,18098,18119,20969,22329,22338,22359,22609,23858,23879]
theorem guard2_8 : guard 2 9 0 S2_7 S2_8 = true := by decide
theorem s2_8 : cover (iter 2 8) S2_8 := iter_next_cover s2_7 guard2_8

def S2_9 : List Nat := [4960,4981,10720,10741,13070,13320,13341,18400,18421,24160,24181]
theorem guard2_9 : guard 2 9 0 S2_8 S2_9 = true := by decide
theorem s2_9 : cover (iter 2 9) S2_9 := iter_next_cover s2_8 guard2_9

def S2_10 : List Nat := [3129,4658,4679,8889,10418,10439,16569,18098,18119,22329,23858,23879]
theorem guard2_10 : guard 2 9 0 S2_9 S2_10 = true := by decide
theorem s2_10 : cover (iter 2 10) S2_10 := iter_next_cover s2_9 guard2_10

def S2_11 : List Nat := [13320,13341]
theorem guard2_11 : guard 2 9 0 S2_10 S2_11 = true := by decide
theorem s2_11 : cover (iter 2 11) S2_11 := iter_next_cover s2_10 guard2_11

def S2_12 : List Nat := []
theorem guard2_12 : guard 2 9 0 S2_11 S2_12 = true := by decide
theorem s2_12 : cover (iter 2 12) S2_12 := iter_next_cover s2_11 guard2_12

def S3_0 : List Nat := [48618,48639,102378,102399]
theorem s3_0 : cover (iter 3 0) S3_0 := by
  have h : iter 3 0 = S3_0 := by decide
  rw [h]
  exact cover_self _

def S3_1 : List Nat := [20120,20141,22950,43160,43181,45990,73880,73901,76710,96920,96941,99750]
theorem guard3_1 : guard 3 9 0 S3_0 S3_1 = true := by decide
theorem s3_1 : cover (iter 3 1) S3_1 := iter_next_cover s3_0 guard3_1

def S3_2 : List Nat := [15089,17738,17759,21698,21719,38129,40778,40799,44738,44759,68849,71498,71519,75458,75479,91889,94538,94559,98498,98519]
theorem guard3_2 : guard 3 9 0 S3_1 S3_2 = true := by decide
theorem s3_2 : cover (iter 3 2) S3_2 := iter_next_cover s3_1 guard3_2

def S3_3 : List Nat := [21560,21581,44600,44621,50550,53720,53741,75320,75341,98360,98381]
theorem guard3_3 : guard 3 9 0 S3_2 S3_3 = true := by decide
theorem s3_3 : cover (iter 3 3) S3_3 := iter_next_cover s3_2 guard3_3

def S3_4 : List Nat := [209,53969,77009]
theorem guard3_4 : guard 3 9 0 S3_3 S3_4 = true := by decide
theorem s3_4 : cover (iter 3 4) S3_4 := iter_next_cover s3_3 guard3_4

def S3_5 : List Nat := []
theorem guard3_5 : guard 3 9 0 S3_4 S3_5 = true := by decide
theorem s3_5 : cover (iter 3 5) S3_5 := iter_next_cover s3_4 guard3_5

def S4_0 : List Nat := [194538,194559,409578,409599]
theorem s4_0 : cover (iter 4 0) S4_0 := by
  have h : iter 4 0 = S4_0 := by decide
  rw [h]
  exact cover_self _

def S4_1 : List Nat := [91800,91821,183960,183981,189350,306840,306861,399000,399021,404390]
theorem guard4_1 : guard 4 9 0 S4_0 S4_1 = true := by decide
theorem s4_1 : cover (iter 4 1) S4_1 := iter_next_cover s4_0 guard4_1

def S4_2 : List Nat := [81649,86858,86879,173809,179018,179039,296689,301898,301919,388849,394058,394079]
theorem guard4_2 : guard 4 9 0 S4_1 S4_2 = true := by decide
theorem s4_2 : cover (iter 4 2) S4_2 := iter_next_cover s4_1 guard4_2

def S4_3 : List Nat := [5990,202200,202221,221030,313190]
theorem guard4_3 : guard 4 9 0 S4_2 S4_3 = true := by decide
theorem s4_3 : cover (iter 4 3) S4_3 := iter_next_cover s4_2 guard4_3

def S4_4 : List Nat := [92049,212898,212919,307089]
theorem guard4_4 : guard 4 9 0 S4_3 S4_4 = true := by decide
theorem s4_4 : cover (iter 4 4) S4_4 := iter_next_cover s4_3 guard4_4

def S4_5 : List Nat := []
theorem guard4_5 : guard 4 9 0 S4_4 S4_5 = true := by decide
theorem s4_5 : cover (iter 4 5) S4_5 := iter_next_cover s4_4 guard4_5

theorem dead2 : iter 2 12 = [] := cover_nil s2_12
theorem dead3 : iter 3 5 = [] := cover_nil s3_5
theorem dead4 : iter 4 5 = [] := cover_nil s4_5

theorem early9 : accepted 2 9 = false := reject_of_cover s2_9 (by decide)
theorem early10 : accepted 2 10 = false := reject_of_cover s2_10 (by decide)
theorem early11 : accepted 2 11 = false := reject_of_cover s2_11 (by decide)

theorem empty_from {t n : Nat} (h : iter t n = []) (k : Nat) :
    iter t (n+k) = [] := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    change advance t 9 0 (iter t (n+k)) = []
    rw [ih] <;> rfl

theorem accept_false_of_empty {t r : Nat} (h : iter t r = []) :
    accepted t r = false := by
  unfold accepted acceptedSet
  rw [h] <;> rfl

theorem excluded_two_to_four (t r : Nat) (ht : 2 ≤ t ∧ t ≤ 4)
    (hr : 9 ≤ r) : accepted t r = false := by
  have b : t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases b with h | h | h
  · subst t
    by_cases hh : 12 ≤ r
    · have e : r=12+(r-12) := by omega
      rw [e]
      exact accept_false_of_empty (empty_from dead2 _)
    · have e : r=9 ∨ r=10 ∨ r=11 := by omega
      rcases e with e | e | e
      · subst r
        exact early9
      · subst r
        exact early10
      · subst r
        exact early11
  · subst t
    have e : r=5+(r-5) := by omega
    rw [e]
    exact accept_false_of_empty (empty_from dead3 _)
  · subst t
    have e : r=5+(r-5) := by omega
    rw [e]
    exact accept_false_of_empty (empty_from dead4 _)

end Fusion196.CenteredNineLastGrowth

#print axioms Fusion196.CenteredNineLastGrowth.excluded_two_to_four
