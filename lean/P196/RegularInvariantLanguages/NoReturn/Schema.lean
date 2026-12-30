import P196.RegularInvariantLanguages.RegularFamilies.Decimal

/-! Finite literal digit rows with two variable runs. Balancing moves only
displayed run digits across fixed block boundaries; it changes no word. -/

namespace PaperRegularNoReturn

open Agent120.Neutral PaperRegularFamily

structure Row where
  low : List Nat
  x : Nat
  middle : List Nat
  y : Nat
  high : List Nat
  cut : Nat
deriving DecidableEq

def Row.word (a : Row) (r : Nat) : List Nat :=
  band a.low a.x a.middle a.y a.high (r-a.cut)

def Row.balance (a : Row) : Row :=
  let k := a.high.length-a.low.length
  ⟨a.low++List.replicate k a.x,a.x,a.middle++List.replicate k a.y,
    a.y,a.high,a.cut+k⟩

theorem band_split (L C R : List Nat) (x y k n : Nat) :
    band L x C y R (k+n)=
      band (L++List.replicate k x) x (C++List.replicate k y) y R n := by
  unfold band
  rw [←List.replicate_append_replicate,←List.replicate_append_replicate]
  simp only [List.append_assoc]

theorem balance_word (a : Row) (r : Nat) (hr : a.balance.cut≤r) :
    a.balance.word r=a.word r := by
  have he : r-a.cut=(a.high.length-a.low.length)+(r-(a.cut+(a.high.length-a.low.length))) := by
    change a.cut+(a.high.length-a.low.length)≤r at hr
    omega
  unfold Row.word Row.balance
  dsimp only
  rw [he,band_split]

def Row.loQ (a : Row) : List Nat := List.zipWith (·+·) a.low a.high.reverse
def Row.midQ (a : Row) : List Nat := pairs a.middle
def Row.hiQ (a : Row) : List Nat := List.zipWith (·+·) a.high a.low.reverse
def Row.e (a : Row) : Nat := (norm 10 a.loQ 0).2
def Row.f (a : Row) : Nat := (norm 10 a.midQ a.e).2
def Row.g (a : Row) : Nat := (norm 10 a.hiQ a.f).2
def Row.outL (a : Row) : List Nat := (norm 10 a.loQ 0).1
def Row.outC (a : Row) : List Nat := (norm 10 a.midQ a.e).1
def Row.outR (a : Row) : List Nat := (norm 10 a.hiQ a.f).1
def Row.u (a : Row) : Nat := 9*(1-a.e)
def Row.v (a : Row) : Nat := 9*(1-a.f)

def Edge (a b : Row) : Prop :=
  a.low.length=a.high.length ∧ a.x+a.y=9 ∧ a.e≤1 ∧ a.f≤1 ∧ a.g≤1 ∧
    b.cut=a.cut+a.g ∧ b.x=a.u ∧ b.y=a.v ∧
    b.low=a.outL++List.replicate a.g a.u ∧
    b.middle=a.outC++List.replicate a.g a.v ∧
    b.high=a.outR++(if a.g=0 then [] else [a.g])

theorem row_pairs (a : Row) (r : Nat) (hl : a.low.length=a.high.length) :
    pairs (a.word r)=band a.loQ (a.x+a.y) a.midQ (a.y+a.x) a.hiQ (r-a.cut) :=
  pairs_band _ _ _ _ _ _ hl

theorem row_norm (a : Row) (r : Nat) (hl : a.low.length=a.high.length)
    (hs : a.x+a.y=9) (he : a.e≤1) (hf : a.f≤1) :
    norm 10 (pairs (a.word r)) 0=
      (band a.outL a.u a.outC a.v a.outR (r-a.cut),a.g) := by
  rw [row_pairs a r hl,hs,show a.y+a.x=9 by omega]
  exact norm_neutral_band 10 (r-a.cut) a.e a.f a.g _ _ _ _ _ _ (by omega) he hf rfl rfl rfl

theorem band_append_pump (L C R : List Nat) (x y n : Nat) :
    band L x C y R (n+1)++[1]=band (L++[x]) x (C++[y]) y (R++[1]) n := by
  have h := band_split L C R x y 1 n
  rw [show n+1=1+n by omega,h]
  simp only [List.replicate_succ,List.replicate_zero,List.cons_append,List.nil_append,
    band,List.append_assoc]

/-- A checked finite edge is an exact whole-word normalization at every
allowed run length. Its overflow and run decrement are actual carries. -/
theorem edge_word_step (a b : Row) (h : Edge a b) (r : Nat) (hr : b.cut≤r) :
    wordStep 10 (a.word r)=b.word r := by
  have hn := row_norm a r h.1 h.2.1 h.2.2.1 h.2.2.2.1
  have hg := h.2.2.2.2.1
  rcases h.2.2.2.2.2 with ⟨hcut,hx,hy,hL,hC,hR⟩
  by_cases hz : a.g=0
  · have he : b.cut=a.cut := by simpa [hz] using hcut
    rw [wordStep,fullNorm_of_zero 10 _ _ (by simpa [hz] using hn)]
    simp only [Row.word,he,hx,hy,hL,hC,hR,hz,List.replicate_zero,List.append_nil,if_true]
  · have ho : a.g=1 := by omega
    have he : r-a.cut=(r-b.cut)+1 := by omega
    rw [wordStep,fullNorm_of_one 10 _ _ (by simpa [ho] using hn),he,band_append_pump]
    simp only [Row.word,hx,hy,hL,hC,hR,ho,List.replicate_succ,List.replicate_zero,
      show ¬(1:Nat)=0 by omega,if_false]

theorem row_canonical (a : Row) (r : Nat)
    (hL : ∀ d∈a.low, d<10) (hC : ∀ d∈a.middle, d<10)
    (hR : ∀ d∈a.high, d<10) (hx : a.x<10) (hy : a.y<10)
    (hhigh : a.high≠[]) (hlast : a.high.getLast?≠some 0) : Canonical 10 (a.word r) := by
  constructor
  · intro d hd
    simp only [Row.word,band,List.mem_append,List.mem_replicate] at hd
    rcases hd with h|⟨_,h⟩|h|⟨_,h⟩|h
    · exact hL d h
    · simpa [h] using hx
    · exact hC d h
    · simpa [h] using hy
    · exact hR d h
  · unfold Row.word band
    rw [List.getLast?_append,List.getLast?_append,List.getLast?_append,List.getLast?_append]
    have hn : a.high.getLast?≠none := by simpa using hhigh
    cases hh : a.high.getLast? with
    | none => exact False.elim (hn hh)
    | some d => simpa only [hh,Option.or_some] using hlast

end PaperRegularNoReturn

#print axioms PaperRegularNoReturn.edge_word_step
