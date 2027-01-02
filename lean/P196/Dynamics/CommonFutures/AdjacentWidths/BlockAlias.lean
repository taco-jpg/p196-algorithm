import P196.Foundations.LychrelDigitSums

/-! Exact separated outer/central block arithmetic for adjacent-width
common-future examples. This is a numeric reversal certificate, not an
infinite safe component or Lychrel witness. -/
namespace Fusion196.AdjacentBlockAlias
open Lychrel196 DecimalDigits
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def cat (a : Nat → Nat) (l : Nat) (b : Nat → Nat) (i : Nat) : Nat :=
  if i < l then a i else b (i-l)

theorem valCat (a b : Nat → Nat) (l m : Nat) :
    value (cat a l b) (l+m) = value a l + 10^l * value b m := by
  induction m with
  | zero =>
    simp only [Nat.add_zero, value, Nat.mul_zero]
    apply value_congr
    intro i hi
    simp [cat, hi]
  | succ m ih =>
    rw [show l + (m+1) = (l+m)+1 by omega, value, ih]
    have hnl : ¬l+m<l := by omega
    have h : cat a l b (l+m)=b m := by simp [cat, hnl, show l+m-l=m by omega]
    rw [h]
    simp only [value, Nat.pow_add, Nat.mul_add]
    ac_rfl

theorem revValCat (a b : Nat → Nat) (l m : Nat) :
    value (reflected (cat a l b) (l+m)) (l+m) =
      value (reflected b m) m + 10^m * value (reflected a l) l := by
  rw [← valCat (reflected b m) (reflected a l) m l, Nat.add_comm m l]
  apply value_congr
  intro i hi
  by_cases h : i<m
  · have hn : ¬(l+m-1-i < l) := by omega
    simp only [reflected, cat, h, hn, if_true, if_false]
    congr 1 <;> omega
  · have hj : l+m-1-i < l := by omega
    simp only [reflected, cat, h, hj, if_true, if_false]
    congr 1 <;> omega

theorem catBound {a b : Nat → Nat} {l m : Nat}
    (ha : ∀ i, i<l → a i≤9) (hb : ∀ i, i<m → b i≤9) :
      ∀ i, i<l+m → cat a l b i≤9 := by
  intro i hi
  unfold cat
  split <;> rename_i h
  · exact ha i h
  · exact hb _ (by omega)

theorem catLead {a b : Nat → Nat} {l m : Nat}
    (hm : 0<m) (hb : 0<b (m-1)) :
    0<cat a l b (l+m-1) := by
  have hn : ¬(l+m-1<l) := by omega
  simp only [cat, hn, if_false]
  have he : l+m-1-l=m-1 := by omega
  rwa [he]

def blk (n i : Nat) : Nat := (n/10^i)%10
def zeroD (_ : Nat) : Nat := 0
def nineD (_ : Nat) : Nat := 9
theorem zeroVal (l : Nat) : value zeroD l=0 := by
  induction l with
  | zero => rfl
  | succ l ih => simp [value, ih, zeroD]
theorem zeroRev (l : Nat) : value (reflected zeroD l) l=0 := by
  exact zeroVal l
theorem nineVal (l : Nat) : value nineD l+1=10^l := by
  induction l with
  | zero => decide
  | succ l ih =>
    simp only [value, nineD, Nat.pow_succ]
    omega
theorem nineRev (l : Nat) : value (reflected nineD l) l+1=10^l := by
  exact nineVal l
theorem blkBound (n l : Nat) : ∀ i, i<l → blk n i≤9 := by
  intro i _
  unfold blk
  omega

def pack (a c : Nat → Nat) (h g l : Nat) : Nat → Nat :=
  cat a h (cat zeroD g (cat c l (cat zeroD g a)))
def plen (h g l : Nat) : Nat := h+(g+(l+(g+h)))

theorem packVal (a c : Nat → Nat) (h g l : Nat) :
    value (pack a c h g l) (plen h g l) =
      value a h * (10^(h+g+l+g)+1) + value c l * 10^(h+g) := by
  simp only [pack, plen, valCat, zeroVal, Nat.zero_add]
  simp only [Nat.pow_add, Nat.mul_add, Nat.add_mul, Nat.mul_one]
  ac_rfl

theorem packRev (a c : Nat → Nat) (h g l : Nat) :
    value (reflected (pack a c h g l) (plen h g l)) (plen h g l) =
      value (reflected a h) h * (10^(h+g+l+g)+1) +
      value (reflected c l) l * 10^(h+g) := by
  simp only [pack, plen, revValCat, zeroRev, Nat.add_zero, Nat.zero_mul, Nat.mul_zero, Nat.zero_add]
  simp only [Nat.pow_add, Nat.mul_add, Nat.add_mul, Nat.mul_one]
  ac_rfl

theorem packBound {a c : Nat → Nat} {h g l : Nat}
    (ha : ∀ i, i<h → a i≤9) (hc : ∀ i,i<l → c i≤9) :
    ∀ i,i<plen h g l → pack a c h g l i≤9 := by
  unfold pack plen
  exact catBound ha (catBound (by simp [zeroD]) (catBound hc (catBound (by simp [zeroD]) ha)))

theorem packLead {a c : Nat → Nat} {h g l : Nat}
    (hh : 0<h) (ha : 0<a (h-1)) :
    0<pack a c h g l (plen h g l -1) := by
  unfold pack plen
  exact catLead (by omega) (catLead (by omega) (catLead (by omega) (catLead hh ha)))

def mid (b d r : Nat) : Nat → Nat :=
  cat (blk (10^d-b)) d (cat nineD r (blk (b-1)))
def mlen (d r : Nat) := d+(r+d)

theorem midBounds (b d r : Nat) :
    ∀ i,i<mlen d r → mid b d r i≤9 := by
  unfold mid mlen
  exact catBound (blkBound _ _) (catBound (by simp [nineD]) (blkBound _ _))

theorem midVal (b d r : Nat)
    (hb : 0<b) (hb2 : b≤10^d)
    (hlo : value (blk (10^d-b)) d=10^d-b)
    (hhi : value (blk (b-1)) d=b-1) :
    value (mid b d r) (mlen d r) = b*(10^(d+r)-1) := by
  have hval : value (mid b d r) (mlen d r) =
      (10^d-b)+10^d*value nineD r+(b-1)*10^(d+r) := by
    simp only [mid, mlen, valCat, hlo, hhi, Nat.mul_add, Nat.pow_add]
    ac_rfl
  rw [hval]
  have hn := nineVal r
  have hd : 0<10^d := Nat.pow_pos (by decide)
  have he : 10^d * value nineD r + 10^d = 10^(d+r) := by
    rw [Nat.pow_add, ← hn]; simp [Nat.mul_add]
  have hu : (b-1)*10^(d+r)+10^(d+r)=b*10^(d+r) := by
    calc
      _ = ((b-1)+1)*10^(d+r) := by simp [Nat.add_mul]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤b)]
  have hp : 0<10^(d+r) := Nat.pow_pos (by decide)
  have ht : b*(10^(d+r)-1)+b=b*10^(d+r) := by
    calc
      _ = b*((10^(d+r)-1)+1) := by simp [Nat.mul_add]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤10^(d+r))]
  omega

theorem midRev (b d r br : Nat)
    (hb : 0<br) (hb2 : br≤10^d)
    (hlo : value (reflected (blk (b-1)) d) d=10^d-br)
    (hhi : value (reflected (blk (10^d-b)) d) d=br-1) :
    value (reflected (mid b d r) (mlen d r)) (mlen d r) = br*(10^(d+r)-1) := by
  have hval : value (reflected (mid b d r) (mlen d r)) (mlen d r) =
      (10^d-br)+10^d*value (reflected nineD r) r+(br-1)*10^(d+r) := by
    simp only [mid, mlen, revValCat, hlo, hhi, Nat.mul_add, Nat.pow_add]
    ac_rfl
  rw [hval]
  have hn := nineRev r
  have hd : 0<10^d := Nat.pow_pos (by decide)
  have he : 10^d * value (reflected nineD r) r + 10^d = 10^(d+r) := by
    rw [Nat.pow_add, ← hn]; simp [Nat.mul_add]
  have hu : (br-1)*10^(d+r)+10^(d+r)=br*10^(d+r) := by
    calc
      _ = ((br-1)+1)*10^(d+r) := by simp [Nat.add_mul]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤br)]
  have hp : 0<10^(d+r) := Nat.pow_pos (by decide)
  have ht : br*(10^(d+r)-1)+br=br*10^(d+r) := by
    calc
      _ = br*((10^(d+r)-1)+1) := by simp [Nat.mul_add]
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤10^(d+r))]
  omega

def N (a b h d v m : Nat) : Nat :=
  a*(10^(2*v+m+d-h)+1)+b*10^v*(10^m-1)

theorem revN (a ar b br h d v m : Nat)
    (hh : 0<h) (hv : h≤v) (hm : d≤m)
    (hb : 0<b) (hb2 : b≤10^d) (hbr : 0<br) (hbr2 : br≤10^d)
    (ha : value (blk a) h=a) (har : value (reflected (blk a) h) h=ar)
    (halead : 0<blk a (h-1))
    (hlo : value (blk (10^d-b)) d=10^d-b)
    (hhi : value (blk (b-1)) d=b-1)
    (hrlo : value (reflected (blk (b-1)) d) d=10^d-br)
    (hrhi : value (reflected (blk (10^d-b)) d) d=br-1) :
    reverse10 (N a b h d v m) = N ar br h d v m := by
  let g := v-h
  let r := m-d
  let c := mid b d r
  let w := pack (blk a) c h g (mlen d r)
  have hv' : h+g=v := by dsimp [g]; omega
  have hm' : d+r=m := by dsimp [r]; omega
  have hu : h+g+mlen d r+g=2*v+m+d-h := by
    simp only [mlen]
    dsimp [g,r]
    omega
  have hval : value w (plen h g (mlen d r))=N a b h d v m := by
    dsimp [w,c]
    rw [packVal, ha, midVal b d r hb hb2 hlo hhi, hu, hv', hm']
    simp [N, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hrev : value (reflected w (plen h g (mlen d r))) (plen h g (mlen d r)) =
      N ar br h d v m := by
    dsimp [w,c]
    rw [packRev, har, midRev b d r br hbr hbr2 hrlo hrhi, hu, hv', hm']
    simp [N, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [← hval]
  rw [reverse10_value w _ (packBound (blkBound a h) (midBounds b d r))
    (Or.inr (packLead hh halead))]
  exact hrev


theorem stepN {a ar b br h d v m : Nat}
    (hr : reverse10 (N a b h d v m)=N ar br h d v m) :
    step (N a b h d v m)=N (a+ar) (b+br) h d v m := by
  unfold step
  rw [hr]
  simp only [N, Nat.add_mul]
  ac_rfl

private theorem rA (v m : Nat) (hv : 2≤v) (hm : 3≤m) :
    reverse10 (N 29 302 2 3 v m)=N 92 897 2 3 v m :=
  revN 29 92 302 897 2 3 v m (by decide) hv hm
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rB (v m : Nat) (hv : 3≤v) (hm : 4≤m) :
    reverse10 (N 110 1100 3 4 v m)=N 11 99 3 4 v m :=
  revN 110 11 1100 99 3 4 v m (by decide) hv hm
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rC (v m : Nat) (hv : 3≤v) (hm : 4≤m) :
    reverse10 (N 121 1199 3 4 v m)=N 121 1089 3 4 v m :=
  revN 121 121 1199 1089 3 4 v m (by decide) hv hm
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rD (v m : Nat) (hv : 2≤v) (hm : 4≤m) :
    reverse10 (N 29 3212 2 4 v m)=N 92 8877 2 4 v m :=
  revN 29 92 3212 8877 2 4 v m (by decide) hv hm
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rE (v m : Nat) (hv : 3≤v) (hm : 5≤m) :
    reverse10 (N 110 10090 3 5 v m)=N 11 1999 3 5 v m :=
  revN 110 11 10090 1999 3 5 v m (by decide) hv hm
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rF (v m : Nat) (hv : 3≤v) (hm : 5≤m) :
    reverse10 (N 121 12089 3 5 v m)=N 121 11979 3 5 v m :=
  revN 121 121 12089 11979 3 5 v m (by decide) hv hm
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rP (v m : Nat) (hv : 2≤v) (hm : 4≤m) :
    reverse10 (N 11 1099 2 4 v m)=N 11 1099 2 4 v m :=
  revN 11 11 1099 1099 2 4 v m (by decide) hv hm
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem rT (v m : Nat) (hv : 3≤v) (hm : 5≤m) :
    reverse10 (N 110 10990 3 5 v m)=N 11 1099 3 5 v m :=
  revN 110 11 10990 1099 3 5 v m (by decide) hv hm
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)


theorem pair1_step (v m : Nat) (hv : 5≤v) (hm : 5≤m) :
    step (N 29 302 2 3 v m)=N 121 1199 3 4 v m ∧
    step (N 110 1100 3 4 v m)=N 121 1199 3 4 v m := by
  have hA := stepN (rA v m (by omega) (by omega))
  have hB := stepN (rB v m (by omega) (by omega))
  refine ⟨?_, ?_⟩
  · rw [hA]
    have hu : 2*v+m+3-2=2*v+m+4-3 := by omega
    simp [N, hu]
  · exact hB

theorem pair2_step (v m : Nat) (hv : 6≤v) (hm : 6≤m) :
    step (N 29 3212 2 4 v m)=N 121 12089 3 5 v m ∧
    step (N 110 10090 3 5 v m)=N 121 12089 3 5 v m ∧
    step (N 110 10990 3 5 v m)=N 121 12089 3 5 v m := by
  have hA := stepN (rD v m (by omega) (by omega))
  have hB := stepN (rE v m (by omega) (by omega))
  have hT := stepN (rT v m (by omega) (by omega))
  refine ⟨?_, hB, hT⟩
  rw [hA]
  have hu : 2*v+m+4-2=2*v+m+5-3 := by omega
  simp [N, hu]

theorem pair2_pal_source (v m : Nat) (hv : 6≤v) (hm : 6≤m) :
    Palindrome (N 11 1099 2 4 v m) ∧
    N 110 10990 3 5 v m = 10*N 11 1099 2 4 v m := by
  refine ⟨rP v m (by omega) (by omega), ?_⟩
  have hu : 2*v+m+5-3=2*v+m+4-2 := by omega
  simp only [N, hu, Nat.mul_add, ← Nat.mul_assoc]

theorem powerStockPos (v m : Nat) (hm : 0<m) :
    0<10^v*(10^m-1) := by
  have hv : 0<10^v := Nat.pow_pos (by decide)
  have hmp : 1<10^m := by
    cases m with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ]
      have hk : 0<10^k := Nat.pow_pos (by decide)
      omega
  exact Nat.mul_pos hv (by omega)

theorem pair1_safe (v m : Nat) (hv : 5≤v) (hm : 5≤m) :
    ¬Palindrome (N 29 302 2 3 v m) ∧
    ¬Palindrome (N 110 1100 3 4 v m) ∧
    ¬Palindrome (N 121 1199 3 4 v m) := by
  have hW := powerStockPos v m (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' : reverse10 (N 29 302 2 3 v m)=N 29 302 2 3 v m := h
    rw [rA v m (by omega) (by omega)] at h'
    simp only [N, Nat.mul_assoc] at h'
    omega
  · intro h
    have h' : reverse10 (N 110 1100 3 4 v m)=N 110 1100 3 4 v m := h
    rw [rB v m (by omega) (by omega)] at h'
    simp only [N, Nat.mul_assoc] at h'
    omega
  · intro h
    have h' : reverse10 (N 121 1199 3 4 v m)=N 121 1199 3 4 v m := h
    rw [rC v m (by omega) (by omega)] at h'
    simp only [N, Nat.mul_assoc] at h'
    omega

theorem pair2_safe (v m : Nat) (hv : 6≤v) (hm : 6≤m) :
    ¬Palindrome (N 29 3212 2 4 v m) ∧
    ¬Palindrome (N 110 10090 3 5 v m) ∧
    ¬Palindrome (N 121 12089 3 5 v m) ∧
    ¬Palindrome (N 110 10990 3 5 v m) := by
  have hW := powerStockPos v m (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h' : reverse10 (N 29 3212 2 4 v m)=N 29 3212 2 4 v m := h
    rw [rD v m (by omega) (by omega)] at h'
    simp only [N, Nat.mul_assoc] at h'
    omega
  · intro h
    have h' : reverse10 (N 110 10090 3 5 v m)=N 110 10090 3 5 v m := h
    rw [rE v m (by omega) (by omega)] at h'
    simp only [N, Nat.mul_assoc] at h'
    omega
  · intro h
    have h' : reverse10 (N 121 12089 3 5 v m)=N 121 12089 3 5 v m := h
    rw [rF v m (by omega) (by omega)] at h'
    simp only [N, Nat.mul_assoc] at h'
    omega
  · intro h
    have h' : reverse10 (N 110 10990 3 5 v m)=N 110 10990 3 5 v m := h
    rw [rT v m (by omega) (by omega)] at h'
    simp only [N, Nat.mul_assoc] at h'
    omega

#print axioms revN
#print axioms pair1_step
#print axioms pair2_step
#print axioms pair2_pal_source
#print axioms pair1_safe
#print axioms pair2_safe
end Fusion196.AdjacentBlockAlias
