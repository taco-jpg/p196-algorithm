import P196.RegularInvariantLanguages.RegularFamilies.Carry

/-! Literal digit templates for REPORT_203. All stored lists are units
first; ofMS reverses the paper's printed most-significant-first blocks. -/

namespace PaperSealFamilies

open Agent120.Neutral PaperRegularFamily

structure Phase where
  L : List Nat
  x : Nat
  C : List Nat
  y : Nat
  R : List Nat
deriving DecidableEq, Repr

def decode (s : String) : List Nat :=
  s.toList.map (fun c => if c.toNat≤57 then c.toNat-48 else c.toNat-55)

def ofMS (A : String) (x : Nat) (B : String) (y : Nat) (C : String) : Phase :=
  ⟨(decode C).reverse,y,(decode B).reverse,x,(decode A).reverse⟩

def word (s : Phase) (n : Nat) : List Nat := band s.L s.x s.C s.y s.R n

def Legal (b : Nat) (s : Phase) : Prop :=
  2≤b ∧ s.L.length=s.R.length ∧ s.x+s.y=b-1 ∧
  (∀ d∈s.L,d<b) ∧ (∀ d∈s.C,d<b) ∧ (∀ d∈s.R,d<b) ∧
  (s.R.getLast?).getD 0≠0

instance (b : Nat) (s : Phase) : Decidable (Legal b s) := by unfold Legal; infer_instance

def lowCoeff (s : Phase) : List Nat := List.zipWith (·+·) s.L s.R.reverse
def highCoeff (s : Phase) : List Nat := List.zipWith (·+·) s.R s.L.reverse
def alpha (b : Nat) (s : Phase) : Nat := (norm b (lowCoeff s) 0).2
def beta (b : Nat) (s : Phase) : Nat := (norm b (pairs s.C) (alpha b s)).2
def gamma (b : Nat) (s : Phase) : Nat := (norm b (highCoeff s) (beta b s)).2

def outPhase (b : Nat) (s : Phase) : Phase where
  L:=(norm b (lowCoeff s) 0).1
  x:=(b-1)*(1-alpha b s)
  C:=(norm b (pairs s.C) (alpha b s)).1
  y:=(b-1)*(1-beta b s)
  R:=(norm b (highCoeff s) (beta b s)).1++if gamma b s=0 then [] else [gamma b s]

theorem pairs_word (b : Nat) (s : Phase) (n : Nat) (h : Legal b s) :
    pairs (word s n)=band (lowCoeff s) (b-1) (pairs s.C) (b-1) (highCoeff s) n := by
  rw [word,pairs_band _ _ _ _ _ _ h.2.1]
  have hx:=h.2.2.1
  have hy : s.y+s.x=b-1 := by omega
  rw [hx,hy]
  rfl

theorem sum_list_bounded (b : Nat) (L R : List Nat)
    (hL : ∀ d∈L,d<b) (hR : ∀ d∈R,d<b) :
    ∀ q∈List.zipWith (·+·) L R,q≤2*(b-1) := by
  induction L generalizing R with
  | nil => simp
  | cons a L ih =>
      cases R with
      | nil => simp
      | cons c R =>
          intro q hq
          simp only [List.zipWith_cons_cons,List.mem_cons] at hq
          rcases hq with rfl | hq
          · have ha:=hL a (by simp); have hc:=hR c (by simp); omega
          · exact ih R (fun d hd=>hL d (by simp [hd])) (fun d hd=>hR d (by simp [hd])) q hq

theorem phase_carries (b : Nat) (s : Phase) (h : Legal b s) :
    alpha b s≤1 ∧ beta b s≤1 ∧ gamma b s≤1 := by
  obtain ⟨hb,_,_,hL,hC,hR,_⟩:=h
  have hlow:=sum_list_bounded b s.L s.R.reverse hL (by simpa using hR)
  have hmid:=sum_list_bounded b s.C s.C.reverse hC (by simpa using hC)
  have hhigh:=sum_list_bounded b s.R s.L.reverse hR (by simpa using hL)
  have ha : alpha b s≤1:=norm_carry_le_one b (by omega) _ 0 hlow (by omega)
  have hc : beta b s≤1:=norm_carry_le_one b (by omega) _ _ hmid ha
  have hg : gamma b s≤1:=norm_carry_le_one b (by omega) _ _ hhigh hc
  exact ⟨ha,hc,hg⟩

end PaperSealFamilies
