import NeutralSwitchOriginal31
namespace Recovery962DecoratedNineInverse
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
def gp (a l h : Nat) : State := ⟨1,l,h,Int.ofNat (a-l+h),true⟩
def gq (a h : Nat) : Nat := 9-a+9*h
theorem g_step (a l h b : Nat) (ha:1≤a) (ha':a≤8)
    (hl:l≤1) (hh:h≤1) (hb:b≤1) :
    Transition (gp a l h) (gq a h) (gp (9-a) h b) ∧
      emit (gp a l h) (gq a h) b=9 := by
  have hmod : (9-a+9*h+b)%10=9-a-h+b := by omega
  have hlow : (9-a+9*h+l)/10=h := by omega
  have hhg : (9-a+9*h+b)/10=h := by omega
  have hE : (9-a+9*h+l)%10+(a-l+h)=9 := by omega
  constructor
  · unfold Transition gp gq nextState
    simp only [Bool.true_eq_false,false_implies,implies_true,true_and,Nat.one_ne_zero,if_false]
    exact ⟨by omega,hb,hhg,by rw [hlow,hmod]⟩
  · unfold emit gp gq
    simp only [Nat.one_ne_zero,if_false,Int.toNat_ofNat]
    exact hE
def fp (l h : Nat) : State := ⟨0,l,h,-1,true⟩
def bit (y l : Nat) : Nat := (y+l)%2
def base (y l h : Nat) : Nat := (y+2*h-l-bit y l)/2
def fq (y l h : Nat) : Nat := base y l h+9*h
theorem f_inverse_step (y l h : Nat) (hy:3≤y) (hy':y≤15) (hl:l≤1) (hh:h≤1) :
    1≤base y l h ∧ base y l h≤8 ∧
    Transition (fp l h) (fq y l h) (fp h (bit y l)) ∧
      emit (fp l h) (fq y l h) (bit y l)=y := by
  have hb : bit y l≤1 := by unfold bit; omega
  have hB : 1≤base y l h ∧ base y l h≤8 := by
    unfold base bit; omega
  refine ⟨hB.1,hB.2,?_,?_⟩
  · unfold Transition fp fq nextState
    simp only [Bool.true_eq_false,false_implies,implies_true,true_and,if_pos]
    refine ⟨by omega,hb,by omega,?_⟩
    congr 1 <;> omega
  · unfold emit fp fq
    simp only [if_pos]
    unfold base bit at *
    omega
def alt (a i : Nat) : Nat := if i%2=0 then a else 9-a
theorem alt_next (a i : Nat) (ha:a≤9) : alt a (i+1)=9-alt a i := by
  unfold alt
  split <;> split <;> omega
def midH (a : Nat) (H:Nat→Nat) (i:Nat) : Nat :=
  (9-alt a i+H (i-1)+H (i+1))%2
def middle (a:Nat) (H:Nat→Nat) (i:Nat):Nat := gq (alt a i) (midH a H i)
def source (a:Nat) (H:Nat→Nat) (i:Nat):Nat := fq (middle a H i) (H (i-1)) (H i)
def fstPort (H:Nat→Nat) (i:Nat):State := fp (H (i-1)) (H i)
def sndPort (a:Nat) (H:Nat→Nat) (i:Nat):State :=
  gp (alt a i) (midH a H (i-1)) (midH a H i)
theorem arbitrary_column (a:Nat) (H:Nat→Nat) (ha:3≤a) (ha':a≤6)
    (hH:∀i,H i≤1) (i:Nat) :
    Transition (fstPort H i) (source a H i) (fstPort H (i+1)) ∧
    emit (fstPort H i) (source a H i) (fstPort H (i+1)).high=middle a H i ∧
    Transition (sndPort a H i) (middle a H i) (sndPort a H (i+1)) ∧
    emit (sndPort a H i) (middle a H i) (sndPort a H (i+1)).high=9 := by
  have ha0 : 3≤alt a i ∧ alt a i≤6 := by unfold alt; split <;> omega
  have hm (j:Nat):midH a H j≤1 := by unfold midH; omega
  have hy : 3≤middle a H i ∧ middle a H i≤15 := by
    unfold middle gq
    have := hm i
    omega
  have hb : bit (middle a H i) (H (i-1))=H (i+1) := by
    have hL := hH (i-1)
    have hR := hH (i+1)
    unfold bit middle gq midH
    omega
  have f := f_inverse_step (middle a H i) (H (i-1)) (H i) hy.1 hy.2 (hH _) (hH _)
  have g := g_step (alt a i) (midH a H (i-1)) (midH a H i) (midH a H (i+1))
    (by omega) (by omega) (hm _) (hm _) (hm _)
  unfold fstPort sndPort source
  simp only [Nat.add_sub_cancel,State.high]
  rw [alt_next a i (by omega)]
  rw [hb] at f
  exact ⟨f.2.2.1,f.2.2.2,g.1,g.2⟩
def cells (f:Nat→Nat) (i n:Nat):List Nat := (List.range' i n).map f
theorem arbitrary_strips (a:Nat) (H:Nat→Nat) (ha:3≤a) (ha':a≤6)
    (hH:∀i,H i≤1) (i n:Nat) :
    Walk (fstPort H i) (fstPort H (i+n)) (cells (source a H) i n) (cells (middle a H) i n) ∧
    Walk (sndPort a H i) (sndPort a H (i+n)) (cells (middle a H) i n) (List.replicate n 9) := by
  induction n generalizing i with
  |zero=>simp [cells];exact ⟨Walk.nil _,Walk.nil _⟩
  |succ n ih=>
    have h := arbitrary_column a H ha ha' hH i
    have t := ih (i+1)
    simp only [cells,List.range'_succ,List.map_cons,List.replicate_succ] at *
    rw [show i+(n+1)=i+1+n by omega]
    constructor
    · simpa only [h.2.1] using Walk.cons h.1 t.1
    · simpa only [h.2.2.2] using Walk.cons h.2.2.1 t.2
#print axioms g_step
#print axioms f_inverse_step
#print axioms arbitrary_column
#print axioms arbitrary_strips
end Recovery962DecoratedNineInverse
