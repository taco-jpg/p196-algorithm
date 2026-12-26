import P196.DigitCarry.Flux.Physical101.Arithmetic
import P196.Nondecimal.KnownFamilies.CarryItineraryRigidity.CenterItinerary
import P196.DigitCarry.Flux.MovingCorridorFlux.Physical
import P196.Bands.MovingWall.NineWireCore

/-! The physical source is computed from the original decimal carry
normalizer. Its telescoping identity includes the terminal carry. -/

namespace PaperPhysical101

open Agent120.Neutral PaperBulkLinearCharges MovingCorridorFlux LatticeBand

def carrySource : List Nat→Nat→Int
  | [],_ => 0
  | a::w,c => (-10)*((((a+c)/10 : Nat):Int)+carrySource w ((a+c)/10))

theorem carrySource_trace (w : List Nat) (c : Nat) :
    carrySource w c=(-10)*value (-10) (Paper213.carries 10 w c).tail := by
  induction w generalizing c with
  | nil => simp [carrySource,Paper213.carries]
  | cons a w ih =>
    have ht : Paper213.carries 10 w ((a+c)/10)=
        (a+c)/10::(Paper213.carries 10 w ((a+c)/10)).tail := by cases w <;> rfl
    rw [carrySource,Paper213.carries,List.tail_cons,ht,value_cons,←ih]

theorem carrySource_append (u v : List Nat) (c : Nat) :
    carrySource (u++v) c=carrySource u c+(-10)^u.length*carrySource v (norm 10 u c).2 := by
  induction u generalizing c with
  | nil => simp [carrySource]
  | cons a u ih =>
    simp only [List.cons_append,carrySource,ih,List.length_cons,Int.pow_succ,norm_cons]
    simp only [Int.mul_add,Int.mul_assoc]
    ac_rfl

theorem norm_negative_exact (w : List Nat) (c : Nat) :
    value (-10) (norm 10 w c).1+(-10)^w.length*((norm 10 w c).2:Int)=
      value (-10) w+(c:Int)+2*carrySource w c := by
  induction w generalizing c with
  | nil => simp [carrySource]
  | cons a w ih =>
    have hh := ih ((a+c)/10)
    have hb := congrArg Int.ofNat (Nat.mod_add_div (a+c) 10)
    simp only [Int.natCast_add,Int.natCast_mul] at hb
    simp only [norm_cons,value_cons,List.length_cons,Int.pow_succ,carrySource]
    have he : ((-10)^w.length*(-10))*((norm 10 w ((a+c)/10)).2:Int)=
        (-10)*((-10)^w.length*((norm 10 w ((a+c)/10)).2:Int)) := by ac_rfl
    rw [he]
    omega

theorem normalized_negative (w : List Nat) (hg : (norm 10 w 0).2≤1) :
    value (-10) (normalizedDigits 10 w)=value (-10) w+2*carrySource w 0 := by
  have h := norm_negative_exact w 0
  have hc : (norm 10 w 0).2=0 ∨ (norm 10 w 0).2=1 := by omega
  rcases hc with hc|hc <;>
    simpa [normalizedDigits,hc,value_append,norm_length] using h

theorem normalized_ten (w : List Nat) (hg : (norm 10 w 0).2≤1) :
    value 10 (normalizedDigits 10 w)=value 10 w := by
  have h := norm_val 10 w 0
  have hc : (norm 10 w 0).2=0 ∨ (norm 10 w 0).2=1 := by omega
  have hh : val 10 (normalizedDigits 10 w)=val 10 w := by
    rcases hc with hc|hc <;>
      simpa [normalizedDigits,hc,val_append,norm_length] using h
  simpa only [value_ten] using congrArg Int.ofNat hh

theorem shift_inverse (L g : Nat) (hL : 0<L) :
    Eq101 (10^(L+g-1)*(-10)^(L-1)) (10^g) := by
  have he : L+g-1=(L-1)+g := by omega
  rw [he,int_pow_add]
  have hp : (10^(L-1)*10^g)*(-10)^(L-1)=10^g*(10^(L-1)*(-10)^(L-1)) := by ac_rfl
  rw [hp]
  simpa only [Int.mul_one] using (inverse_powers (L-1)).mul_left (10^g)

theorem physical_one_step (P : List Nat) (hne : P≠[]) (hs : P.reverse=P)
    (hg : (norm 10 P 0).2≤1) :
    let g := (norm 10 P 0).2
    Eq101 (value 10 (pairs (normalizedDigits 10 P)))
      ((1+10^g)*value 10 P+2*10^(P.length+g-1)*carrySource P 0) := by
  dsimp only
  have hL := List.length_pos_iff.mpr hne
  have hY : normalizedDigits 10 P≠[] := by
    apply List.length_pos_iff.mp
    rw [normalizedDigits_length 10 P hg]
    omega
  have hr := value_reverse (normalizedDigits 10 P) hY
  rw [normalizedDigits_length 10 P hg,normalized_negative P hg] at hr
  have h1 := (Cong.refl 101 (value 10 (normalizedDigits 10 P))).add hr
  rw [←value_pairs,normalized_ten P hg] at h1
  have h2 := (Cong.refl 101 (value 10 P)).add
    (((symmetric_inverse P hne hs).add (Cong.refl 101 (2*carrySource P 0))).mul_left
      (10^(P.length+(norm 10 P 0).2-1)))
  have h3 := (h1.trans h2)
  have hpow := (shift_inverse P.length (norm 10 P 0).2 hL).mul_right (value 10 P)
  have h4 := ((Cong.refl 101 (value 10 P)).add hpow).add
    (Cong.refl 101 (2*10^(P.length+(norm 10 P 0).2-1)*carrySource P 0))
  have he : value 10 P+10^(P.length+(norm 10 P 0).2-1)*
      ((-10)^(P.length-1)*value 10 P+2*carrySource P 0)=
      (value 10 P+(10^(P.length+(norm 10 P 0).2-1)*(-10)^(P.length-1))*value 10 P)+
        2*10^(P.length+(norm 10 P 0).2-1)*carrySource P 0 := by
    simp only [Int.mul_add,Int.mul_assoc]
    ac_rfl
  rw [he] at h3
  exact (h3.trans h4).trans (cong_of_eq (by rw [Int.add_mul,Int.one_mul]))

def pairword (n : Nat) : List Nat := pairs (digits 10 n)
def physicalSource (n : Nat) : Int := carrySource (pairword n) 0
def gamma (n : Nat) : Nat := (norm 10 (pairword n) 0).2
def width (n : Nat) : Nat := (digits 10 n).length

theorem actual_digits (n : Nat) (hn : 0<n) :
    digits 10 (step 10 n)=normalizedDigits 10 (pairword n) := by
  have hc := MovingWall.NineWire.digits_canonical 10 (by decide) n
  have hD : digits 10 n≠[] := by
    intro he
    have hh := val_digits 10 (by decide) n
    rw [he] at hh
    simp only [val_nil] at hh
    omega
  have h := normalized_pair_digits 10 (by decide) (digits 10 n) hD hc
  simpa only [val_digits 10 (by decide),pairword] using h

theorem gamma_bound (n : Nat) : gamma n≤1 :=
  pair_carry_le_one 10 (by decide) (digits 10 n)
    (MovingWall.NineWire.digits_canonical 10 (by decide) n)

theorem ordinary_length (n : Nat) (hn : 0<n) : width (step 10 n)=width n+gamma n := by
  rw [width,actual_digits n hn,normalizedDigits_length 10 _ (gamma_bound n)]
  simp only [pairword,length_pairs,width,gamma]

theorem ordinary_one_step (n : Nat) (hn : 0<n) :
    Eq101 (value 10 (pairword (step 10 n)))
      ((2+9*(gamma n:Int))*value 10 (pairword n)+
        2*10^(width n+gamma n-1)*physicalSource n) := by
  have hP : pairword n≠[] := by
    intro he
    have hl := congrArg List.length he
    simp only [pairword,length_pairs,List.length_nil] at hl
    have hh := val_digits 10 (by decide) n
    rw [List.length_eq_zero_iff.mp hl] at hh
    simp at hh
    omega
  have h := physical_one_step (pairword n) hP (pairs_reverse _) (gamma_bound n)
  have hc : gamma n=0 ∨ gamma n=1 := by have hh:=gamma_bound n; omega
  change Eq101 (value 10 (pairs (normalizedDigits 10 (pairword n))))
    ((1+10^(gamma n))*value 10 (pairword n)+2*10^((pairword n).length+gamma n-1)*physicalSource n) at h
  rw [←actual_digits n hn] at h
  simp only [pairword,length_pairs] at h
  rcases hc with hc|hc <;> simpa [pairword,width,hc] using h

theorem positive_orbit (n : Nat) (hn : 0<n) (t : Nat) : 0<orbit 10 n t := by
  induction t with
  | zero => exact hn
  | succ t ih => simp only [orbit,step]; omega

end PaperPhysical101
