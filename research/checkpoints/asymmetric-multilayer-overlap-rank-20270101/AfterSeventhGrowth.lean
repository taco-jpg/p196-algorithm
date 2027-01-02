import Std

/-! Local arithmetic for the two clocks after the independent seventh
charge construction. Full decimal embedding, periodic endpoint/center
correction, and all-m rank bound are the companion paper adapter. -/
namespace AfterSeventhGrowth
set_option autoImplicit false

def carry : Int → List Int → List Int
  | _, [] => []
  | b, q::qs =>
    let c : Int := if q+b≥10 then 1 else 0
    c::carry c qs

def pick : List Int → Nat → Int
  | [], _ => 0
  | x::_, 0 => x
  | _::xs, n+1 => pick xs n

/-- Both directed multiplication carries on the palindromic adjacent-sum
tape, with the exact A and B strict exterior carry guards. -/
def raw (r : List Int) : List Int :=
  let c := carry 0 r
  let d := (carry 0 r.reverse).reverse
  (List.range r.length).map fun i =>
    2*pick r i + (if i=0 then 0 else pick c (i-1)) + pick d (i+1)
      - 10*(pick c i+pick d i)

def slotLocal (r c cr s g gr : List Int) : Prop :=
  carry 0 r=c ∧ carry 0 r.reverse=cr ∧ raw r=s ∧
  carry 0 s=g ∧ carry 1 s.reverse=gr

/-- The exact slot windows between left A and right B. In each window
the A-side s resets to low0 and the B-guard strict r=8 resets the
opposite growth carry to high1. -/
theorem local_slot_table :
    slotLocal [2,2,2,2,4,7] [0,0,0,0,0,0] [0,0,0,0,0,0]
      [4,4,4,4,8,14] [0,0,0,0,0,1] [1,0,0,0,0,0] ∧
    slotLocal [4,8,14,14,10,9] [0,0,1,1,1,1] [0,1,1,1,0,0]
      [8,17,9,10,1,9] [0,1,1,1,0,0] [1,0,1,1,1,0] ∧
    slotLocal [4,9,6,2,2,6,11,9] [0,0,0,0,0,0,1,1] [0,1,0,0,0,0,0,0]
      [8,18,12,4,4,13,2,9] [0,1,1,0,0,1,0,0] [1,0,1,0,0,1,1,0] ∧
    slotLocal [4,7,8,9,9,8,9,9] [0,0,0,0,0,0,0,0] [0,0,0,0,0,0,0,0]
      [8,14,16,18,18,16,18,18] [0,1,1,1,1,1,1,1] [1,1,1,1,1,1,1,0] ∧
    slotLocal [2,2,2,2,2,2,4,7] [0,0,0,0,0,0,0,0] [0,0,0,0,0,0,0,0]
      [4,4,4,4,4,4,8,14] [0,0,0,0,0,0,0,1] [1,0,0,0,0,0,0,0] ∧
    slotLocal [2,2,4,7,8,9,9] [0,0,0,0,0,0,0] [0,0,0,0,0,0,0]
      [4,4,8,14,16,18,18] [0,0,0,1,1,1,1] [1,1,1,1,0,0,0] ∧
    slotLocal [4,7,8,7,4,4,7] [0,0,0,0,0,0,0] [0,0,0,0,0,0,0]
      [8,14,16,14,8,8,14] [0,1,1,1,0,0,1] [1,0,0,1,1,1,0] := by
  unfold slotLocal
  decide

def enc : List Int → Int
  | [] => 0
  | x::xs => x*10^(xs.length)+enc xs

/-- Coefficients of 10 C* and 10 G* from the exact local tables.
Here the low window uses the opposite (high) slot weight, and vice versa. -/
theorem slot_coefficients :
    enc [0,0,1,1,1,1]-enc [0,0,0,0,0,0]=1111 ∧
    enc [0,1,1,1,0,0]-enc [0,0,0,0,0,0]=11100 ∧
    enc [0,0,0,0,0,0,0,0]-enc [0,0,0,0,0,0,1,1]=-11 ∧
    enc [0,0,0,0,0,0,0,0]-enc [0,1,0,0,0,0,0,0]=-1000000 ∧
    10*(enc [0,1,1,1,0,0]-enc [0,0,0,0,0,1])=110990 ∧
    10*(enc [1,0,1,1,1,0]-enc [1,0,0,0,0,0])=11100 ∧
    10*(enc [0,1,1,1,1,1,1,1]-enc [0,1,1,0,0,1,0,0])=110110 ∧
    10*(enc [1,1,1,1,1,1,1,0]-enc [1,0,1,0,0,1,1,0])=10110000 ∧
    10*(enc [0,1,1,1,1,1,1,1]-enc [0,0,0,0,0,0,0,1])=11111100 ∧
    10*(enc [1,1,1,1,1,1,1,0]-enc [1,0,0,0,0,0,0,0])=11111100 ∧
    10*(enc [0,1,1,1,0,0,1]-enc [0,0,0,1,1,1,1])=1098900 ∧
    10*(enc [1,0,0,1,1,1,0]-enc [1,1,1,1,0,0,0])=-1098900 := by
  decide

/-- Literal exterior of 11V and its reduced tape. -/
theorem exterior : raw [8,12,8,8,5,10,18,17,12,8] =
    [17,4,17,16,11,1,18,16,5,17] := by
  decide

/-- Local algebra for the two rank charges. -/
theorem eighth_combine (k lam beta : Int) :
    -100 + 10*(1111+11100)*k + (-11-1000000)*(k+91*lam+beta)
      = -100-877901*k-1000011*(91*lam+beta) := by
  omega

theorem ninth_combine (k lam beta : Int) :
    -100 + 10*(11*(1111+11100)+(110990+11100))*k
      + (11*(-11-1000000)+(110110+10110000))*(k+91*lam+beta)
      + (11111100+11111100)*10*lam
      = -100+1784099*k-780011*(91*lam+beta)+222222000*lam := by
  omega

/-- Once the earlier six/seven constraints 2k=-1 and 20202lambda=111
are taken modulo the retained factor, both proposed later zero charges
give the same fixed nonzero integer. -/
theorem eighth_eliminate (lam : Int) :
    20202*(877701-182002002*lam)+182002002*(20202*lam-111)
      = -2470906620 := by
  omega

theorem ninth_eliminate (lam : Int) :
    20202*(-1784299+302481998*lam)-302481998*(20202*lam-111)
      = -2470906620 := by
  omega

/-- Explicit divisibility witnesses; no division-by-a-nonunit step. -/
theorem eighth_divisor (R lam a b : Int)
    (h1 : 20202*lam-111=R*a)
    (h2 : 877701-182002002*lam=R*b) :
    -2470906620 = R*(20202*b+182002002*a) := by
  calc
    -2470906620 = 20202*(877701-182002002*lam)
        +182002002*(20202*lam-111) := (eighth_eliminate lam).symm
    _ = 20202*(R*b)+182002002*(R*a) := by rw [h2,h1]
    _ = R*(20202*b+182002002*a) := by
      simp [Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem ninth_divisor (R lam a b : Int)
    (h1 : 20202*lam-111=R*a)
    (h2 : -1784299+302481998*lam=R*b) :
    -2470906620 = R*(20202*b-302481998*a) := by
  calc
    -2470906620 = 20202*(-1784299+302481998*lam)
        -302481998*(20202*lam-111) := (ninth_eliminate lam).symm
    _ = 20202*(R*b)-302481998*(R*a) := by rw [h2,h1]
    _ = R*(20202*b-302481998*a) := by
      simp [Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

#print axioms local_slot_table
#print axioms slot_coefficients
#print axioms exterior
#print axioms eighth_combine
#print axioms ninth_combine
#print axioms eighth_eliminate
#print axioms ninth_eliminate
#print axioms eighth_divisor
#print axioms ninth_divisor
end AfterSeventhGrowth
