import AlignedPulseStock
namespace Fusion196.AntiPlateauQuotient
open Lychrel196 DecimalDigits
open Fusion196.AntiPlateauWindow Fusion196.AntiPlateauMany Fusion196.AntiPlateauLayout
open Fusion196.AlignedPulseStock

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def T (r : Nat) := 10^(t r)
def shellPairs : List (Slot×Slot) := [(⟨0,0,false⟩,⟨1,0,true⟩),(⟨0,1,false⟩,⟨1,1,true⟩),(⟨0,2,false⟩,⟨1,2,true⟩),(⟨0,3,false⟩,⟨1,3,true⟩),(⟨0,4,false⟩,⟨1,4,true⟩),(⟨0,5,false⟩,⟨1,5,true⟩),(⟨0,6,false⟩,⟨1,6,true⟩),(⟨0,7,false⟩,⟨1,7,true⟩),(⟨0,8,false⟩,⟨1,8,true⟩),(⟨0,9,false⟩,⟨1,9,true⟩),(⟨0,10,false⟩,⟨1,10,true⟩),(⟨1,11,false⟩,⟨2,0,true⟩),(⟨1,12,false⟩,⟨2,1,true⟩),(⟨1,13,false⟩,⟨2,2,true⟩),(⟨1,14,false⟩,⟨2,3,true⟩),(⟨1,15,false⟩,⟨2,4,true⟩),(⟨1,16,false⟩,⟨2,5,true⟩),(⟨1,17,false⟩,⟨2,6,true⟩),(⟨1,18,false⟩,⟨2,7,true⟩),(⟨1,19,false⟩,⟨2,8,true⟩),(⟨2,9,false⟩,⟨3,0,true⟩),(⟨2,10,false⟩,⟨3,1,true⟩),(⟨2,11,false⟩,⟨3,2,true⟩),(⟨2,12,false⟩,⟨3,3,true⟩),(⟨2,13,false⟩,⟨3,4,true⟩),(⟨2,14,false⟩,⟨3,5,true⟩),(⟨2,15,false⟩,⟨3,6,true⟩),(⟨3,7,false⟩,⟨4,0,true⟩),(⟨3,8,false⟩,⟨4,1,true⟩),(⟨3,9,false⟩,⟨4,2,true⟩),(⟨3,10,false⟩,⟨4,3,true⟩),(⟨3,11,false⟩,⟨4,4,true⟩),(⟨4,5,false⟩,⟨5,0,true⟩),(⟨4,6,false⟩,⟨5,1,true⟩),(⟨4,7,false⟩,⟨5,2,true⟩),(⟨5,3,false⟩,⟨6,0,true⟩)]

theorem slots_pairs : slots=shellPairs.flatMap (fun z=>[z.1,z.2]) := by rfl

theorem pair_checks (x y : Slot) (hm:(x,y)∈shellPairs) :
    x.useA=false ∧ y.useA=true ∧ x.gap+1=y.gap ∧ x.gap≤5 := by
  have hh:(shellPairs.all (fun z=>decide
    (z.1.useA=false ∧ z.2.useA=true ∧ z.1.gap+1=z.2.gap ∧ z.1.gap≤5)))=true:=by decide
  exact of_decide_eq_true (List.all_eq_true.mp hh (x,y) hm)

theorem pair_members (x y : Slot) (hm:(x,y)∈shellPairs) :
    x∈slots ∧ y∈slots := by
  rw [slots_pairs]
  constructor <;> apply List.mem_flatMap.mpr <;> exact ⟨(x,y),hm,by simp⟩

theorem pair_order (r : Nat) (x y : Slot) (hr:44≤r) (hm:(x,y)∈shellPairs) :
    start r x≤mirror r y ∧ start r y≤mirror r x := by
  have hxy:=pair_checks x y hm
  have hmem:=pair_members x y hm
  have h1:=start_gap r x hr hmem.1
  have h2:=mirror_gap r y hr hmem.2
  have h3:=start_gap r y hr hmem.2
  have h4:=mirror_gap r x hr hmem.1
  unfold InGap at h1 h2 h3 h4
  have hm1:=Nat.mul_le_mul_right r (show 2*x.gap+1≤23-2*y.gap by omega)
  have hm2:=Nat.mul_le_mul_right r (show 2*y.gap+1≤23-2*x.gap by omega)
  omega

theorem pow_start (r i : Nat) : 10^(i*t r)=(T r)^i := by
  unfold T
  rw [Nat.mul_comm,Nat.pow_mul]

theorem cap_int (r : Nat) (hr:44≤r) :
    (value (Aword (t r)) (capLen (t r)):Int)=11*(46*(T r:Int)-55) ∧
    (value (Bword (t r)) (capLen (t r)):Int)=11*(54*(T r:Int)-45) := by
  have hh:=cap_values (t r) (by unfold t;omega)
  unfold T
  omega

theorem reverse_B_value (t : Nat) :
    value (reflected (Bword t) (capLen t)) (capLen t)=value (Aword t) (capLen t) :=
  value_congr _ _ _ (cap_reverse t)

theorem change_A (r : Nat) (x : Slot) (hr:44≤r) (hx:x.useA=true) :
    changeValue (t r) (spot r x)=
      11*((46*(T r:Int)-55)*(T r:Int)^(start r x)-
        (54*(T r:Int)-45)*(T r:Int)^(mirror r x)) := by
  unfold changeValue payload spot
  simp only [hx,if_true]
  rw [pow_start,pow_start]
  simp only [Int.natCast_pow]
  change ((T r:Int)^start r x)*(value (Aword (t r)) (capLen (t r)):Nat)-
    ((T r:Int)^mirror r x)*(value (Bword (t r)) (capLen (t r)):Nat)=_
  have h:=cap_int r hr
  try simp only [Int.natCast_pow,Int.natCast_mul]
  rw [h.1,h.2]
  simp only [Int.mul_sub,Int.sub_mul]
  rw [show (T r:Int)^start r x*(11*(46*(T r:Int)))=
    11*(46*(T r:Int)*(T r:Int)^start r x) by ac_rfl]
  rw [show (T r:Int)^start r x*(11*55)=11*(55*(T r:Int)^start r x) by ac_rfl]
  rw [show (T r:Int)^mirror r x*(11*(54*(T r:Int)))=
    11*(54*(T r:Int)*(T r:Int)^mirror r x) by ac_rfl]
  rw [show (T r:Int)^mirror r x*(11*45)=11*(45*(T r:Int)^mirror r x) by ac_rfl]
  -- final rewrite closes the identity

theorem change_B (r : Nat) (x : Slot) (hr:44≤r) (hx:x.useA=false) :
    changeValue (t r) (spot r x)=
      11*((54*(T r:Int)-45)*(T r:Int)^(start r x)-
        (46*(T r:Int)-55)*(T r:Int)^(mirror r x)) := by
  unfold changeValue payload spot
  simp only [hx,Bool.false_eq_true,if_false]
  rw [pow_start,pow_start,reverse_B_value]
  have h:=cap_int r hr
  simp only [Int.natCast_pow,Int.natCast_mul]
  rw [h.1,h.2]
  simp only [Int.mul_sub,Int.sub_mul]
  rw [show (T r:Int)^start r x*(11*(54*(T r:Int)))=
    11*(54*(T r:Int)*(T r:Int)^start r x) by ac_rfl]
  rw [show (T r:Int)^start r x*(11*45)=11*(45*(T r:Int)^start r x) by ac_rfl]
  rw [show (T r:Int)^mirror r x*(11*(46*(T r:Int)))=
    11*(46*(T r:Int)*(T r:Int)^mirror r x) by ac_rfl]
  rw [show (T r:Int)^mirror r x*(11*55)=11*(55*(T r:Int)^mirror r x) by ac_rfl]
  -- arithmetic normalization closes the identity

def series (T : Nat) : Nat→Int
  | 0=>0
  | n+1=>1+(T:Int)*series T n

def intervalValue (T a b : Nat) : Int := (T:Int)^a*series T (b-a)

theorem series_balance (T n : Nat) : ((T:Int)-1)*series T n=(T:Int)^n-1 := by
  induction n with
  | zero => simp [series,Int.pow_zero]
  | succ n ih =>
    rw [series,Int.mul_add,Int.mul_one]
    rw [show ((T:Int)-1)*((T:Int)*series T n)=(T:Int)*(((T:Int)-1)*series T n) by ac_rfl,
      ih,Int.mul_sub,Int.mul_one,Int.pow_succ]
    rw [Int.mul_comm (T:Int)]
    omega

theorem interval_balance (T a b : Nat) (hab:a≤b) :
    ((T:Int)-1)*intervalValue T a b=(T:Int)^b-(T:Int)^a := by
  unfold intervalValue
  rw [show ((T:Int)-1)*((T:Int)^a*series T (b-a))=
    (T:Int)^a*(((T:Int)-1)*series T (b-a)) by ac_rfl,series_balance,Int.mul_sub,Int.mul_one]
  have hp:T^a*T^(b-a)=T^b:=by rw [←Nat.pow_add,show a+(b-a)=b by omega]
  have hi:(T:Int)^a*(T:Int)^(b-a)=(T:Int)^b:=by exact_mod_cast hp
  rw [hi]

def shellValue (r : Nat) (x y : Slot) : Int :=
  -9*intervalValue (T r) (start r x) (mirror r y)+
  9*intervalValue (T r) (start r y) (mirror r x)+
  54*((T r:Int)^(start r x)-(T r:Int)^(mirror r y))+
  46*((T r:Int)^(start r y)-(T r:Int)^(mirror r x))

private theorem shell_side (q a b u c v : Int) (hu:(q-1)*u=b-a) :
    (q-1)*(v*u+c*(a-b))=(c*(q-1)-v)*(a-b) := by
  rw [Int.mul_add,show (q-1)*(v*u)=v*((q-1)*u) by ac_rfl,hu,
    show (q-1)*(c*(a-b))=c*(q-1)*(a-b) by ac_rfl]
  simp only [Int.sub_mul,Int.mul_sub]
  omega

private theorem shell_alg (q a b c d u v : Int)
    (hu:(q-1)*u=b-a) (hv:(q-1)*v=d-c):
    11*((54*q-45)*a-(46*q-55)*d)+11*((46*q-55)*c-(54*q-45)*b)=
    11*(q-1)*(-9*u+9*v+54*(a-b)+46*(c-d)) := by
  have ha:=shell_side q a b u 54 (-9) hu
  have hb:=shell_side q c d v 46 9 hv
  rw [show 54*(q-1)-(-9)=54*q-45 by omega] at ha
  rw [show 46*(q-1)-9=46*q-55 by omega] at hb
  rw [show -9*u+9*v+54*(a-b)+46*(c-d)=(-9*u+54*(a-b))+(9*v+46*(c-d)) by omega,
    show 11*(q-1)*((-9*u+54*(a-b))+(9*v+46*(c-d)))=
      11*((q-1)*(-9*u+54*(a-b))+(q-1)*(9*v+46*(c-d))) by
        rw [←Int.mul_add,←Int.mul_assoc],ha,hb]
  simp only [Int.mul_add,Int.mul_sub]
  omega

theorem shell_change (r : Nat) (x y : Slot) (hr:44≤r) (hm:(x,y)∈shellPairs) :
    changeValue (t r) (spot r x)+changeValue (t r) (spot r y)=
      11*((T r:Int)-1)*shellValue r x y := by
  have h:=pair_checks x y hm
  have ho:=pair_order r x y hr hm
  rw [change_B r x hr h.1,change_A r y hr h.2.1]
  unfold shellValue
  apply shell_alg
  · exact interval_balance _ _ _ ho.1
  · exact interval_balance _ _ _ ho.2

def shellSum (r : Nat) : List (Slot×Slot)→Int
  | []=>0
  | (x,y)::xs=>shellValue r x y+shellSum r xs

theorem sum_shells_aux (r : Nat) (hr:44≤r) (xs : List (Slot×Slot))
    (h:∀ z,z∈xs→z∈shellPairs) :
    sumChange (t r) (List.map (spot r) (xs.flatMap (fun z=>[z.1,z.2])))=
      11*((T r:Int)-1)*shellSum r xs := by
  induction xs with
  | nil=>simp [sumChange,shellSum]
  | cons z zs ih=>
    rcases z with ⟨x,y⟩
    have hm:=h (x,y) (by simp)
    have ht:=ih (fun q hq=>h q (by simp [hq]))
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,sumChange,shellSum]
    rw [show changeValue (t r) (spot r x)+(changeValue (t r) (spot r y)+
      sumChange (t r) (List.map (spot r) (List.flatMap (fun z=>[z.1,z.2]) zs)))=
      (changeValue (t r) (spot r x)+changeValue (t r) (spot r y))+
      sumChange (t r) (List.map (spot r) (List.flatMap (fun z=>[z.1,z.2]) zs)) by omega,
      shell_change r x y hr hm,ht,Int.mul_add]

theorem sum_shells (r : Nat) (hr:44≤r) :
    sumChange (t r) (plan r)=11*((T r:Int)-1)*shellSum r shellPairs := by
  unfold plan
  rw [slots_pairs]
  exact sum_shells_aux r hr shellPairs (fun _ h=>h)

theorem flat_diff (r : Nat) (hr:44≤r) :
    (flat r:Int)=AlignedPulseRank.Yalias r+11*((T r:Int)-1)*shellSum r shellPairs := by
  have hf:=actual_flat r hr
  have hv:=d_value r (by omega)
  have he:=sum_shells r hr
  change (flat r:Int)=_ at ⊢
  unfold flat
  rw [hf.val,hv,he]

theorem T_eq (r : Nat) : T r=AlignedPulseRank.Rp r := by
  unfold T t AlignedPulseRank.Rp AlignedPulseRank.R
  rw [Nat.pow_succ,Nat.mul_comm]

theorem flat_factor (r : Nat) (hr:44≤r) : 11*(T r-1)∣flat r := by
  have ha:=AlignedPulseRank.new_rank r (by omega)
  rw [←T_eq r] at ha
  obtain ⟨q,hq⟩:=ha
  have ht:1<T r:=by unfold T;have h:=Nat.pow_le_pow_right (by decide:0<10) (show 1≤t r by unfold t;omega);omega
  have hqI:(AlignedPulseRank.Yalias r:Int)=11*((T r:Int)-1)*q:=by
    have hh:=congrArg (fun z:Nat=>(z:Int)) hq
    simp only [Int.natCast_mul] at hh
    rw [show ((T r-1:Nat):Int)=(T r:Int)-1 by omega] at hh
    exact hh
  have hf:=flat_diff r hr
  rw [hqI,←Int.mul_add] at hf
  have hpos:0<11*((T r:Int)-1):=by omega
  have hqpos:0≤(q:Int)+shellSum r shellPairs:=by
    by_cases hh:0≤(q:Int)+shellSum r shellPairs
    · exact hh
    · have hn:=Int.mul_neg_of_pos_of_neg hpos (show (q:Int)+shellSum r shellPairs<0 by omega)
      omega
  refine ⟨((q:Int)+shellSum r shellPairs).toNat,?_⟩
  have hNat:(((q:Int)+shellSum r shellPairs).toNat:Int)=(q:Int)+shellSum r shellPairs :=
    Int.toNat_of_nonneg hqpos
  have hI: (flat r:Int)= (11*(T r-1)*((q:Int)+shellSum r shellPairs).toNat:Nat):=by
    simp only [Int.natCast_mul,hNat]
    rw [show ((T r-1:Nat):Int)=(T r:Int)-1 by omega]
    exact hf
  omega

#print axioms flat_factor
#print axioms flat_diff
#print axioms shell_change
#print axioms sum_shells
end Fusion196.AntiPlateauQuotient
