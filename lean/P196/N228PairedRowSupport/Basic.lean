import P196.N228OddCellJoin.Basic

/-! Exact even-then-odd cell composition. The intermediate coefficient is
shared by the two original rows; all sixteen scalar fields are retained. -/
namespace N228PairedRowSupport
open N228OddCellJoin
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

structure Cell where
  q : Nat
  low1 : Nat
  digit1 : Nat
  outLow1 : Nat
  high1 : Nat
  backDigit1 : Nat
  outHigh1 : Nat
  previous1 : Nat
  middle : Nat
  low2 : Nat
  digit2 : Nat
  outLow2 : Nat
  high2 : Nat
  backDigit2 : Nat
  outHigh2 : Nat
  target : Nat
  deriving DecidableEq, Repr

def values (c : Cell) : List Nat :=
  [c.q,c.low1,c.digit1,c.outLow1,c.high1,c.backDigit1,c.outHigh1,
   c.previous1,c.middle,c.low2,c.digit2,c.outLow2,c.high2,
   c.backDigit2,c.outHigh2,c.target]

def makeCell (q l h p a b : Nat) : Cell :=
  let r := (q+l)%10+p
  ⟨q,l,(q+l)%10,(q+l)/10,h,(q+h)%10,(q+h)/10,p,r,
   a,(r+a)%10,(r+a)/10,b,(r+b)%10,(r+b)/10,
   (r+a)%10+(r+b)%10⟩

def pairedRows : List Cell :=
  (List.range 19).flatMap fun q =>
    (List.range 2).flatMap fun l =>
      (List.range 2).flatMap fun h =>
        (List.range 10).flatMap fun p =>
          (List.range 2).flatMap fun a =>
            (List.range 2).map fun b => makeCell q l h p a b

/-- These are the six existing constraints, with one shared middle value.
Variable-ID aliases are permitted: this proposition is about actual values. -/
def OriginalCell (c : Cell) : Prop :=
  [c.q,c.low1,c.digit1,c.outLow1]∈normalizationRows ∧
  [c.q,c.high1,c.backDigit1,c.outHigh1]∈normalizationRows ∧
  [c.digit1,c.previous1,c.middle]∈sumRows ∧
  [c.middle,c.low2,c.digit2,c.outLow2]∈normalizationRows ∧
  [c.middle,c.high2,c.backDigit2,c.outHigh2]∈normalizationRows ∧
  [c.digit2,c.backDigit2,c.target]∈sumRows

theorem makeCell_original (q l h p a b : Nat)
    (hq : q<19) (hl : l<2) (hh : h<2) (hp : p<10)
    (ha : a<2) (hb : b<2) :
    OriginalCell (makeCell q l h p a b) := by
  have hd : (q+l)%10<10 := Nat.mod_lt _ (by decide)
  have hr : (q+l)%10+p<19 := by omega
  have hd2 : ((q+l)%10+p+a)%10<10 := Nat.mod_lt _ (by decide)
  have he2 : ((q+l)%10+p+b)%10<10 := Nat.mod_lt _ (by decide)
  exact ⟨(normalization_mem_iff _ _ _ _).mpr ⟨hq,hl,rfl,rfl⟩,
    (normalization_mem_iff _ _ _ _).mpr ⟨hq,hh,rfl,rfl⟩,
    (sum_mem_iff _ _ _).mpr ⟨hd,hp,rfl⟩,
    (normalization_mem_iff _ _ _ _).mpr ⟨hr,ha,rfl,rfl⟩,
    (normalization_mem_iff _ _ _ _).mpr ⟨hr,hb,rfl,rfl⟩,
    (sum_mem_iff _ _ _).mpr ⟨hd2,he2,rfl⟩⟩

theorem mem_pairedRows_iff_original (c : Cell) :
    c∈pairedRows ↔ OriginalCell c := by
  constructor
  · intro hc
    simp only [pairedRows,List.mem_flatMap,List.mem_map,List.mem_range] at hc
    rcases hc with ⟨q,hq,l,hl,h,hh,p,hp,a,ha,b,hb,rfl⟩
    exact makeCell_original q l h p a b hq hl hh hp ha hb
  · intro hc
    rcases c with ⟨q,l,d,lo,h,e,ho,p,r,a,dd,ll,b,ee,hh2,z⟩
    simp only [OriginalCell,normalization_mem_iff,sum_mem_iff] at hc
    rcases hc with ⟨⟨hq,hl,hd,hlo⟩,⟨_,hh,he,hho⟩,⟨_,hp,hr⟩,
      ⟨_,ha,hdd,hll⟩,⟨_,hb,hee,hhh⟩,⟨_,_,hz⟩⟩
    subst d
    subst lo
    subst e
    subst ho
    subst r
    subst dd
    subst ll
    subst ee
    subst hh2
    subst z
    simp only [pairedRows,List.mem_flatMap,List.mem_map,List.mem_range]
    exact ⟨q,hq,l,hl,h,hh,p,hp,a,ha,b,hb,rfl⟩

def stateCode (l h a b p : Nat) : Nat := l+2*h+4*a+8*b+16*p
def leftState (c : Cell) : Nat :=
  stateCode c.low1 c.outHigh1 c.low2 c.outHigh2 c.previous1
def rightState (c : Cell) : Nat :=
  stateCode c.outLow1 c.high1 c.outLow2 c.high2 c.backDigit1

theorem stateCode_injective (l h a b p l' h' a' b' p' : Nat)
    (hl : l<2) (hh : h<2) (ha : a<2) (hb : b<2)
    (hl' : l'<2) (hh' : h'<2) (ha' : a'<2) (hb' : b'<2) :
    stateCode l h a b p=stateCode l' h' a' b' p' ↔
      l=l' ∧ h=h' ∧ a=a' ∧ b=b' ∧ p=p' := by
  unfold stateCode
  omega

theorem stateCode_lt160 (l h a b p : Nat)
    (hl : l<2) (hh : h<2) (ha : a<2) (hb : b<2) (hp : p<10) :
    stateCode l h a b p<160 := by
  unfold stateCode
  omega

def stateLow2 (s : Nat) : Nat := (s/4)%2

theorem stateLow2_code (l h a b p : Nat)
    (hl : l<2) (hh : h<2) (ha : a<2) (hb : b<2) :
    stateLow2 (stateCode l h a b p)=a := by
  unfold stateLow2 stateCode
  omega

theorem pairedRows_length : pairedRows.length=3040 := by decide +kernel

theorem values_length (c : Cell) : (values c).length=16 := rfl

theorem paired_states_bounded (c : Cell) (hc : c∈pairedRows) :
    leftState c<160 ∧ rightState c<160 := by
  simp only [pairedRows,List.mem_flatMap,List.mem_map,List.mem_range] at hc
  rcases hc with ⟨q,hq,l,hl,h,hh,p,hp,a,ha,b,hb,rfl⟩
  have hd : (q+l)%10<10 := Nat.mod_lt _ (by decide)
  have he : (q+h)%10<10 := Nat.mod_lt _ (by decide)
  have hr : (q+l)%10+p<19 := by omega
  have hlo : (q+l)/10<2 := by omega
  have hhi : (q+h)/10<2 := by omega
  have ha' : ((q+l)%10+p+a)/10<2 := by omega
  have hb' : ((q+l)%10+p+b)/10<2 := by omega
  exact ⟨stateCode_lt160 l ((q+h)/10) a (((q+l)%10+p+b)/10) p
      hl hhi ha hb' hp,
    stateCode_lt160 ((q+l)/10) h (((q+l)%10+p+a)/10) b ((q+h)%10)
      hlo hh ha' hb he⟩

#print axioms mem_pairedRows_iff_original
#print axioms stateCode_injective
#print axioms stateCode_lt160
#print axioms stateLow2_code
#print axioms pairedRows_length
#print axioms paired_states_bounded
end N228PairedRowSupport
