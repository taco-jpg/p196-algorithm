import P196.Automata.RootLanguages.AdjacentTransferCounts.Edges
import P196.Automata.RootLanguages.AdjacentTransferCounts.Cuts

/-! Open and closed complete four/five-column histories. All initial
definitions use literal carry-step traces, without transfer assumptions. -/
namespace P196.PaperAdjacentTransferCounts

open PaperAdjacentOnes PaperAdjacentCounts

structure Four where
  base : Three
  fourth : Trace
  deriving DecidableEq, Repr

structure Five where
  base : Four
  fifth : Trace
  deriving DecidableEq, Repr

theorem four_ext {a b : Four} (hb : a.base=b.base) (h4 : a.fourth=b.fourth) : a=b := by
  cases a; cases b; simp_all

theorem five_ext {a b : Five} (hb : a.base=b.base) (h5 : a.fifth=b.fifth) : a=b := by
  cases a; cases b; simp_all

def FourHistory (k : Nat) (h : Four) : Prop :=
  ThreeHistory k h.base ∧
    Realizes (schedule k) h.base.three.ports h.fourth.start h.fourth ∧ h.fourth.stop=h.fourth.start

def FiveHistory (k : Nat) (h : Five) : Prop :=
  FourHistory k h.base ∧
    Realizes (schedule k) h.base.fourth.ports h.fifth.start h.fifth ∧ h.fifth.stop=h.fifth.start

def OpenFour (k x y : Nat) (h : Four) : Prop :=
  BasedThree k h.base ∧ Realizes (schedule k) h.base.three.ports x h.fourth ∧ h.fourth.stop=y

def OpenFive (k : Nat) (s t : Nat × Nat) (h : Five) : Prop :=
  OpenFour k s.1 t.1 h.base ∧
    Realizes (schedule k) h.base.fourth.ports s.2 h.fifth ∧ h.fifth.stop=t.2

theorem four_history_iff (k : Nat) (hk : 0 < k) (h : Four) :
    FourHistory k h ↔ OpenFour k h.fourth.start h.fourth.start h := by
  simp only [FourHistory,OpenFour,three_history_iff_based k hk]

theorem five_history_iff (k : Nat) (hk : 0 < k) (h : Five) :
    FiveHistory k h ↔ OpenFive k (h.base.fourth.start,h.fifth.start)
      (h.base.fourth.start,h.fifth.start) h := by
  simp only [FiveHistory,OpenFive,four_history_iff k hk]

def emptyFour (x : Nat) : Four := ⟨emptyThree,emptyTrace x⟩
def emptyFive (s : Nat × Nat) : Five := ⟨emptyFour s.1,emptyTrace s.2⟩
def blockFour (p : FourthPath) : Four := ⟨threeBlock p.a p.b,p.fourth⟩
def blockFive (p : FifthPath) : Five := ⟨blockFour ⟨p.a,p.b,p.fourth⟩,p.fifth⟩
def joinFour (a b : Four) : Four := ⟨joinThree a.base b.base,join a.fourth b.fourth⟩
def joinFive (a b : Five) : Five := ⟨joinFour a.base b.base,join a.fifth b.fifth⟩

theorem basedThree_zero {h : Three} (hh : BasedThree 0 h) : h=emptyThree := by
  obtain ⟨bs,hlen,he⟩ := (three_encoding 0 h).mp hh
  have hb : bs=[] := List.length_eq_zero_iff.mp hlen
  simpa only [hb,encodeThree] using he

theorem openFour_zero (x y : Nat) (h : Four) :
    OpenFour 0 x y h ↔ x ≤ 18 ∧ y=x ∧ h=emptyFour x := by
  constructor
  · rintro ⟨hb,h4,hy⟩
    have hb := basedThree_zero hb
    rw [hb] at h4
    obtain ⟨hx,he⟩ := h4
    refine ⟨hx,?_,four_ext hb he⟩
    simpa only [he,emptyTrace] using hy.symm
  · rintro ⟨hx,rfl,rfl⟩
    exact ⟨emptyThree_realizes,⟨hx,rfl⟩,rfl⟩

theorem openFive_zero (s t : Nat × Nat) (h : Five) :
    OpenFive 0 s t h ↔ s.1 ≤ 18 ∧ s.2 ≤ 18 ∧ t=s ∧ h=emptyFive s := by
  constructor
  · rintro ⟨hb,h5,ht⟩
    obtain ⟨hx,he,hb⟩ := (openFour_zero _ _ _).mp hb
    rw [hb] at h5
    obtain ⟨hy,h5⟩ := h5
    have he2 : t.2=s.2 := by simpa only [h5,emptyTrace] using ht.symm
    exact ⟨hx,hy,Prod.ext he he2,five_ext hb h5⟩
  · rintro ⟨hx,hy,rfl,rfl⟩
    exact ⟨(openFour_zero _ _ _).mpr ⟨hx,rfl,rfl⟩,⟨hy,rfl⟩,rfl⟩

theorem openFour_join {p : FourthPath} {k y : Nat} {h : Four}
    (hp : Realizes G (fourthInputs p.a p.b) p.fourth.start p.fourth)
    (hh : OpenFour k p.fourth.stop y h) :
    OpenFour (k+1) p.fourth.start y (joinFour (blockFour p) h) := by
  obtain ⟨hb,h4,hy⟩ := hh
  refine ⟨threeBlock_join p.a p.b hb,?_,hy⟩
  rw [schedule_succ]
  exact realizes_join hp h4

theorem openFive_join {p : FifthPath} {k : Nat} {t : Nat × Nat} {h : Five}
    (h4 : Realizes G (fourthInputs p.a p.b) p.fourth.start p.fourth)
    (h5 : Realizes G p.fourth.ports p.fifth.start p.fifth)
    (hh : OpenFive k (p.fourth.stop,p.fifth.stop) t h) :
    OpenFive (k+1) (p.fourth.start,p.fifth.start) t (joinFive (blockFive p) h) := by
  obtain ⟨hb,ht,he⟩ := hh
  refine ⟨openFour_join h4 hb,?_,he⟩
  rw [schedule_succ]
  exact realizes_join h5 ht

theorem openFour_split {k x y : Nat} {h : Four} (hh : OpenFour (k+1) x y h) :
    ∃ p : FourthPath, ∃ tail : Four,
      Realizes G (fourthInputs p.a p.b) p.fourth.start p.fourth ∧
      p.fourth.start=x ∧ OpenFour k p.fourth.stop y tail ∧ h=joinFour (blockFour p) tail := by
  obtain ⟨hb,h4,hy⟩ := hh
  obtain ⟨a,b,base,hbase,hbe⟩ := three_split k h.base hb
  rw [schedule_succ,hbe] at h4
  obtain ⟨first,rest,hfirst,hrest,he⟩ := realizes_split G (schedule k)
    (fourthInputs a b) base.three.ports (by rfl) h4
  let p : FourthPath := ⟨a,b,first⟩
  let tail : Four := ⟨base,rest⟩
  refine ⟨p,tail,?_,hfirst.start_eq,⟨hbase,hrest,?_⟩,four_ext hbe he⟩
  · change Realizes G (fourthInputs a b) first.start first
    rwa [hfirst.start_eq]
  · simpa only [he,join] using hy

theorem openFive_split {k : Nat} {s t : Nat × Nat} {h : Five} (hh : OpenFive (k+1) s t h) :
    ∃ p : FifthPath, ∃ tail : Five,
      Realizes G (fourthInputs p.a p.b) p.fourth.start p.fourth ∧
      Realizes G p.fourth.ports p.fifth.start p.fifth ∧
      (p.fourth.start,p.fifth.start)=s ∧
      OpenFive k (p.fourth.stop,p.fifth.stop) t tail ∧ h=joinFive (blockFive p) tail := by
  obtain ⟨hb,h5,ht⟩ := hh
  obtain ⟨p4,base,h4,he4,hbase,hbe⟩ := openFour_split hb
  rw [schedule_succ,hbe] at h5
  obtain ⟨first,rest,hfirst,hrest,he⟩ := realizes_split G (schedule k)
    p4.fourth.ports base.fourth.ports (realizes_lengths h4).2.2.2 h5
  let p : FifthPath := ⟨p4.a,p4.b,p4.fourth,first⟩
  let tail : Five := ⟨base,rest⟩
  refine ⟨p,tail,h4,?_,Prod.ext he4 hfirst.start_eq,⟨hbase,hrest,?_⟩,five_ext hbe he⟩
  · change Realizes G p4.fourth.ports first.start first
    rwa [hfirst.start_eq]
  · simpa only [he,join] using ht

def headFour (h : Four) : FourthPath :=
  ⟨h.base.three.carries.getD 0 false,h.base.three.carries.getD 1 false,takeTrace 5 h.fourth⟩
def tailFour (h : Four) : Four := ⟨dropThree 5 h.base,dropTrace 5 h.fourth⟩
def headFive (h : Five) : FifthPath :=
  ⟨(headFour h.base).a,(headFour h.base).b,(headFour h.base).fourth,takeTrace 5 h.fifth⟩
def tailFive (h : Five) : Five := ⟨tailFour h.base,dropTrace 5 h.fifth⟩

theorem headFour_join {p : FourthPath} {k y : Nat} {h : Four}
    (hp : Realizes G (fourthInputs p.a p.b) p.fourth.start p.fourth)
    (hh : OpenFour k p.fourth.stop y h) : headFour (joinFour (blockFour p) h)=p := by
  have he : takeTrace 5 (join p.fourth h.fourth)=p.fourth := takeTrace_join hp hh.2.1
  change (⟨p.a,p.b,takeTrace 5 (join p.fourth h.fourth)⟩ : FourthPath)=p
  rw [he]

theorem tailFour_join {p : FourthPath} {k y : Nat} {h : Four}
    (hp : Realizes G (fourthInputs p.a p.b) p.fourth.start p.fourth)
    (hh : OpenFour k p.fourth.stop y h) : tailFour (joinFour (blockFour p) h)=h :=
  four_ext (dropThree_join p.a p.b hh.1) (dropTrace_join hp hh.2.1)

theorem headFive_join {p : FifthPath} {k : Nat} {t : Nat × Nat} {h : Five}
    (h4 : Realizes G (fourthInputs p.a p.b) p.fourth.start p.fourth)
    (h5 : Realizes G p.fourth.ports p.fifth.start p.fifth)
    (hh : OpenFive k (p.fourth.stop,p.fifth.stop) t h) : headFive (joinFive (blockFive p) h)=p := by
  have he4 := headFour_join (p := ⟨p.a,p.b,p.fourth⟩) h4 hh.1
  have he5 : takeTrace 5 (join p.fifth h.fifth)=p.fifth := takeTrace_join h5 hh.2.1
  change (⟨(headFour _).a,(headFour _).b,(headFour _).fourth,takeTrace 5 _⟩ : FifthPath)=p
  dsimp only [joinFive,blockFive]
  rw [he4,he5]

theorem tailFive_join {p : FifthPath} {k : Nat} {t : Nat × Nat} {h : Five}
    (h4 : Realizes G (fourthInputs p.a p.b) p.fourth.start p.fourth)
    (h5 : Realizes G p.fourth.ports p.fifth.start p.fifth)
    (hh : OpenFive k (p.fourth.stop,p.fifth.stop) t h) : tailFive (joinFive (blockFive p) h)=h :=
  five_ext (tailFour_join h4 hh.1) (dropTrace_join h5 hh.2.1)

end P196.PaperAdjacentTransferCounts
