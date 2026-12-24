import P196.DigitCarry.Centres.PairSourceClosure.Physical

/-! The exact source-only relaxation. Each pair retains its physical
outer alphabet and decimal weight; correlations between distinct pairs
are deliberately relaxed. The residue set is complete for every number
of pairs, not only the numerical sample laps in the source. -/

namespace PaperPairSourceClosure

open PaperBulkLinearCharges PaperCentreBoundaryFlux

private instance (M x y : Int) : Decidable (Cong M x y) := by
  unfold Cong
  infer_instance

def alphabet (even : Bool) : List Int := if even then evenAlphabet else oddAlphabet
def residues : List Int := (List.range 99).map (fun j : Nat=>(j:Int))

theorem mem_residues (z : Int) : z∈residues ↔ 0≤z ∧ z<99 := by
  constructor
  · intro hz
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hz
    have hh:=List.mem_range.mp hj
    omega
  · intro hz
    exact List.mem_map.mpr ⟨z.toNat,List.mem_range.mpr (by omega),by omega⟩

theorem residues_nodup : residues.Nodup := by decide +kernel

theorem power99_inverse (h : Nat) : Cong 99 ((10:Int)^h*(10:Int)^h) 1 := by
  induction h with
  | zero => exact Cong.refl 99 1
  | succ h ih =>
    have he : (10:Int)^(h+1)*(10:Int)^(h+1)=100*((10:Int)^h*(10:Int)^h) := by
      rw [Int.pow_succ]
      change ((10:Int)^h*10)*((10:Int)^h*10)=(10*10)*((10:Int)^h*(10:Int)^h)
      ac_rfl
    rw [he]
    have hh:=ih.mul_left 100
    simp only [Int.mul_one] at hh
    exact hh.trans (by unfold Cong; decide)

theorem scaled_shift_cancel (h : Nat) (a z v : Int) :
    Cong 11 z (a+(10:Int)^h*v) ↔ Cong 11 ((10:Int)^h*(z-a)) v := by
  have hinv : Cong 11 ((10:Int)^h*(10:Int)^h) 1 :=
    Int.dvd_trans (by decide : (11:Int)∣99) (power99_inverse h)
  constructor
  · intro hz
    have hh:=(hz.sub (Cong.refl 11 a)).mul_left ((10:Int)^h)
    have hcancel : a+(10:Int)^h*v-a=(10:Int)^h*v := by omega
    rw [hcancel] at hh
    have hi:=hinv.mul_right v
    simp only [Int.one_mul,Int.mul_assoc] at hi
    exact hh.trans hi
  · intro hz
    have hh:=hz.mul_left ((10:Int)^h)
    have hi:=hinv.mul_right (z-a)
    simp only [Int.one_mul,Int.mul_assoc] at hi
    have hr:=(hi.symm.trans hh).add (Cong.refl 11 a)
    have hl : z-a+a=z := by omega
    have he : (10:Int)^h*v+a=a+(10:Int)^h*v := by omega
    rwa [hl,he] at hr

theorem scaled_alphabet_mod11 (even : Bool) (h : Nat) (a z : Int) :
    (∃ v,v∈alphabet even ∧ Cong 11 z (a+(10:Int)^h*v)) ↔
      (if even then ¬Cong 11 z (a-(10:Int)^h) else True) := by
  have hneg : a+(10:Int)^h*(-1)=a-(10:Int)^h := by omega
  have forbidden : Cong 11 z (a-(10:Int)^h) ↔ ((10:Int)^h*(z-a))%11=10 := by
    rw [←hneg,scaled_shift_cancel,cong_iff_emod]
    rfl
  cases even
  · simp only [alphabet,Bool.false_eq_true,if_false]
    constructor
    · intro _; trivial
    · intro _
      let r:=((10:Int)^h*(z-a))%11
      obtain ⟨v,hv,he⟩:=odd_alphabet_covers_mod11 r
        (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
      refine ⟨v,hv,(scaled_shift_cancel h a z v).mpr ?_⟩
      exact (cong_iff_emod 11 _ _).mpr he.symm
  · simp only [alphabet,if_true]
    constructor
    · rintro ⟨v,hv,hz⟩
      have hh:=(even_alphabet_mod11 _).mp ⟨v,hv,(scaled_shift_cancel h a z v).mp hz⟩
      intro hb
      exact hh (forbidden.mp hb)
    · intro hn
      have hm : ((10:Int)^h*(z-a))%11≠10 := fun hh=>hn (forbidden.mpr hh)
      obtain ⟨v,hv,hz⟩:=(even_alphabet_mod11 _).mpr hm
      exact ⟨v,hv,(scaled_shift_cancel h a z v).mpr hz⟩

def sourceStep (S : List Int) (even : Bool) (h : Nat) (a : Int) : List Int :=
  residues.filter (fun z=>decide (∃ s,s∈S ∧ ∃ v,v∈alphabet even ∧
    Cong 99 z (22*s+a+(10:Int)^h*v)))

theorem mem_sourceStep (S : List Int) (even : Bool) (h : Nat) (a z : Int) :
    z∈sourceStep S even h a ↔ 0≤z ∧ z<99 ∧
      ∃ s,s∈S ∧ ∃ v,v∈alphabet even ∧ Cong 99 z (22*s+a+(10:Int)^h*v) := by
  rw [sourceStep,List.mem_filter,decide_eq_true_eq,mem_residues]
  exact ⟨fun h=>⟨h.1.1,h.1.2,h.2⟩,fun h=>⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

def Covers9 (S : List Int) : Prop := ∀ r : Int,∃ s,s∈S ∧ Cong 9 s r

theorem sourceStep_covers9 (S : List Int) (even : Bool) (h : Nat) (a : Int)
    (hne : S≠[]) : Covers9 (sourceStep S even h a) := by
  obtain ⟨s,hs⟩:=List.exists_mem_of_ne_nil S hne
  intro r
  let x:=r-22*s-a
  obtain ⟨v,hv,hvmod⟩:=alphabet_covers_mod9 even (x%9)
    (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
  have hv9 : Cong 9 v x := (cong_iff_emod 9 _ _).mpr hvmod
  have hp:=(decimal_power_mod9 h).mul_right v
  simp only [Int.one_mul] at hp
  have he:=(Cong.refl 9 (22*s+a)).add (hp.trans hv9)
  have hx : 22*s+a+x=r := by dsimp only [x]; omega
  rw [hx] at he
  let z:=(22*s+a+(10:Int)^h*v)%99
  have hz99 : Cong 99 z (22*s+a+(10:Int)^h*v) := cong_mod 99 _
  have hz9 : Cong 9 z (22*s+a+(10:Int)^h*v) :=
    Int.dvd_trans (by decide : (9:Int)∣99) hz99
  refine ⟨z,(mem_sourceStep S even h a z).mpr ⟨?_,?_,s,hs,v,hv,hz99⟩,hz9.trans he⟩
  · exact Int.emod_nonneg _ (by decide)
  · exact Int.emod_lt_of_pos _ (by decide)

theorem covers9_nonempty (S : List Int) (h : Covers9 S) : S≠[] := by
  obtain ⟨s,hs,_⟩:=h 0
  intro he
  rw [he] at hs
  contradiction

theorem prior9_lift (S : List Int) (hS : Covers9 S) (z a v : Int) :
    ∃ s,s∈S ∧ Cong 9 z (22*s+a+v) := by
  obtain ⟨s,hs,hc⟩:=hS (7*(z-a-v))
  have hm:=(cong_iff_emod 9 _ _).mp hc
  refine ⟨s,hs,(cong_iff_emod 9 _ _).mpr ?_⟩
  omega

theorem sourceStep_exact (S : List Int) (hS : Covers9 S)
    (even : Bool) (h : Nat) (a z : Int) :
    z∈sourceStep S even h a ↔ 0≤z ∧ z<99 ∧
      (if even then ¬Cong 11 z (a-(10:Int)^h) else True) := by
  rw [mem_sourceStep]
  constructor
  · rintro ⟨hz0,hz1,s,hs,v,hv,hz⟩
    have hc11 : Cong 11 z (a+(10:Int)^h*v) := by
      have hh : Cong 11 z (22*s+a+(10:Int)^h*v) :=
        Int.dvd_trans (by decide : (11:Int)∣99) hz
      have he : Cong 11 (22*s+a+(10:Int)^h*v) (a+(10:Int)^h*v) := by
        unfold Cong
        exact ⟨2*s,by omega⟩
      exact hh.trans he
    exact ⟨hz0,hz1,(scaled_alphabet_mod11 even h a z).mp ⟨v,hv,hc11⟩⟩
  · rintro ⟨hz0,hz1,hproj⟩
    obtain ⟨v,hv,hc11⟩:=(scaled_alphabet_mod11 even h a z).mpr hproj
    obtain ⟨s,hs,hc9⟩:=prior9_lift S hS z a ((10:Int)^h*v)
    have he : Cong 11 (a+(10:Int)^h*v) (22*s+a+(10:Int)^h*v) := by
      unfold Cong
      exact ⟨-2*s,by omega⟩
    exact ⟨hz0,hz1,s,hs,v,hv,(congruence99_iff _ _).mpr ⟨hc9,hc11.trans he⟩⟩

def relaxed (parity : Nat→Bool) (exponent : Nat→Nat) (exterior : Nat→Int) : Nat→List Int
  | 0 => [0]
  | n+1 => sourceStep (relaxed parity exponent exterior n) (parity n) (exponent n) (exterior n)

theorem relaxed_covers9 (parity : Nat→Bool) (exponent : Nat→Nat) (exterior : Nat→Int)
    (n : Nat) (hn : 0<n) : Covers9 (relaxed parity exponent exterior n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    apply sourceStep_covers9
    cases n with
    | zero => simp [relaxed]
    | succ n => exact covers9_nonempty _ (ih (by omega))

theorem relaxed_exact (parity : Nat→Bool) (exponent : Nat→Nat) (exterior : Nat→Int)
    (n : Nat) (hn : 1≤n) (z : Int) :
    z∈relaxed parity exponent exterior (n+1) ↔ 0≤z ∧ z<99 ∧
      (if parity n then ¬Cong 11 z (exterior n-(10:Int)^exponent n) else True) :=
  sourceStep_exact _ (relaxed_covers9 parity exponent exterior n (by omega))
    (parity n) (exponent n) (exterior n) z

def missingClass (r : Int) : List Int :=
  residues.filter (fun z=>decide (z%11≠r%11))

theorem missingClass_count (r : Int) : (missingClass r).length=90 := by
  have data : ∀ j : Nat,j<11 → (missingClass (j:Int)).length=90 := by
    decide +kernel
  have h0:=Int.emod_nonneg r (by decide : (11:Int)≠0)
  have h1:=Int.emod_lt_of_pos r (by decide : (0:Int)<11)
  have he : missingClass r=missingClass ((r%11).toNat:Int) := by
    simp only [missingClass,show ((r%11).toNat:Int)=r%11 by omega,Int.emod_emod]
  rw [he]
  exact data _ (by omega)

theorem sourceStep_list (S : List Int) (hS : Covers9 S)
    (even : Bool) (h : Nat) (a : Int) :
    sourceStep S even h a=if even then missingClass (a-(10:Int)^h) else residues := by
  have hh : sourceStep S even h a=
      residues.filter (fun z=>decide (if even then ¬Cong 11 z (a-(10:Int)^h) else True)) := by
    apply List.filter_congr
    intro z hz
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have hb:=(mem_residues z).mp hz
    have he:=sourceStep_exact S hS even h a z
    rw [mem_sourceStep] at he
    exact ⟨fun hw=>(he.mp ⟨hb.1,hb.2,hw⟩).2.2,
      fun hw=>(he.mpr ⟨hb.1,hb.2,hw⟩).2.2⟩
  rw [hh]
  cases even
  · simp only [Bool.false_eq_true,if_false,decide_true]
    exact List.filter_eq_self.mpr (fun _ _=>rfl)
  · simp only [if_true,missingClass,cong_iff_emod]

theorem relaxed_nodup (parity : Nat→Bool) (exponent : Nat→Nat) (exterior : Nat→Int)
    (n : Nat) : (relaxed parity exponent exterior n).Nodup := by
  cases n with
  | zero => change ([0]:List Int).Nodup; decide
  | succ n => exact List.Pairwise.filter _ residues_nodup

theorem relaxed_list (parity : Nat→Bool) (exponent : Nat→Nat) (exterior : Nat→Int)
    (n : Nat) (hn : 1≤n) :
    relaxed parity exponent exterior (n+1)=
      if parity n then missingClass (exterior n-(10:Int)^exponent n) else residues :=
  sourceStep_list _ (relaxed_covers9 parity exponent exterior n (by omega))
    (parity n) (exponent n) (exterior n)

theorem relaxed_count (parity : Nat→Bool) (exponent : Nat→Nat) (exterior : Nat→Int)
    (n : Nat) (hn : 1≤n) :
    (relaxed parity exponent exterior (n+1)).length=if parity n then 90 else 99 := by
  rw [relaxed_list parity exponent exterior n hn]
  cases parity n
  · simp only [Bool.false_eq_true,if_false,residues,List.length_map,List.length_range]
  · simp only [if_true,missingClass_count]

def sourceParity (n j : Nat) : Bool := (n+j)%2==0
def sourceExponent (n j : Nat) : Nat :=
  if (n+j)%2=0 then (n+j+1)/2 else (n+j+1)/2-1
def rec2PairExterior (L j : Nat) : Int :=
  (10:Int)^L*(2*exteriorSource (2*j) (L-11)+exteriorSource (2*j+1) (L-11))
def rec2Relaxed (n L k : Nat) : List Int :=
  relaxed (sourceParity n) (sourceExponent n) (rec2PairExterior L) (96*k)

theorem rec2_relaxed_count (n L k : Nat) (hk : 0<k) :
    (rec2Relaxed n L k).Nodup ∧
      (rec2Relaxed n L k).length=if n%2=0 then 99 else 90 := by
  refine ⟨relaxed_nodup _ _ _ _,?_⟩
  unfold rec2Relaxed
  have hn : 96*k=(96*k-1)+1 := by omega
  rw [hn,relaxed_count _ _ _ _ (by omega)]
  unfold sourceParity
  by_cases he : n%2=0
  · have hh : (n+(96*k-1))%2≠0 := by omega
    simp only [he,if_true,hh,beq_iff_eq,if_false]
  · have hh : (n+(96*k-1))%2=0 := by omega
    simp only [he,if_false,hh,beq_self_eq_true,if_true]

theorem rec2_even_all_residues (n L k : Nat) (hk : 0<k) (he : n%2=0) :
    rec2Relaxed n L k=residues := by
  unfold rec2Relaxed
  rw [show 96*k=(96*k-1)+1 by omega,relaxed_list _ _ _ _ (by omega)]
  have hh : (n+(96*k-1))%2≠0 := by omega
  simp only [sourceParity,beq_iff_eq,hh,if_false]

end PaperPairSourceClosure
