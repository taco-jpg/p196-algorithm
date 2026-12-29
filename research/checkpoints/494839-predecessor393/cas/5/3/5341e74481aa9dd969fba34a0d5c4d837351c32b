import P196.W20ScalarT240.Terminal65ThirteenEightNineFifthActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal64Five65NineExcluded
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem drop_one_getD (q : List Nat) (i : Nat) :
    (q.drop 1).getD i 0=q.getD (i+1) 0 := by cases q <;> rfl

private theorem getD_bound (q : List Nat) :
    (∀ x ∈ q,x≤18) → ∀ i,q.getD i 0≤18 := by
  induction q with
  | nil => intro _ i; simp
  | cons x q ih =>
      intro hq i
      cases i with
      | zero => exact hq x (by simp)
      | succ i => exact ih (fun y hy => hq y (by simp [hy])) i

private theorem moving_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t=1)
    (i : Nat) (hi : i+1<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) (i+1)+
      highDigitAt src (scalarCarry t) i := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).drop 1).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.2
  rw [drop_one_getD] at ht
  have hr := rawWindow_getD width t (i+1) src hi
  simp only [hg,Nat.one_ne_zero,show i+1≠0 by omega,
    ↓reduceIte,Nat.add_sub_cancel] at hr
  exact ht.symm.trans hr

/-- A source64 fourth coefficient5 is incompatible with the SAME65
prefix[5,13,8,9]. The accepted65 profile supplies its fifth lower bound. -/
theorem caps_phase64_five_phase65_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 6≤width)
    (entry64 : (rows.getD (base+64) []).getD 3 0=5)
    (entry65 : (rows.getD (base+65) []).take 4=[5,13,8,9]) : False := by
  let src := rows.getD (base+64) []
  let dst := rows.getD (base+65) []
  let l := leftLow (base+64) (cut (base+64))
  let c := scalarCarry (base+64)
  have ht : base+64<240 := by omega
  have hn : (base+64+1)%240=base+65 := by omega
  have he : edgeB width (base+64) src dst=true := by
    have h := actual_edge width rows hc (base+64) ht
    rw [hn] at h
    exact h
  have hg : clock (base+64)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have ha : advance (base+64)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have ports := edge_ports width (base+64) src dst he
  have i3 : 3<src.length := by rw [ports.1]; omega
  have i4 : 4<src.length := by rw [ports.1]; omega
  have i5 : 5<src.length := by rw [ports.1]; omega
  change src.getD 3 0=5 at entry64
  have low3 : lowCarryAt src l 3≤1 := ports.2.2.2.1 3
  have low4rec := lowCarryAt_succ src l 3 i3
  rw [entry64] at low4rec
  change lowCarryAt src l 4=(5+lowCarryAt src l 3)/10 at low4rec
  have low4 : lowCarryAt src l 4=0 := by
    rw [low4rec]
    exact Nat.div_eq_of_lt (by omega)
  let R := src.getD 4 0
  let D := highCarryAt src c 5
  have rb : R≤18 := getD_bound src ports.2.2.1 4
  have db : D≤1 := ports.2.2.2.2.1 5
  have carry4 := highCarryAt_eq src c 4 i4
  have image4 := moving_cell width (base+64) src dst he hg ha 3 (by omega)
  have value4 := take_value (rows.getD (base+65) []) [5,13,8,9] 4 3 (by decide) entry65
  change dst.getD 3 0=9 at value4
  rw [value4,lowDigitAt_eq src l 4 i4,highDigitAt_eq src c 3 i3,
    low4,entry64,carry4] at image4
  have inverse : R=4 ∨ R=13 := by
    change 9=R%10+(5+(R+D)/10)%10 at image4
    have quotient : (R+D)/10≤1 := by omega
    have outer : (5+(R+D)/10)%10=5+(R+D)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [outer] at image4
    have quotientCases : (R+D)/10=0 ∨ (R+D)/10=1 := by omega
    rcases quotientCases with zero | one
    · left
      have small : R<10 := by omega
      rw [zero,Nat.mod_eq_of_lt small] at image4
      omega
    · right
      rw [one] at image4
      by_cases small : R<10
      · rw [Nat.mod_eq_of_lt small] at image4
        omega
      · have remainder : R%10=R-10 := by omega
        rw [remainder] at image4
        omega
  have high4 : (R+D)%10≤5 := by
    rcases inverse with h | h <;> omega
  have image5 := moving_cell width (base+64) src dst he hg ha 4 (by omega)
  rw [lowDigitAt_eq src l 5 i5,highDigitAt_eq src c 4 i4] at image5
  change dst.getD 4 0=(src.getD 5 0+lowCarryAt src l 5)%10+(R+D)%10 at image5
  have low5 : (src.getD 5 0+lowCarryAt src l 5)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  have upper : dst.getD 4 0≤14 := by omega
  obtain ⟨w,A,B,C,D65,later⟩ :=
    Terminal65ThirteenEightNineFifth.caps_phase65_thirteen_eight_nine_fifth_profile
      width rows hc base hb entry65
  have values : dst.getD 4 0∈[16,17,18] := by
    simpa only [later.wval] using later.selected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at values
  omega

#print axioms caps_phase64_five_phase65_nine_excluded
end W20ScalarT240.Terminal64Five65NineExcluded
