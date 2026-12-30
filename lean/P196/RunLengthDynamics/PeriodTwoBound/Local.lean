import P196.InterfaceDynamics.Isolation.FiniteStep
import P196.PeriodicCarryStructure.TwoCellCycles.Main

/-! Actual two-sided carries on a finite periodic interval. The local
contraction is derived from literal agreement, not a future bulk premise. -/

namespace PaperPeriodTwoBound

open Agent109 PaperRunRewrite PaperIsolatedInterfaces

def alt (a b : Nat) (i : Int) : Nat := if i%2=0 then a else b

theorem alt_pair (a b : Nat) (i : Int) :
    (alt a b i=a ∧ alt a b (i+1)=b) ∨ (alt a b i=b ∧ alt a b (i+1)=a) := by
  have hi : i%2=0 ∨ i%2=1 := by omega
  rcases hi with hi | hi
  · have hn : (i+1)%2≠0 := by omega
    exact Or.inl ⟨by simp [alt,hi],by simp [alt,hn]⟩
  · have hz : i%2≠0 := by omega
    have hn : (i+1)%2=0 := by omega
    exact Or.inr ⟨by simp [alt,hz],by simp [alt,hn]⟩

theorem alt_two (a b : Nat) (i : Int) : alt a b (i+2)=alt a b i := by
  have he : (i+2)%2=i%2 := by omega
  simp only [alt,he]

theorem alt_prev_next (a b : Nat) (i : Int) : alt a b (i-1)=alt a b (i+1) := by
  have h:=alt_two a b (i-1)
  simpa only [show i-1+2=i+1 by omega] using h.symm

theorem alt_non9_pair (a b : Nat) (i : Int) (hn : a≠9 ∨ b≠9) :
    alt a b i≠9 ∨ alt a b (i+1)≠9 := by
  rcases alt_pair a b i with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · simpa only [h0,h1] using hn
  · rw [h0,h1]
    exact hn.elim Or.inr Or.inl

theorem alt_bound (a b : Nat) (ha : a≤18) (hb : b≤18) (i : Int) : alt a b i≤18 := by
  unfold alt
  split <;> assumption

theorem alt_emission (a b c d : Nat) (i : Int) :
    g (alt a b i) (alt c d i)=alt (g a c) (g b d) i := by
  unfold alt
  split <;> rfl

theorem alt_double (a b : Nat) (i : Int) : alt a b i+alt a b i=alt (2*a) (2*b) i := by
  unfold alt
  split <;> omega

theorem alt_adjacent_sum (a b : Nat) (i : Int) : alt a b i+alt a b (i-1)=a+b := by
  have h:=alt_pair a b (i-1)
  rw [show i-1+1=i by omega] at h
  rcases h with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;> rw [h0,h1] <;> omega

theorem periodic_left (a b : Nat) (c : PaperTwoCell.Carries)
    (hc : PaperTwoCell.Low 10 (a,b) c) : LeftCarry (alt a b) (alt c.1 c.2) := by
  constructor
  · intro i
    unfold alt
    split
    · exact hc.bit0
    · exact hc.bit1
  · intro i
    have hi : i%2=0 ∨ i%2=1 := by omega
    rcases hi with hi | hi
    · have hn : (i+1)%2≠0 := by omega
      simpa only [alt,hi,hn,if_true,if_false,f] using hc.at0
    · have hz : i%2≠0 := by omega
      have hn : (i+1)%2=0 := by omega
      simpa only [alt,hz,hn,if_true,if_false,f] using hc.at1

theorem periodic_right (a b : Nat) (c : PaperTwoCell.Carries)
    (hc : PaperTwoCell.Low 10 (a,b) c) : RightCarry (alt a b) (alt c.1 c.2) := by
  have hl:=periodic_left a b c hc
  exact ⟨hl.1,fun i => (alt_prev_next c.1 c.2 i).trans (hl.2 i)⟩

theorem left_agree_two (u v c d : Row) (hu : ∀ i,u i≤18) (hv : ∀ i,v i≤18)
    (hc : LeftCarry u c) (hd : LeftCarry v d) (i : Int)
    (h1 : u (i-1)=v (i-1)) (h2 : u (i-2)=v (i-2))
    (hn : v (i-1)≠9 ∨ v (i-2)≠9) : c i=d i := by
  rcases hn with hn | hn
  · have he:=reset_left u c hc i (hu _) (by rw [h1]; exact hn)
    rw [h1] at he
    exact he.trans (reset_left v d hd i (hv _) hn).symm
  · have heq : i-1-1=i-2 := by omega
    have he:=reset_left u c hc (i-1) (hu _) (by rw [heq,h2]; exact hn)
    have he':=reset_left v d hd (i-1) (hv _) (by rw [heq]; exact hn)
    rw [heq,h2] at he
    rw [heq] at he'
    have hs : c (i-1)=d (i-1) := he.trans he'.symm
    have hci:=hc.2 (i-1)
    have hdi:=hd.2 (i-1)
    rw [show i-1+1=i by omega] at hci hdi
    rw [hci,hdi,h1,hs]

theorem right_agree_two (u v c d : Row) (hu : ∀ i,u i≤18) (hv : ∀ i,v i≤18)
    (hc : RightCarry u c) (hd : RightCarry v d) (i : Int)
    (h1 : u (i+1)=v (i+1)) (h2 : u (i+2)=v (i+2))
    (hn : v (i+1)≠9 ∨ v (i+2)≠9) : c i=d i := by
  rcases hn with hn | hn
  · have he:=reset_right u c hc i (hu _) (by rw [h1]; exact hn)
    rw [h1] at he
    exact he.trans (reset_right v d hd i (hv _) hn).symm
  · have heq : i+1+1=i+2 := by omega
    have he:=reset_right u c hc (i+1) (hu _) (by rw [heq,h2]; exact hn)
    have he':=reset_right v d hd (i+1) (hv _) (by rw [heq]; exact hn)
    rw [heq,h2] at he
    rw [heq] at he'
    have hs : c (i+1)=d (i+1) := he.trans he'.symm
    have hci:=hc.2 (i+1)
    have hdi:=hd.2 (i+1)
    rw [show i+1-1=i by omega] at hci hdi
    rw [hci,hdi,h1,hs]

def ConstantOn (q : Row) (lo hi : Int) : Prop := ∃ s,∀ i,lo≤i → i<hi → q i=s
def PeriodicOn (q : Row) (lo hi : Int) : Prop := ∃ a b,∀ i,lo≤i → i<hi → q i=alt a b i

theorem constant_periodic (q : Row) (lo hi : Int) (h : ConstantOn q lo hi) :
    PeriodicOn q lo hi := by
  obtain ⟨s,hs⟩:=h
  exact ⟨s,s,fun i hi hj => by rw [hs i hi hj]; simp [alt]⟩

theorem neutral_left (u : Profile) (lo hi i : Int)
    (h : ∀ j,lo≤j → j<hi → u.row j=9) (hli : lo≤i) (hih : i≤hi) :
    u.left i=u.left lo := by
  have hs : LeftCarry (fun _ => 9) (fun _ => u.left lo) :=
    ⟨fun _ => u.left_spec.1 lo,fun _ => (f_nine _ (u.left_spec.1 lo)).symm⟩
  have he:=forward_agreement u.row (fun _ => 9) u.left (fun _ => u.left lo)
    u.left_spec hs lo (i-lo).toNat rfl (fun j hj hk => h j hj (by omega))
  simpa only [show lo+((i-lo).toNat : Int)=i by omega] using he

theorem neutral_right (u : Profile) (lo hi i : Int)
    (h : ∀ j,lo≤j → j<hi → u.row j=9) (hli : lo≤i) (hih : i<hi) :
    u.right i=u.right (hi-1) := by
  have hs : RightCarry (fun _ => 9) (fun _ => u.right (hi-1)) :=
    ⟨fun _ => u.right_spec.1 _,fun _ => (f_nine _ (u.right_spec.1 _)).symm⟩
  have he:=backward_agreement u.row (fun _ => 9) u.right (fun _ => u.right (hi-1))
    u.right_spec hs (hi-1) (hi-1-i).toNat rfl (fun j hj hk => h j (by omega) (by omega))
  simpa only [show hi-1-((hi-1-i).toNat : Int)=i by omega] using he

theorem constant_step (u : Profile) (d : Bool) (lo hi : Int)
    (h : ConstantOn u.row lo hi) : ConstantOn (u.update d).row (lo+2) (hi-2) := by
  obtain ⟨s,hs⟩:=h
  have hd : offset d=0 ∨ offset d=1 := by cases d <;> simp [offset]
  by_cases hn : s=9
  · subst s
    refine ⟨g 9 (u.left lo)+g 9 (u.right (hi-1)),?_⟩
    intro i hli hih
    change updateRow d u i=_
    rw [updateRow,hs i (by omega) (by omega),hs (i-offset d) (by omega) (by omega),
      neutral_left u lo hi i hs (by omega) (by omega),
      neutral_right u lo hi (i-offset d) hs (by omega) (by omega)]
  · refine ⟨g s (kOf s)+g s (kOf s),?_⟩
    intro i hli hih
    have hl:=reset_left u.row u.left u.left_spec i (u.bounded _)
      (by rw [hs (i-1) (by omega) (by omega)]; exact hn)
    have hr:=reset_right u.row u.right u.right_spec (i-offset d) (u.bounded _)
      (by rw [hs (i-offset d+1) (by omega) (by omega)]; exact hn)
    rw [hs (i-1) (by omega) (by omega)] at hl
    rw [hs (i-offset d+1) (by omega) (by omega)] at hr
    change updateRow d u i=_
    rw [updateRow,hs i (by omega) (by omega),hs (i-offset d) (by omega) (by omega),hl,hr]

theorem periodic_local_output (u : Profile) (a b : Nat) (ha : a≤18) (hb : b≤18)
    (c : PaperTwoCell.Carries) (hc : PaperTwoCell.Low 10 (a,b) c)
    (hn : a≠9 ∨ b≠9) (lo hi : Int)
    (h : ∀ j,lo≤j → j<hi → u.row j=alt a b j)
    (d : Bool) (i : Int) (hli : lo+2≤i) (hih : i<hi-2) :
    (u.update d).row i = if d then g a c.1+g b c.2 else alt (2*g a c.1) (2*g b c.2) i := by
  have hd : offset d=0 ∨ offset d=1 := by cases d <;> simp [offset]
  have hnL : alt a b (i-1)≠9 ∨ alt a b (i-2)≠9 := by
    have hh:=alt_non9_pair a b (i-2) hn
    rw [show i-2+1=i-1 by omega] at hh
    exact hh.elim Or.inr Or.inl
  have hl:=left_agree_two u.row (alt a b) u.left (alt c.1 c.2) u.bounded
    (alt_bound a b ha hb) u.left_spec (periodic_left a b c hc) i
    (h (i-1) (by omega) (by omega)) (h (i-2) (by omega) (by omega)) hnL
  have hnR : alt a b (i-offset d+1)≠9 ∨ alt a b (i-offset d+2)≠9 := by
    simpa only [show i-offset d+1+1=i-offset d+2 by omega] using
      alt_non9_pair a b (i-offset d+1) hn
  have hr:=right_agree_two u.row (alt a b) u.right (alt c.1 c.2) u.bounded
    (alt_bound a b ha hb) u.right_spec (periodic_right a b c hc) (i-offset d)
    (h (i-offset d+1) (by omega) (by omega))
    (h (i-offset d+2) (by omega) (by omega)) hnR
  change updateRow d u i=_
  rw [updateRow,h i (by omega) (by omega),h (i-offset d) (by omega) (by omega),hl,hr,
    alt_emission,alt_emission]
  cases d with
  | false => simpa only [offset,Bool.false_eq_true,if_false,Int.sub_zero] using
      alt_double (g a c.1) (g b c.2) i
  | true => simpa only [offset,if_true] using alt_adjacent_sum (g a c.1) (g b c.2) i

theorem periodic_step (u : Profile) (d : Bool) (lo hi : Int)
    (h : PeriodicOn u.row lo hi) :
    PeriodicOn (u.update d).row (lo+2) (hi-2) ∧
      (d=true → ConstantOn (u.update d).row (lo+2) (hi-2)) := by
  by_cases he : hi≤lo+4
  · exact ⟨⟨0,0,fun i hli hih => by omega⟩,fun _ => ⟨0,fun i hli hih => by omega⟩⟩
  obtain ⟨a,b,hr⟩:=h
  have hab : a≤18 ∧ b≤18 := by
    have h0:=u.bounded lo
    have h1:=u.bounded (lo+1)
    rw [hr lo (by omega) (by omega)] at h0
    rw [hr (lo+1) (by omega) (by omega)] at h1
    rcases alt_pair a b lo with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
  by_cases hn : a=9 ∧ b=9
  · have hs : ConstantOn u.row lo hi := by
      refine ⟨9,fun i hli hih => ?_⟩
      rw [hr i hli hih,hn.1,hn.2]
      simp [alt]
    have hh:=constant_step u d lo hi hs
    exact ⟨constant_periodic _ _ _ hh,fun _ => hh⟩
  · have hn' : a≠9 ∨ b≠9 := by
      by_cases ha : a=9
      · exact Or.inr (fun hb => hn ⟨ha,hb⟩)
      · exact Or.inl ha
    obtain ⟨c,hc⟩:=PaperTwoCell.low_exists (b:=10) (w:=(a,b)) ⟨by decide,hab.1,hab.2⟩
    have hh:=periodic_local_output u a b hab.1 hab.2 c hc hn' lo hi hr d
    cases d with
    | false =>
      refine ⟨⟨2*g a c.1,2*g b c.2,?_⟩,by intro h; contradiction⟩
      intro i hli hih
      simpa using hh i hli hih
    | true =>
      have hs : ConstantOn (u.update true).row (lo+2) (hi-2) :=
        ⟨g a c.1+g b c.2,fun i hli hih => by simpa using hh i hli hih⟩
      exact ⟨constant_periodic _ _ _ hs,fun _ => hs⟩

end PaperPeriodTwoBound
