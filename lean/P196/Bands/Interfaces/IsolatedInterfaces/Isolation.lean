import P196.Bands.Interfaces.IsolatedInterfaces.Itinerary

/-! Reset-ended agreement windows and the precise 2m+3 sufficient
separation. The update is always the unique-carry update defined above. -/

namespace PaperIsolatedInterfaces

open Agent109 PaperRunRewrite

def Agree (u v : Profile) (a b : Int) : Prop :=
  ∀ i,a≤i → i<b → u.row i=v.row i

theorem backward_agreement (u v c d : Row) (hc : RightCarry u c) (hd : RightCarry v d)
    (a : Int) (n : Nat) (h0 : c a=d a)
    (hu : ∀ i,a-(n:Int)<i → i≤a → u i=v i) :
    c (a-(n:Int))=d (a-(n:Int)) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
      have he:=ih (fun i hi hj=>hu i (by omega) hj)
      have hs:=hu (a-(n:Int)) (by omega) (by omega)
      have hk : a-((n+1:Nat):Int)=a-(n:Int)-1 := by omega
      rw [hk,hc.2,hd.2,he,hs]

theorem agree_left_carry (u v : Profile) (a b i : Int) (h : Agree u v a b)
    (hn : u.row a≠9) (hai : a<i) (hib : i≤b) : u.left i=v.left i := by
  have hab : a<b := by omega
  have he : u.row a=v.row a:=h a (by omega) hab
  have hs : a+1-1=a := by omega
  have hu:=reset_left u.row u.left u.left_spec (a+1) (u.bounded _)
    (by rw [hs]; exact hn)
  have hv:=reset_left v.row v.left v.left_spec (a+1) (v.bounded _)
    (by rw [hs,←he]; exact hn)
  rw [hs,he] at hu
  rw [hs] at hv
  have hj : a+1+(((i-(a+1)).toNat):Int)=i := by omega
  have hh:=forward_agreement u.row v.row u.left v.left u.left_spec v.left_spec
    (a+1) (i-(a+1)).toNat (hu.trans hv.symm)
    (fun j hj1 hj2=>h j (by omega) (by omega))
  rwa [hj] at hh

theorem agree_right_carry (u v : Profile) (a b i : Int) (h : Agree u v a b)
    (hn : u.row (b-1)≠9) (hai : a-1≤i) (hib : i<b-1) : u.right i=v.right i := by
  have he : u.row (b-1)=v.row (b-1):=h (b-1) (by omega) (by omega)
  have hs : b-2+1=b-1 := by omega
  have hu:=reset_right u.row u.right u.right_spec (b-2) (u.bounded _)
    (by rw [hs]; exact hn)
  have hv:=reset_right v.row v.right v.right_spec (b-2) (v.bounded _)
    (by rw [hs,←he]; exact hn)
  rw [hs,he] at hu
  rw [hs] at hv
  have hj : b-2-(((b-2-i).toNat):Int)=i := by omega
  have hh:=backward_agreement u.row v.row u.right v.right u.right_spec v.right_spec
    (b-2) (b-2-i).toNat (hu.trans hv.symm)
    (fun j hj1 hj2=>h j (by omega) (by omega))
  rwa [hj] at hh

theorem one_step_agreement (d : Bool) (u v : Profile) (a b : Int)
    (h : Agree u v a b) (hl : u.row a≠9) (hr : u.row (b-1)≠9) :
    Agree (u.update d) (v.update d) (a+1) (b-1) := by
  intro i hi hj
  have hd : offset d=0 ∨ offset d=1 := by cases d <;> simp [offset]
  have hc:=agree_left_carry u v a b i h hl (by omega) (by omega)
  have hh:=agree_right_carry u v a b (i-offset d) h hr (by omega) (by omega)
  change updateRow d u i=updateRow d v i
  rw [updateRow,updateRow,h i (by omega) (by omega),
    h (i-offset d) (by omega) (by omega),hc,hh]

/-- Agreement with one interface's infinite-tail model propagates through
the complete itinerary. Each initial reset gap may be the entire gap to
the next interface or cap; different interfaces' agreement windows may overlap. -/
theorem isolated_itinerary (ds : List Bool) (u v : Profile) (a b : Int)
    (h : Agree u v a b)
    (hl : a+2*(ds.length:Int)+3≤u.lo)
    (hr : u.hi+2*(ds.length:Int)+3≤b) :
    Agree (run ds u) (run ds v) (a+(ds.length:Int)) (b-(ds.length:Int)) := by
  induction ds generalizing u v a b with
  | nil => simpa [run] using h
  | cons d ds ih =>
      have hleft : u.row a≠9 := by rw [u.left_tail a (by omega)]; exact u.low_non9
      have hright : u.row (b-1)≠9 := by rw [u.right_tail (b-1) (by omega)]; exact u.high_non9
      have hd : offset d=0 ∨ offset d=1 := by cases d <;> simp [offset]
      have hh:=ih (u.update d) (v.update d) (a+1) (b-1)
        (one_step_agreement d u v a b h hleft hright)
        (by change a+1+2*(ds.length:Int)+3≤u.lo-1+offset d; simp only [List.length_cons,Int.natCast_add] at hl; omega)
        (by change u.hi+1+2*(ds.length:Int)+3≤b-1; simp only [List.length_cons,Int.natCast_add] at hr; omega)
      intro i hi hj
      exact hh i (by simp only [List.length_cons,Int.natCast_add] at hi; omega)
        (by simp only [List.length_cons,Int.natCast_add] at hj; omega)

/-- The source's 2m+3 separation leaves at least three stable reset
symbols on either side of the complete evolved interface core. -/
theorem isolated_three_resets (ds : List Bool) (u v : Profile) (a b : Int)
    (h : Agree u v a b)
    (hl : a+2*(ds.length:Int)+3≤u.lo)
    (hr : u.hi+2*(ds.length:Int)+3≤b) :
    Agree (run ds u) (run ds v) (a+(ds.length:Int)) (b-(ds.length:Int)) ∧
      a+(ds.length:Int)+3≤(run ds u).lo ∧
      (run ds u).hi+3≤b-(ds.length:Int) := by
  refine ⟨isolated_itinerary ds u v a b h hl hr,?_,?_⟩
  · rw [run_lo]
    have ho:=overflows_bounds ds
    omega
  · rw [run_hi]
    omega

end PaperIsolatedInterfaces

#print axioms PaperIsolatedInterfaces.one_step_agreement
#print axioms PaperIsolatedInterfaces.isolated_itinerary
#print axioms PaperIsolatedInterfaces.isolated_three_resets
