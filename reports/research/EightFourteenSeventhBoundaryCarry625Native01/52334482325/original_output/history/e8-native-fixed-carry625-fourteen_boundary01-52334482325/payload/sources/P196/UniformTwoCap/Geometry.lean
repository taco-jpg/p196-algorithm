import P196.N228CycleLift.Target

/-! Exact unbounded-time geometry for the original moving fixture.
This supplies the physical coordinate bridge needed for the 6/12 cap test;
it does not replace the original acceptance predicate by a projected model. -/
namespace N76UniformTwoCap
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem displacement_period456 (t : Nat) :
    displacement (t+456)=displacement t+60 := by
  unfold displacement
  omega

theorem pieces_period456 (t : Nat) : pieces (t+456)=pieces t := by
  have h8 : (t+456)%8=t%8 := by omega
  have h6 : (t+456)%6=t%6 := by omega
  have h20 : displacement (t+456)%20=displacement t%20 := by
    rw [displacement_period456]; omega
  have h3 : displacement (t+456)%3=displacement t%3 := by
    rw [displacement_period456]; omega
  have hc : (2+(t+456+1)/2)%6=(2+(t+1)/2)%6 := by omega
  have hj : ∀ j, (displacement (t+456)+j)%3=(displacement t+j)%3 := by
    intro j
    rw [displacement_period456]
    omega
  simp only [pieces,h8,h6,h20,h3,hc,hj]

theorem trims_period456 (t : Nat) : trims (t+456)=trims t := by
  have hg : growth (t+456)=growth t := by unfold growth; omega
  have hd : displacement (t+456)=displacement t+60 := displacement_period456 t
  have hn : displacement (t+456+1)=displacement (t+1)+60 := by
    simpa only [show t+456+1=(t+1)+456 by omega] using displacement_period456 (t+1)
  have hL : 1+displacement (t+456+1)/20-displacement (t+456)/20 =
      1+displacement (t+1)/20-displacement t/20 := by rw [hd,hn]; omega
  have hR : 1-((displacement (t+456+1)+2)/3-(displacement (t+456)+2)/3) =
      1-((displacement (t+1)+2)/3-(displacement t+2)/3) := by rw [hd,hn]; omega
  simp only [trims,pieces_period456,hg,hL,hR]

theorem edge_period456 (Q : Nat → List Nat) (t : Nat) :
    edge228 Q (t+456)=edge228 Q t := by
  have hn : t+456+1=(t+1)+456 := by omega
  have h0 : (t+456)%228=t%228 := by omega
  have h1 : (t+456+1)%228=(t+1)%228 := by omega
  simp only [edge228,localEdge,h0,h1,hn,pieces_period456,trims_period456]

/-- The exact original acceptance extends to every natural time by the
literal 456-periodic background and the genuine 228-periodic seam. -/
theorem all_time_original (Q : Nat → List Nat) (h : First228 Q) :
    ∀ t, mwedgeOK 10 (edge228 Q t)=true := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht : t<456
    · exact all456_from_first228 Q h t ht
    · have he := edge_period456 Q (t-456)
      rw [show t-456+456=t by omega] at he
      rw [he]
      exact ih (t-456) (by omega)

/-- Whole outer copies removed from the local junction origin. -/
def origin (t : Nat) : Nat := 20*(displacement t/20)

theorem outer_length (t : Nat) : (pieces t).U.length=20 := by
  have h := (border_geometry (t%8) (by omega)).outer_length
  simpa only [pieces,Nat.mod_mod] using h

theorem left_length (t : Nat) : (pieces t).left.length=displacement t%20 := by
  change ((pieces t).U.take (displacement t%20)).length=displacement t%20
  rw [List.length_take,outer_length]
  exact Nat.min_eq_left (by omega)

theorem origin_left (t : Nat) : origin t+(pieces t).left.length=displacement t := by
  rw [left_length]
  unfold origin
  omega

theorem origin_step (t : Nat) :
    origin t+20*(trims t).pJL=20+origin (t+1) := by
  have hm : displacement t ≤ displacement (t+1) := by unfold displacement; omega
  simp only [origin,trims]
  omega

/-- The cone used below stays inside the actual junction even across every
20-cell origin jump. The root phase is always the literal phase24. -/
theorem cone_origin_bound (m j : Nat) :
    origin (456*m+24+2*j+3) ≤ 60*m+j := by
  by_cases hj : j<5
  · have hq : displacement (456*m+24+2*j+3)/20≤3*m := by
      unfold displacement
      omega
    unfold origin
    omega
  · have hd : displacement (456*m+24+2*j+3)≤60*m+j := by
      unfold displacement
      omega
    unfold origin
    omega

theorem origin_mono {s t : Nat} (h : s≤t) : origin s≤origin t := by
  unfold origin displacement
  omega

theorem origin_root (m : Nat) : origin (456*m+24)=60*m := by
  unfold origin displacement
  omega

#print axioms all_time_original
#print axioms origin_step
#print axioms cone_origin_bound
end N76UniformTwoCap
