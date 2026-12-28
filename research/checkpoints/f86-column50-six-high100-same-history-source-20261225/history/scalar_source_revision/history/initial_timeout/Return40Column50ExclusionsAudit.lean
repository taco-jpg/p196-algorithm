import Return40Column50Exclusions
namespace P196.Research.Return40Column50ExclusionScalarsAudit
set_option autoImplicit false
set_option Elab.async false
theorem literal_high_three_impossible (u t r a b c : Nat)
    (hu : u≤11) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : (u+a)/10=1) (th : (t+b)/10=1) (rh : (r+c)/10=1)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10) : False := by
  exact P196.Research.Return40Column50ExclusionScalars.high_three_impossible u t r a b c hu ha hb hc uh th rh et er

#print axioms literal_high_three_impossible

theorem literal_low_three_forces_at_most_one (u t r a b c : Nat)
    (uh : (u+a)/10=0) (th : (t+b)/10=0) (rh : (r+c)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10) : u≤1 := by
  exact P196.Research.Return40Column50ExclusionScalars.low_three_forces_at_most_one u t r a b c uh th rh et er

#print axioms literal_low_three_forces_at_most_one

theorem literal_low_middle_large_forces_sixteen_or_seventeen (u t r q a b c : Nat)
    (hu : 5≤u) (hc : c≤1) (uh : (u+a)/10=0) (th : (t+b)/10=0)
    (et : t=(u+1)%10+(u+a)%10) (er : r=t%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : q=16 ∨ q=17 := by
  exact P196.Research.Return40Column50ExclusionScalars.low_middle_large_forces_sixteen_or_seventeen u t r q a b c hu hc uh th et er eq

#print axioms literal_low_middle_large_forces_sixteen_or_seventeen

end P196.Research.Return40Column50ExclusionScalarsAudit
