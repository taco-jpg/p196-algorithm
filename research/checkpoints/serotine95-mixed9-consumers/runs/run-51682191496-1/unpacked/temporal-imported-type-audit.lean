import P196.Agent119EightFamilies.TemporalResidues
set_option autoImplicit false
set_option Elab.async false
example (n k : Nat) (hn : 11 ∣ n) :
    Lychrel196.orbit n k % 99 = (2 ^ k * n) % 99 :=
  Agent423.TemporalResidues.orbit_mod99_pow_of_dvd11 n k hn
#print axioms Agent423.TemporalResidues.orbit_mod99_pow_of_dvd11
