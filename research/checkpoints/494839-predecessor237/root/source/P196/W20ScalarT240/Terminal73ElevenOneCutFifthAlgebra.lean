import Std

/-! Fifth-column arithmetic for the third11 fourth3/8 branches.
The sharper late-return cover is kept as an explicit premise. -/
namespace W20ScalarT240.Terminal73ElevenOneCutFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def FifthProfile (b k c w t : Nat) : Prop :=
  (b=2+9*k ∧ c=10 ∧ t=1+w) ∨
  (b=3+9*k ∧ c=11 ∧ t=3+w) ∨
  (b=6+9*k ∧ c=14 ∧ w=1 ∧ t=10) ∨
  (b=7+9*k ∧ c=15 ∧ t=11+w) ∨
  (b=8+9*k ∧ c=16 ∧ w=0 ∧ t=13)

theorem one_cut_fifth_arithmetic (b l k j c w t : Nat)
    (bb : b≤18) (lb : l≤1) (kb : k≤1) (jb : j≤1)
    (cb : c≤18) (wb : w≤1)
    (hb : k=(b+j)/10)
    (ec : c+l=(b+l)%10+8+k)
    (hc : (c+w)/10=1)
    (et : t=(c+1)%10+(c+w)%10)
    (late : t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨
      t=10 ∨ t=11 ∨ t=12 ∨ t=13) :
    FifthProfile b k c w t ∧ (b+l)/10=k := by
  have cl : 9≤c := by omega
  have cq : (c+1)/10=1 := by omega
  have casesC : c=10 ∨ c=11 ∨ c=14 ∨ c=15 ∨ c=16 := by omega
  have casesB : (b+l)/10=0 ∨ (b+l)/10=1 := by omega
  have casesK : k=0 ∨ k=1 := by omega
  have qk : (b+l)/10=k := by
    rcases casesC with c10 | c11 | c14 | c15 | c16 <;>
      rcases casesB with q0 | q1 <;>
      rcases casesK with k0 | k1 <;> omega
  have bc : b+8=c+9*k := by omega
  refine ⟨?_,qk⟩
  unfold FifthProfile
  clear ec hb casesB casesK bb lb jb qk
  rcases casesC with c10 | c11 | c14 | c15 | c16 <;> omega

theorem profile_b_cover (b k c w t : Nat) (hp : FifthProfile b k c w t) :
    b=2+9*k ∨ b=3+9*k ∨ b=6+9*k ∨ b=7+9*k ∨ b=8+9*k := by
  unfold FifthProfile at hp
  omega

theorem three_input_cover (a h b k c w t : Nat)
    (ab : a≤18) (hb : h≤1) (kb : k≤1)
    (hc : (a+h)/10=1) (eb : b=a%10+(a+h)%10)
    (hp : FifthProfile b k c w t) :
    11≤a ∧ a≤18 ∧ a≠12 := by
  have cover := profile_b_cover b k c w t hp
  have aq : a/10=0 ∨ a/10=1 := by omega
  have kq : k=0 ∨ k=1 := by omega
  clear hp
  rcases aq with aq | aq <;> rcases kq with kq | kq <;> omega

theorem eight_input_cover (a h b k c w t : Nat)
    (hb : h≤1) (kb : k≤1)
    (hc : (a+h)/10=0) (eb : b=a%10+(a+h)%10)
    (hp : FifthProfile b k c w t) :
    a=1 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by
  have cover := profile_b_cover b k c w t hp
  have aq : a/10=0 := by omega
  have kq : k=0 ∨ k=1 := by omega
  clear hp
  rcases kq with kq | kq <;> omega

#print axioms one_cut_fifth_arithmetic
#print axioms profile_b_cover
#print axioms three_input_cover
#print axioms eight_input_cover
end W20ScalarT240.Terminal73ElevenOneCutFifth
