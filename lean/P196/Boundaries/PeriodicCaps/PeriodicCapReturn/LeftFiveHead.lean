import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.Width
import P196.Boundaries.PeriodicCaps.PeriodicCapReturn.LeftFiveHeadArithmetic

/-! First-head reduction for the compact spatial-three LEFT5 certificate.
The four physical frames keep their actual reverse-normalization carries. -/
namespace PeriodicCapReturn.LeftFiveHead
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PeriodicCapGluing
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem shifted_head (a lo hi k : Nat) (A L R : List Nat) :
    (window (a::A) lo hi L [k] R).headD 0=(a+lo)%10+k := rfl

private theorem aligned_head (a lo hi : Nat) (A L R : List Nat) :
    (window (a::A) lo hi L [] R).headD 0=
      (a+lo)%10+(a+exitCarry A.reverse hi)%10 := by
  rw [odd_window,aligned_cons]
  rfl

private theorem tail_high_bound (a c : Nat) (A : List Nat)
    (ha : bounded (a::A)) (hc : c≤1) : exitCarry A.reverse c≤1 := by
  apply exit_bound _ _ hc
  intro x hx
  exact ha x (List.mem_cons_of_mem _ (List.mem_reverse.mp hx))

private theorem cap_shifted_head (lo k : Nat)
    {f : CapFrame} {a z : Nat} {A Z : List Nat}
    (h : Accept f (a::A) (z::Z))
    (hl : f.lowIn=lo) (hh0 : f.highLeft0=[k])
    (hh1 : f.highLeft1=[k+1]) (ht : f.targetLeft=[])
    (hc : f.highIn≤1) :
    z=(a+lo)%10+k+(a+exitCarry A.reverse f.highIn)/10 := by
  have hb := exit_bound (a::A).reverse f.highIn hc
    (fun x hx => h.1 x (List.mem_reverse.mp hx))
  have he : exitCarry (a::A).reverse f.highIn=0 ∨
      exitCarry (a::A).reverse f.highIn=1 := by omega
  have hh : (if exitCarry (a::A).reverse f.highIn=0
      then f.highLeft0 else f.highLeft1)=
      [k+exitCarry (a::A).reverse f.highIn] := by
    rcases he with he|he
    · rw [he,if_pos rfl,hh0,Nat.add_zero]
    · rw [he,if_neg (by decide),hh1]
  have hw := congrArg (fun L : List Nat => L.headD 0) h.2.2.1
  simp only [frameWindow,ht,List.nil_append,List.cons_append,List.headD_cons] at hw
  rw [hl,hh,shifted_head,high_cons] at hw
  omega

private theorem cap_aligned_head (lo : Nat)
    {f : CapFrame} {a z : Nat} {A Z : List Nat}
    (h : Accept f (a::A) (z::Z))
    (hl : f.lowIn=lo) (hh0 : f.highLeft0=[])
    (hh1 : f.highLeft1=[]) (ht : f.targetLeft=[]) :
    z=(a+lo)%10+(a+exitCarry A.reverse f.highIn)%10 := by
  have hw := congrArg (fun L : List Nat => L.headD 0) h.2.2.1
  simpa only [frameWindow,hl,hh0,hh1,ite_self,ht,List.nil_append,
    List.cons_append,List.headD_cons,aligned_head] using hw.symm

private theorem cap_high_one {f : CapFrame} {Q Z : List Nat}
    (h : Accept f Q Z) (hp : f.prefix0=false) (hc : f.highIn≤1) :
    exitCarry Q.reverse f.highIn=1 := by
  have hb := exit_bound Q.reverse f.highIn hc
    (fun x hx => h.1 x (List.mem_reverse.mp hx))
  have hn : exitCarry Q.reverse f.highIn≠0 := by
    intro hz
    have hg := h.2.1
    simp only [hz,if_true,hp] at hg
    cases hg
  omega

/-- Four complete original-clock left-frame edges restrict the first
coefficient. No cap width, bulk closure, or independently chosen carry is used. -/
theorem left_first_four_head_cases (W : Nat → ResetTile)
    (a0 a1 a2 a3 : Nat) (A0 A1 A2 A3 Z : List Nat)
    (h0 : Accept (ResetTiles.leftFrameAt W 0) (a0::A0) (a1::A1))
    (h1 : Accept (ResetTiles.leftFrameAt W 1) (a1::A1) (a2::A2))
    (h2 : Accept (ResetTiles.leftFrameAt W 2) (a2::A2) (a3::A3))
    (h3 : Accept (ResetTiles.leftFrameAt W 3) (a3::A3) Z) :
    a0=8 ∨ a0=17 ∨ a0=18 := by
  have hf0 := Dynamics.left_shape W 0
  have hf1 := Dynamics.left_shape W 1
  have hf2 := Dynamics.left_shape W 2
  have hf3 := Dynamics.left_shape W 3
  let b0 := exitCarry A0.reverse (ResetTiles.leftFrameAt W 0).highIn
  let b1 := exitCarry A1.reverse (ResetTiles.leftFrameAt W 1).highIn
  let b2 := exitCarry A2.reverse (ResetTiles.leftFrameAt W 2).highIn
  let b3 := exitCarry A3.reverse (ResetTiles.leftFrameAt W 3).highIn
  have hb0 : b0≤1 := tail_high_bound _ _ _ h0.1 hf0.highIn
  have hb1 : b1≤1 := tail_high_bound _ _ _ h1.1 hf1.highIn
  have hb2 : b2≤1 := tail_high_bound _ _ _ h2.1 hf2.highIn
  have hb3 : b3≤1 := tail_high_bound _ _ _ h3.1 hf3.highIn
  have e0 : a1=(a0+1)%10+3+(a0+b0)/10 :=
    cap_shifted_head 1 3 h0 rfl rfl rfl rfl hf0.highIn
  have e1 : (a1+b1)/10=1 := by
    have hh := cap_high_one h1 rfl hf1.highIn
    rw [high_cons] at hh
    exact hh
  have e2 : a2=(a1+1)%10+(a1+b1)%10 :=
    cap_aligned_head 1 h1 rfl rfl rfl rfl
  have e3 : a3=a2%10+4+(a2+b2)/10 := by
    simpa only [Nat.add_zero] using
      cap_shifted_head 0 4 h2 rfl rfl rfl rfl hf2.highIn
  have e4 : (a3+b3)/10=1 := by
    have hh := cap_high_one h3 rfl hf3.highIn
    rw [high_cons] at hh
    exact hh
  exact LeftFiveHeadArithmetic.head_root_cases a0 a1 a2 a3 b0 b1 b2 b3
    (h0.1 a0 (by simp)) hb0 hb1 hb2 hb3 e0 e1 e2 e3 e4

#print axioms left_first_four_head_cases
end PeriodicCapReturn.LeftFiveHead
