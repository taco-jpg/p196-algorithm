import P196.W20ScalarT240.Terminal73WholeSuffixDefs
import P196.W20ScalarT240.Terminal73IncomingTrap

/-! Exact extraction of the existing outgoing nine-trap supplier. -/
namespace W20ScalarT240.Terminal73FifteenZeroCut
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private def incomingProjection (s : Terminal73WholeSuffix.State) :
    Terminal73WholeIncoming.State where
  loA := s.loA
  hiA := s.hiA
  loB := s.loB
  hiB := s.hiB
  loC := s.loC
  hiC := s.hiC
  prevB := s.prevB

private theorem project_column
    (s r : Terminal73WholeSuffix.State) (a b c d : Nat)
    (hc : Terminal73WholeSuffix.Column s r a b c d) :
    Terminal73WholeIncoming.Column
      (incomingProjection s) (incomingProjection r) a b c := by
  rcases hc with ⟨bs,br,ba,bb,bc,_bd,la,ha,ab,lb,hb,bcEdge,
    lc,hcEdge,_cd,_ld,_hd,prev⟩
  rcases bs with ⟨s0,s1,s2,s3,s4,s5,_s6,_s7,s8⟩
  rcases br with ⟨r0,r1,r2,r3,r4,r5,_r6,_r7,r8⟩
  exact ⟨⟨s0,s1,s2,s3,s4,s5,s8⟩,⟨r0,r1,r2,r3,r4,r5,r8⟩,
    ba,bb,bc,la,ha,ab,lb,hb,bcEdge,lc,hcEdge,prev⟩

/-- The old trap is reused through a field-exact projection, without any
identification of phases or actual words. Only its local Column theorem is used. -/
theorem outgoing_run_no_nine_trap
    (base width : Nat) (A B C D : List Nat)
    (s : Nat → Terminal73WholeSuffix.State)
    (hr : Terminal73WholeSuffix.Run base width A B C D s)
    (i : Nat) (hi : i ≤ width)
    (ht : (s i).loB=0 ∧ (s i).hiB=1 ∧
      (s i).hiC=1 ∧ (s i).prevB=0) : False := by
  rcases hr with ⟨_hw,_la,_lb,_lc,_ld,_prefixes,_tails,_initial,
    terminal,_bounds,columns⟩
  have propagation : ∀ n : Nat, i+n ≤ width →
      Terminal73IncomingTrap.Trap (incomingProjection (s (i+n))) := by
    intro n
    induction n with
    | zero =>
        intro _
        exact ht
    | succ n ih =>
        intro hn
        have hcol := columns (i+n) (by omega)
        have hind : i+Nat.succ n = (i+n)+1 := by omega
        rw [hind]
        exact Terminal73IncomingTrap.column_trap _ _ _ _ _
          (project_column _ _ _ _ _ _ hcol) (ih (by omega))
  have hend := propagation (width-i) (by omega)
  have hind : i+(width-i)=width := by omega
  rw [hind] at hend
  change (s width).loB=0 ∧ (s width).hiB=1 ∧
    (s width).hiC=1 ∧ (s width).prevB=0 at hend
  rcases hend with ⟨lowEnd,highEnd,_reverseEnd,_previousEnd⟩
  rcases terminal with ⟨_laEnd,_haEnd,lbEnd,hbEnd,_rest⟩
  omega

#print axioms outgoing_run_no_nine_trap
end W20ScalarT240.Terminal73FifteenZeroCut
