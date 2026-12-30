from pathlib import Path
p=Path('semantic_pending/return_seven_tail_trap/source/P196/W20ScalarT240/MovingColumnTrap.lean').read_text()
p=p.replace('import P196.W20ScalarT240.Terminal73IncomingTrap','import P196.W20ScalarT240.MovingColumnTrap')
p=p.replace('namespace W20ScalarT240.MovingColumnTrap','namespace W20ScalarT240.ShiftedColumnTrap').replace('end W20ScalarT240.MovingColumnTrap','end W20ScalarT240.ShiftedColumnTrap')
p=p.replace('/-! Reuse the accepted incoming column trap without its phase71 initial\nprefixes. The terminal equality is the actual common scalar normalization\nexit of the moving source row. -/','/-! Actual nonadvancing shifted edges reuse the accepted trace trap.\nThe output row keeps index i; no moving-row i-1 alignment is imposed. -/')
p=p.replace('(cut ((t+1)%240))) (i-1)','(cut ((t+1)%240))) i').replace('(scalarCarry ((t+1)%240)) (i-1)','(scalarCarry ((t+1)%240)) i')
a=p.index('private theorem moving_cell');b=p.index('/-- Only the accepted column propagator',a)
shifted='''private theorem shifted_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t≠1)
    (i : Nat) (hi0 : 0<i) (hi : i<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) i+
      highDigitAt src (scalarCarry t) (i-1) := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).take width).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.1
  rw [take_getD _ width i hi] at ht
  have hr := rawWindow_getD width t i src hi
  simp only [hg,Nat.one_ne_zero,show i≠0 by omega,↓reduceIte] at hr
  exact ht.symm.trans hr

'''
c=p.index('theorem moving_no_trap',b)
p=p[:a]+shifted+p[c:]
p=p.replace('moving_no_trap','shifted_no_trap').replace('(advanceB : advance t=1)','(advanceB : advance t≠1)')
p=p.replace('lowC (j-1),highC (j-1)','lowC j,highC j')
p=p.replace('(scalarCarry ((t+1)%240)) (j-1) (by omega)','(scalarCarry ((t+1)%240)) j (by omega)')
p=p.replace('    have jm : j-1+1=j := by omega\n    simp only [jm] at cc\n','')
p=p.replace("    have bc := moving_cell width t B C edgeB' clockB advanceB (j-1) (by omega)\n    rw [jm,cb.2.2.1] at bc", "    have bc := shifted_cell width t B C edgeB' clockB advanceB j hj0 hj\n    rw [cb.2.2.1] at bc")
p=p.replace('C.getD (j-1) 0','C.getD j 0').replace('getD_bound C boundC (j-1)','getD_bound C boundC j')
p=p.replace('exact trace_no_trap width i','exact MovingColumnTrap.trace_no_trap width i')
Path('root_pending/checkpoint252/source/P196/W20ScalarT240/ShiftedColumnTrap.lean').write_text(p)
