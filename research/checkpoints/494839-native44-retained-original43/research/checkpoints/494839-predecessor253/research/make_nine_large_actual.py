from pathlib import Path

root=Path(__file__).resolve().parent
p=root/'source/P196/W20ScalarT240/Terminal5NineLargeActual.lean'
s=p.read_text()
assert 'theorem caps_phase5_nine_third_profile' not in s
s+='''
theorem caps_phase5_nine_third_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (n : Nat) (hentry : (rows.getD (base+5) []).take 3=[7,9,n]) :
    n=16 ∨ n=18 := by
  have lower := Terminal0SixTenFifth.caps_phase5_nine_third_lower
    width rows hc base hb hw n hentry
  have notlow : ¬(n=9 ∨ n=10) := by
    intro h
    exact caps_phase5_nine_nine_ten_excluded width rows hc base hb hw n h hentry
  have hn : 11≤n := by omega
  have ports := edge_ports width (base+5) _ _
    (actual_edge width rows hc (base+5) (by omega))
  have bound : n≤18 := ports.2.2.1 n (List.mem_of_mem_take (by rw [hentry]; simp))
'''
for t,k,r,bit in [(5,3,3,'a'),(6,3,3,'b'),(7,3,3,'c'),(8,3,2,'d'),(9,2,2,'e'),(10,2,2,'f')]:
    args=' '.join('abcdef'[:t-4])
    old='hentry' if t==5 else f'q{t}'
    width='hw' if k==3 else '(Nat.le_trans (by decide : 2≤3) hw)'
    s+=f'''  obtain ⟨{bit},_{bit}a,e{t}⟩ := caps_forward_prefix width rows hc base hb
    {t} (by decide) {k} (by decide) {width} {r} (by decide)
  have q{t+1} : (rows.getD (base+{t+1}) []).take {r}=row{t+1} n {args} := by
    change (rows.getD (base+{t+1}) []).take {r}=
      (step {t} ((rows.getD (base+{t}) []).take {k}) {bit}.val).take {r} at e{t}
    simpa only [{old},row{t+1}] using e{t}
'''
for t,k,h in [(6,3,15),(9,2,5),(10,2,11),(11,2,1)]:
    args=' '.join('abcdef'[:t-5])
    s+=f'''  have head{t} : headDigit (row{t} n {args})={h} := by
    have actual := caps_head_domain width rows hc (base+{t}) (by omega)
    have dom : headDomain (base+{t})=[{h}] := by
      rcases hb with rfl | rfl | rfl <;> rfl
    have eq := congrArg headDigit q{t}
    rw [take_head _ {k} (by decide)] at eq
    exact eq.symm.trans (by simpa only [dom,List.mem_singleton] using actual)
'''
s+='''  have nn : n<19 := by omega
  obtain ⟨bound11,shape11,reduce⟩ := large_certificate ⟨n,nn⟩ hn a b c d e f
  have pair11 := q11.trans (shape11 head11)
  have prof := Terminal11OneSecond.caps_phase11_one_second_profile
    width rows hc base hb (Nat.le_trans (by decide : 2≤3) hw)
    ((row11 n a b c d e f).getD 1 0) bound11 pair11
  have notnine : (row10 n a b c d e).getD 1 0≠9 := by
    intro nine
    have pair10 := q10.trans (row10_pair ⟨n,nn⟩ a b c d e head10)
    rw [nine] at pair10
    exact caps_phase10_119_pair_excluded width rows hc base hb hw pair10
  exact reduce head6 head9 head10 head11 notnine (prof.imp And.left And.left)

#print axioms caps_phase5_nine_third_profile
end W20ScalarT240.Terminal5NineLarge
'''
p.write_text(s)
print(p)
