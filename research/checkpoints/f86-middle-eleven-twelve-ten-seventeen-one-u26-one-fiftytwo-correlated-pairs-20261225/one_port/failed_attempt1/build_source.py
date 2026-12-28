from pathlib import Path
import ast,json
P=Path(__file__).resolve().parent
old=Path('/workspace/scratch/audit-same-zero-double-growth-port-0001/ZeroDoubleGrowthPort.lean').read_text()
s=old.replace('import SeventeenOneU26OneQ28TwoScalar30','import P196.Foundations.LychrelDigitSums').replace('namespace P196.Research.ZeroDoubleGrowthPort','namespace P196.Research.OneDoubleGrowthPort').replace('open P196.Research.SeventeenOneU26OneQ28TwoScalar30\n','')
s=s.replace('end P196.Research.ZeroDoubleGrowthPort','end P196.Research.OneDoubleGrowthPort')
a=s.index('private theorem finite_zero_port');b=s.index('theorem same_zero_double_growth_port')
scalar='''private def p1 (x y a : Nat) : Nat := (x + 1) % 10 + (11 + (x + (y + a) / 10) / 10) % 10
private def p2 (x y a : Nat) : Nat := (y + (x + 1) / 10) % 10 + (x + (y + a) / 10) % 10
private def u1 (x y a b : Nat) : Nat := p1 x y a % 10 + (1 + (p1 x y a + b) / 10) % 10
private def u2 (x y a b : Nat) : Nat := (p2 x y a + p1 x y a / 10) % 10 + (p1 x y a + b) % 10

private theorem finite_one_port : ∀ (x y : Fin 19) (a b c : Fin 2),
    b.val = (p2 x.val y.val a.val + c.val) / 10 →
    ((5 ≤ u1 x.val y.val a.val b.val ∧ u1 x.val y.val a.val b.val ≤ 9) →
      u1 x.val y.val a.val b.val ≤ u2 x.val y.val a.val b.val ∧
      u2 x.val y.val a.val b.val ≤ u1 x.val y.val a.val b.val + 9) ∧
    (u1 x.val y.val a.val b.val = 10 → 15 ≤ u2 x.val y.val a.val b.val) := by
  decide

private theorem one_port_scalar (x y a b c u v : Nat)
    (hx : x ≤ 18) (hy : y ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (he : b = (p2 x y a + c) / 10) (hu : u = u1 x y a b) (hv : v = u2 x y a b) :
    ((5 ≤ u ∧ u ≤ 9) → u ≤ v ∧ v ≤ u + 9) ∧ (u = 10 → 15 ≤ v) := by
  have h := finite_one_port ⟨x,Nat.lt_succ_of_le hx⟩ ⟨y,Nat.lt_succ_of_le hy⟩
    ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ he
  simpa only [← hu,← hv] using h

'''
s=s[:a]+scalar+s[b:]
s=s.replace('same_zero_double_growth_port','same_one_double_growth_port').replace('zero_port_scalar','one_port_scalar')
s=s.replace('(hAi : A i = 10)','(hAi : A i = 11)').replace('(hPi : P i = 0)','(hPi : P i = 1)').replace('(hUpos : 0 < U (i + 1))','(hUpos : 5 ≤ U (i + 1))')
ca=s.index('    i + 2 < V ∧',s.index('theorem same_one_double_growth_port'));cb=s.index(' := by',ca)
s=s[:ca]+'''    i + 2 < V ∧
    ((5 ≤ U (i + 1) ∧ U (i + 1) ≤ 9) →
      U (i + 1) ≤ U (i + 2) ∧ U (i + 2) ≤ U (i + 1) + 9) ∧
    (U (i + 1) = 10 → 15 ≤ U (i + 2))'''+s[cb:]
s=s.replace('(10 + carry A (V - (i + 1)))','(11 + carry A (V - (i + 1)))')
s=s.replace('P (i + 1) % 10 + carry P (W - (i + 1)) % 10','P (i + 1) % 10 + (1 + carry P (W - (i + 1))) % 10')
s=s.replace('have p1 : P (i + 1) = 0 :=','have p1 : P (i + 1) = 1 :=')
s=s.replace('rw [p1,Nat.zero_add] at he\n        exact he.trans (Nat.div_eq_of_lt (Nat.lt_of_le_of_lt ph2b (by decide : 1 < 10)))','rw [p1] at he\n        exact he.trans (Nat.div_eq_of_lt (by omega))')
s=s.replace('have u1 : U (i + 1) = 0 :=','have u1 : U (i + 1) = 2 :=')
s=s.replace('exact False.elim (Nat.lt_irrefl 0 hUpos)','omega')
for a,b in [('nextP29','p1'),('nextP30','p2'),('nextU29','u1'),('nextU30','u2')]:s=s.replace(a,b)
module='OneDoubleGrowthPort';(P/(module+'.lean')).write_text(s)
start=s.index('theorem same_one_double_growth_port');end=s.index(' := by',start)
header=s[start:end].replace('theorem same_one_double_growth_port','example',1)
audit='import OneDoubleGrowthPort\nnamespace P196.Research.OneDoubleGrowthPortAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.OneDoubleGrowthPort\nset_option autoImplicit false\nset_option Elab.async false\n'+header+' := same_one_double_growth_port\n#print axioms same_one_double_growth_port\nend P196.Research.OneDoubleGrowthPortAudit\n'
(P/(module+'Audit.lean')).write_text(audit)
r=Path('/workspace/scratch/audit-same-zero-double-growth-port-0001/verify_three_stages.py').read_text().replace('ZeroDoubleGrowthPort',module)
tree=ast.parse(r);lines=r.splitlines(True)
for n in reversed(tree.body):
 if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='dependency_objects' for t in n.targets):lines[n.lineno-1:n.end_lineno]=['dependency_objects = {}\n']
r=''.join(lines)
(P/'verify_three_stages.py').write_text(r)
print(json.dumps({'source':len(s.encode()),'audit':len(audit.encode()),'module':module}))
