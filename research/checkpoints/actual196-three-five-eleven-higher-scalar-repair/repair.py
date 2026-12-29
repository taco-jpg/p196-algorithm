from pathlib import Path
import hashlib,json,re
P=Path('/tmp/p196-root95-3511-higher-repair')
s=Path('/tmp/p196-root95-3511-higher/ThreeFiveElevenHigherSelection.lean').read_text()
old='''    y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=18 := by
  omega
'''
new='''    y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=18 := by
  have cases : e=0 ∨ e=1 := by omega
  rcases cases with e0 | e1
  · have r9 : r=9 := by
      simpa only [e0,Nat.reduceAdd,Nat.reduceMod] using _r
    have g1 : g=1 := by omega
    have qeq : q+10=19 := by
      simpa only [r9,g1,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMul] using _q
    have q9 : q=9 := by omega
    have f0 : f=0 := by omega
    have p18 : p=18 := by
      simpa only [q9,f0,Nat.reduceMul,Nat.reduceAdd] using _p
    have c1 : c=1 := by omega
    have y18 : y=18 := by
      simpa only [p18,c1,Nat.reduceAdd,Nat.reduceMod] using _y
    exact Or.inr (Or.inr (Or.inr (Or.inr y18)))
  · have r10 : r=10 := by
      simpa only [e1,Nat.reduceAdd,Nat.reduceMod] using _r
    have qeq : q+20=20+g := by
      simpa only [r10,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMul] using _q
    have qg : q=g := by omega
    have p3 : p≤3 := by omega
    have c0 : c=0 := _high.trans (Nat.div_eq_of_lt (by omega))
    have pSmall : p+1<10 := by omega
    have emitted : y=(p+1)+8 := by
      simpa only [c0,Nat.reduceAdd,Nat.reduceMod,Nat.mod_eq_of_lt pSmall] using _y
    omega
'''
assert s.count(old)==1
newsource=s.replace(old,new)
(P/'ThreeFiveElevenHigherSelection.lean').write_text(newsource)
(P/'ImportedAudit.lean').write_bytes(Path('/tmp/p196-root95-3511-higher/ImportedAudit.lean').read_bytes())
def pin(b):return dict(bytes=len(b),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),sha256=hashlib.sha256(b).hexdigest())
public=lambda x:re.search(r'^theorem actual196_three_five_eleven_higher_selection([\s\S]*)',x,re.M).group(0)
assert public(s)==public(newsource)
r=dict(schema='p196-measured-private-arithmetic-proof-repair-v1',status='SOURCE_ONLY_UNCOMPILED',old_source=pin(s.encode()),source=pin(newsource.encode()),audit=pin((P/'ImportedAudit.lean').read_bytes()),measured_failure='Exact original_fourth_pattern omega failed at line36 after191.311626420s; no object. Diagnostic recovery sorryAx was rejected, never accepted.',change='Only private original_fourth_pattern proof replaces undirected omega by explicit e=0/e=1 cases. Private statement, entire public theorem statement and proof, audit, all111 retained parent fields and same-row bindings are byte-identical.',cases=['e=0 forces r9,g1,q9,f0,p18,c1,y18','e=1 forces r10,q=g,p<=3,c0,y=p+9 in9..12'],public_theorem_and_proof_identical=True,strict_native_pending=True)
(P/'REPAIR.json').write_text(json.dumps(r,indent=2)+'\n')
(P/'OLD_PRIVATE_PROOF.txt').write_text(old)
(P/'NEW_PRIVATE_PROOF.txt').write_text(new)
print(json.dumps(r))
