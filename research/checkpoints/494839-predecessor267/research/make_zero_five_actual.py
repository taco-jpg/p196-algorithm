from pathlib import Path
import hashlib
root=Path('/workspace/scratch/494839441414')
src=root/'semantic_pending/phase17_two_future/source/P196/W20ScalarT240/Terminal17TwoFutureActual.lean'
b=src.read_bytes()
assert hashlib.sha256(b).hexdigest()=='c609c854831b598825a67daca75273ae08c58ada566a296aa4908508731ad664'
s=b.decode().replace('Terminal17TwoFuture','Terminal17ZeroFiveFuture').replace('ActualTwoProfile','ActualZeroFiveProfile').replace('TwoRowsProfile','ZeroFiveRowsProfile').replace('caps_phase17_two_','caps_phase17_zero_five_')
s=s.replace('k=2 family','k=0/5 families')
s=s.replace('    (highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 3)\n','')
s=s.replace('    (r : Nat) (hentry : (rows.getD (base+17) []).take 3=[10,2,r]) :','    (k r : Nat) (hk : k=0 ∨ k=5)\n    (hentry : (rows.getD (base+17) []).take 3=[10,k,r]) :')
s=s.replace('hw 2 r hentry','hw k r hentry').replace('let K : Fin 19 := 2','let K : Fin 19 := ⟨k,by omega⟩')
s=s.replace('  have result := two_future R a b c d u v prior future','  have result := zero_five_future K R a b c d u v hk prior future')
s=s.replace('width rows hc base hb hw r hentry).1','width rows hc base hb hw k r hk hentry).1')
dest=root/'root_pending/checkpoint267/source/P196/W20ScalarT240/Terminal17ZeroFiveFutureActual.lean'
assert not dest.exists()
dest.write_text(s)
print({'path':str(dest),'bytes':len(s.encode()),'sha256':hashlib.sha256(s.encode()).hexdigest()})
