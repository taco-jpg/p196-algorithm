from pathlib import Path
import hashlib,re
root=Path('/workspace/scratch/494839441414')
p=root/'root_pending/checkpoint266/source/P196/W20ScalarT240/Terminal21PairFutureActual.lean'
b=p.read_bytes();assert hashlib.sha256(b).hexdigest()=='d302c5d1fb0003925866049c4aac72818a5859d71aded3d078b0796aaa3824d0'
s=b.decode().split('\ntheorem caps_phase21_second_formula',1)[0]
s=re.sub(r'(?<!\d)(21|22|23|24|25)(?!\d)',lambda m:str(int(m[0])+4),s)
def once(old,new):
 global s
 assert s.count(old)==1,(old,s.count(old))
 s=s.replace(old,new)
for old,new in [('(base+25) [])=9','(base+25) [])=8'),('(base+26) [])=18','(base+26) [])=17'),('(base+28) [])=14','(base+28) [])=9'),('(base+29) [])=8','(base+29) [])=17')]:once(old,new)
start=s.index('    ∃ a c : Fin 2,');end=s.index(' := by\n',start)
s=s[:start]+'''    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 2 ∧
      highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 2=0 ∧
      (rows.getD (base+25) []).take 2=[8,17-5*a.val] ∧
      (rows.getD (base+26) []).take 2=[17,14-9*a.val] ∧
      (rows.getD (base+27) []).take 2=[14,13] ∧
      (rows.getD (base+28) []).take 2=[9,7]'''+s[end:]
once('(base+25) []).take 2=[9,v]','(base+25) []).take 2=[8,v]')
once('  rcases result with ⟨formula,p26,p27,p28,_p29⟩','  rcases result with ⟨formula,c0,p26,p27,p28,_p29⟩')
once('  change v=1+4*a.val+2*c.val at formula','  change v=17-5*a.val at formula')
once('  exact ⟨a,c,aa,ca,q25,q26.trans p26,q27.trans p27,q28.trans p28⟩','  exact ⟨a,aa,ca.symm.trans c0,q25,q26.trans p26,q27.trans p27,q28.trans p28⟩')
s+='''
theorem caps_phase25_pair_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+25) []).take 2=[8,12] ∨
      (rows.getD (base+25) []).take 2=[8,17] := by
  obtain ⟨a,_ac,_c27,q25,_q26,_q27,_q28⟩ := caps_phase25_pair_profile width rows hc base hb
  have ha : a.val=0 ∨ a.val=1 := by omega
  rcases ha with ha | ha
  · exact Or.inr (by simpa only [ha] using q25)
  · exact Or.inl (by simpa only [ha] using q25)

theorem caps_phase27_cut_two_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 2=0 := by
  obtain ⟨_a,_ac,c27,_q25,_q26,_q27,_q28⟩ := caps_phase25_pair_profile width rows hc base hb
  exact c27

#print axioms caps_phase25_pair_profile
#print axioms caps_phase25_pair_cover
#print axioms caps_phase27_cut_two_zero
end W20ScalarT240.Terminal25PairFuture
'''
dest=root/'root_pending/checkpoint267/source/P196/W20ScalarT240/Terminal25PairFutureActual.lean'
assert not dest.exists();dest.write_text(s)
print({'bytes':len(s.encode()),'sha256':hashlib.sha256(s.encode()).hexdigest()})
