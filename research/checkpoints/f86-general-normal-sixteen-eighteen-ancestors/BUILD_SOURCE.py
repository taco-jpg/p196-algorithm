from pathlib import Path
import json,re,hashlib

root=Path(__file__).resolve().parent
parent=Path('/workspace/scratch/cap-normal-sixteen-eighteen-nine-exclusion-0002')
return_parent=Path('/workspace/scratch/cap-normal-sixteen-nine-return-0002')
module='NormalSixteenEighteenAncestors'
old_module='NormalSixteenEighteenNineExclusion'
old_name='same_u26_nine_one_nine_eighteen_excludes_nine'
new_name='same_u26_nine_one_nine_eighteen_ancestor_ports'
source=(parent/(old_module+'.lean')).read_text()
audit=(parent/(old_module+'Audit.lean')).read_text()

def span(s,name):
    matches=list(re.finditer(r'^(?:private\s+)?(?:theorem|def)\s+(\w+)',s,re.M))
    for i,m in enumerate(matches):
        if m.group(1)==name:
            return s[m.start():matches[i+1].start() if i+1<len(matches) else s.index('#print axioms',m.start())]
    raise ValueError(name)

def split_header(s,name):
    h=span(s,name).split(':=',1)[0].rstrip()
    i=h.index('(')
    while i<len(h):
        if h[i]==':':return h[:i],h[i+1:].strip()
        if h[i]!='(':i+=1;continue
        j=i+1;depth=1
        while depth:
            depth+=(h[j]=='(')-(h[j]==')');j+=1
        i=j
    raise ValueError('missing result colon')

copies=[]
for name in ['row_bit','row_low','row_high','row_ng','selected_eighteen_row']:
    copies.append((name,span(source,name),str(parent/(old_module+'.lean'))))
for name in ['row_grow','zero_carry_upper']:
    copies.append((name,span((return_parent/'NormalSixteenNineReturn.lean').read_text(),name),str(return_parent/'NormalSixteenNineReturn.lean')))

helpers=r'''private theorem after_eighteen_bounds (u t r q a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (highU : (u + a) / 10 = 1) (highT : (t + b) / 10 = 0)
    (highR : (r + c) / 10 = 1)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10)
    (eq : q = r % 10 + (r + c) % 10) (notNine : q ≠ 9) :
    12 ≤ u ∧ u ≤ 14 := by
  have lo9 : 9 ≤ u := by
    clear highT highR et er eq notNine
    omega
  have tHi : t ≤ 9 := zero_carry_upper t b highT
  have uNot9 : u ≠ 9 := by
    intro u9
    have a1 : a = 1 := by
      clear highT highR et er eq notNine
      omega
    have t9 : t = 9 := by
      rw [u9,a1] at et
      exact et
    have b0 : b = 0 := by
      clear highU highR et er eq notNine
      omega
    have r9 : r = 9 := by
      rw [t9,b0] at er
      exact er
    have c1 : c = 1 := by
      clear highU highT et er eq notNine
      omega
    have q9 : q = 9 := by
      rw [r9,c1] at eq
      exact eq
    exact notNine q9
  have lo10 : 10 ≤ u := by
    clear highT highR et er eq notNine
    omega
  have upper : u ≤ 14 := by
    clear highR er eq notNine
    omega
  have lower : 12 ≤ u := by
    clear eq notNine
    by_cases small : u ≤ 11
    · have tSmall : t ≤ 3 := by
        clear highR er
        have uCases : u = 10 ∨ u = 11 := by omega
        have aCases : a = 0 ∨ a = 1 := by omega
        rcases uCases with uCase | uCase <;>
          rcases aCases with aCase | aCase <;>
          subst u a <;> simp at et <;> omega
      have oneSmall : t + 1 < 10 := by omega
      have bitSmall : t + b < 10 := by omega
      have rSmall : r ≤ 8 := by
        rw [Nat.mod_eq_of_lt oneSmall, Nat.mod_eq_of_lt bitSmall] at er
        omega
      have lastSmall : r + c < 10 := by omega
      have zero : (r + c) / 10 = 0 := Nat.div_eq_of_lt lastSmall
      omega
    · omega
  exact ⟨lower,upper⟩

private theorem incoming_small_ancestor (p u : Nat)
    (hp : p ≤ 9) (huLo : 12 ≤ u) (huHi : u ≤ 14)
    (he : u = (p + 1) % 10 + 9) :
    2 ≤ p ∧ p ≤ 4 ∧ u = p + 10 := by
  omega

private theorem three_transfer_ports (a low alpha beta delta p : Nat)
    (hbeta : beta ≤ 1) (hdelta : delta ≤ 1)
    (hpLo : 2 ≤ p) (hpHi : p ≤ 4)
    (hcut : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer 3 a low alpha beta delta p) :
    (p = 2 ∧ a = 9 ∧ alpha = 1 ∧ beta = 0 ∧ delta = 0 ∧ low = 1) ∨
      (3 ≤ p ∧ a = p - 3 + 9 * beta ∧ low = beta) := by
  rcases hTransfer with normal | lower | upper
  · obtain ⟨balance,same⟩ := normal
    have p3 : 3 ≤ p := by
      by_cases p2 : p = 2
      · have a8 : a = 8 := by omega
        have beta1 : beta = 1 := by omega
        have small : a + delta < 10 := by omega
        have zero : (a + delta) / 10 = 0 := Nat.div_eq_of_lt small
        omega
      · omega
    exact Or.inr ⟨p3,by omega,same⟩
  · obtain ⟨a9,alpha1,beta0,delta0,low1,pred⟩ := lower
    exact Or.inl ⟨by omega,a9,alpha1,beta0,delta0,low1⟩
  · obtain ⟨_a9,_alpha0,_beta1,_delta1,_low0,p13⟩ := upper
    omega

'''

appendix=r'''(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      12 ≤ U 33 ∧ U 33 ≤ 14 ∧ U 33 = P 33 + 10 ∧
      carry P 33 = 1 ∧ carry P (W - 33) = 0 ∧
      ((U 33 = 12 ∧ P 33 = 2 ∧ A 33 = 9 ∧
          carry A (V - 32) = 1 ∧ carry A (V - 33) = 0 ∧
          carry A (V - 34) = 0 ∧ carry A 34 = 1) ∨
       (U 33 = 13 ∧ P 33 = 3 ∧ A 33 = 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L) ∨
       (U 33 = 14 ∧ P 33 = 4 ∧ A 33 = 1 + 9 * carry A (V - 33) ∧
          carry A 34 = carry A (V - 33) ∧ 35 ≤ V ∧ 37 ≤ L)))'''

body=r'''  have current := same_u26_nine_one_nine_eighteen_excludes_nine
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen
  have qNotNine := current.2 q30nine u31nine q32eighteen
  have repeated := current.1
  obtain ⟨_a31,p31,v34,l36,_ql32,row32,six,_nine32⟩ := repeated.2 q30nine u31nine
  have selected : NineReturnRows (U 32) (T U L 32) (R U L 32) 18
      (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)) := by
    simpa only [q32eighteen] using row32
  obtain ⟨u32,t32,r32,uh33,th33,rh33⟩ := selected_eighteen_row _ _ _ _ _ _ selected
  obtain ⟨p32,match32,ph32⟩ := six u32
  obtain ⟨_uLo,_uHi,pl31,_row18,_row9,_widths,_qRoom⟩ := repeated.1.1.1.1.1.1.2
  clear current repeated row32 selected six _nine32 _row18 _row9 _widths _qRoom
  have ul32 := row_bit U L 32 hU (by omega)
  have tl32 := row_bit (T U L) L 32 hT (by omega)
  have rl32 := row_bit (R U L) L 32 hR (by omega)
  have ul33 : carry U 33 = 0 := by
    have he : carry U 33 = (U 32 + carry U 32) / 10 := row_low U 32
    rw [u32] at he
    omega
  have tl33 : carry (T U L) 33 = 1 := by
    have he : carry (T U L) 33 = (T U L 32 + carry (T U L) 32) / 10 := row_low (T U L) 32
    rw [t32] at he
    omega
  have rl33 : carry (R U L) 33 = 0 := by
    have he : carry (R U L) 33 = (R U L 32 + carry (R U L) 32) / 10 := row_low (R U L) 32
    rw [r32] at he
    omega
  have ub34 := row_bit U L (L - 34) hU (Nat.sub_le _ _)
  have tb34 := row_bit (T U L) L (L - 34) hT (Nat.sub_le _ _)
  have rb34 := row_bit (R U L) L (L - 34) hR (Nat.sub_le _ _)
  have highU : (U 33 + carry U (L - 34)) / 10 = 1 := by
    have he : carry U (L - 33) = (U 33 + carry U (L - 34)) / 10 := row_high U L 33 hU (by omega)
    exact he.symm.trans uh33
  have highT : (T U L 33 + carry (T U L) (L - 34)) / 10 = 0 := by
    have he : carry (T U L) (L - 33) = (T U L 33 + carry (T U L) (L - 34)) / 10 := row_high (T U L) L 33 hT (by omega)
    exact he.symm.trans th33
  have highR : (R U L 33 + carry (R U L) (L - 34)) / 10 = 1 := by
    have he : carry (R U L) (L - 33) = (R U L 33 + carry (R U L) (L - 34)) / 10 := row_high (R U L) L 33 hR (by omega)
    exact he.symm.trans rh33
  have et : T U L 33 = U 33 % 10 + (U 33 + carry U (L - 34)) % 10 := by
    have he : T U L 33 = (U 33 + carry U 33) % 10 + (U 33 + carry U (L - 34)) % 10 := row_ng U L 33 hU (by omega) hcU
    simpa only [ul33,Nat.add_zero] using he
  have er : R U L 33 = (T U L 33 + 1) % 10 + (T U L 33 + carry (T U L) (L - 34)) % 10 := by
    have he : R U L 33 = (T U L 33 + carry (T U L) 33) % 10 + (T U L 33 + carry (T U L) (L - 34)) % 10 := row_ng (T U L) L 33 hT (by omega) hcT
    simpa only [tl33] using he
  have eq : Q U L 33 = R U L 33 % 10 + (R U L 33 + carry (R U L) (L - 34)) % 10 := by
    have he : Q U L 33 = (R U L 33 + carry (R U L) 33) % 10 + (R U L 33 + carry (R U L) (L - 34)) % 10 := row_ng (R U L) L 33 hR (by omega) hcR
    simpa only [rl33,Nat.add_zero] using he
  obtain ⟨uLo,uHi⟩ := after_eighteen_bounds _ _ _ _ _ _ _
    (hU.2.2.1 33 (by omega)) ub34 tb34 rb34 highU highT highR et er eq qNotNine
  have pl32 : carry P 32 = 1 := by rw [row_low P 31,p31,pl31]
  have pl33 : carry P 33 = 1 := by rw [row_low P 32,p32,pl32]
  have pb33 := row_bit P W (W - 33) hP (Nat.sub_le _ _)
  have ph33 : carry P (W - 33) = 0 := by
    have he : carry P (W - 32) = (P 32 + carry P (W - 33)) / 10 := row_high P W 32 hP (by omega)
    rw [ph32,p32] at he
    omega
  have highP : (P 33 + carry P (W - 34)) / 10 = 0 := by
    have he : carry P (W - 33) = (P 33 + carry P (W - 34)) / 10 := row_high P W 33 hP (by omega)
    exact he.symm.trans ph33
  have pHi : P 33 ≤ 9 := zero_carry_upper _ _ highP
  have ep : U 33 = (P 33 + 1) % 10 + 9 := by
    calc
      U 33 = nextColumns P W 33 := (hPU 33 (by omega)).symm
      _ = (P 33 + carry P 33) % 10 + (P 32 + carry P (W - 33)) % 10 := row_grow P W 32 hP (by omega) hGrowP
      _ = (P 33 + 1) % 10 + 9 := by rw [pl33,p32,ph33]
  obtain ⟨pLo,pUpper,sameU⟩ := incoming_small_ancestor _ _ pHi uLo uHi ep
  have transfer : CarryTransfer 3 (A 33) (carry A 34) (carry A (V - 32))
      (carry A (V - 33)) (carry A (V - 34)) (P 33) :=
    same_matched_ancestor_transfer A P V 32 3 hA (by omega) hGrowA hAP (by decide) match32
  have ab33 := row_bit A V (V - 33) hA (Nat.sub_le _ _)
  have ab34 := row_bit A V (V - 34) hA (Nat.sub_le _ _)
  have aCut : carry A (V - 33) = (A 33 + carry A (V - 34)) / 10 := row_high A V 33 hA (by omega)
  have ports := three_transfer_ports _ _ _ _ _ _ ab33 ab34 pLo pUpper aCut transfer
  refine ⟨uLo,uHi,sameU,pl33,ph33,?_⟩
  rcases ports with lower | normal
  · obtain ⟨p2,a9,alpha1,beta0,delta0,low1⟩ := lower
    exact Or.inl ⟨by omega,p2,a9,alpha1,beta0,delta0,low1⟩
  · obtain ⟨p3,balanced,same⟩ := normal
    have choices : P 33 = 3 ∨ P 33 = 4 := by omega
    rcases choices with three | four
    · have match33 : Matched A V 33 0 := by
        constructor
        · simpa only [three,Nat.reduceSub,Nat.zero_add] using balanced
        · exact same
      have room := matched_terminal_room A V 33 0 (by omega) (by omega) hGrowA match33
      have v35 : 35 ≤ V := by omega
      have l37 : 37 ≤ L := by omega
      exact Or.inr (Or.inl ⟨by omega,three,by simpa only [Nat.zero_add] using match33.1,same,v35,l37⟩)
    · have match33 : Matched A V 33 1 := by
        constructor
        · simpa only [four,Nat.reduceSub] using balanced
        · exact same
      have room := matched_terminal_room A V 33 1 (by omega) (by omega) hGrowA match33
      have v35 : 35 ≤ V := by omega
      have l37 : 37 ≤ L := by omega
      exact Or.inr (Or.inr ⟨by omega,four,match33.1,same,v35,l37⟩)
'''

prefix=source[:source.index('private theorem row_bit')]
prefix=prefix[prefix.index('namespace '):]
prefix=prefix.replace('namespace P196.Research.'+old_module,'namespace P196.Research.'+module,1)
prefix='import '+old_module+'\n\n'+prefix+'open P196.Research.'+old_module+'\n\n'
head,conclusion=split_header(source,old_name)
head=head.replace('theorem '+old_name,'theorem '+new_name,1)
out=prefix+''.join(s for _,s,_ in copies)+helpers+head+':\n    ('+conclusion+') ∧\n    '+appendix+' := by\n'+body+'\n#print axioms '+new_name+'\nend P196.Research.'+module+'\n'
(root/(module+'.lean')).write_text(out)
audit_name='literal_'+old_name
ah,ac=split_header(audit,audit_name)
aprefix=audit[:audit.index('theorem ')]
aprefix=aprefix.replace('import '+old_module,'import '+module,1).replace('namespace P196.Research.'+old_module+'Audit','namespace P196.Research.'+module+'Audit',1)
aprefix=aprefix.replace('open P196.Research.'+old_module,'open P196.Research.'+module,1)
ah=ah.replace('theorem '+audit_name,'theorem literal_'+new_name,1)
names=['A','P','U','V','W','L','hA','hP','hU','hT','hR','hQ','hB','hV','hWV','hLW','hGrowA','hGrowP','hAP','hPU','hA0','hA24','hAl25','hP25','hPl25','hcU','hcT','hcR','hcQ','hcB','hcC','hsmall','hQ20','hQ21','hQ22','hQ23','hQ24','hQ25','hU24','hT24','hR23','hR24','hU25','hT25','hR25','hUh26','hTh26','hRh26','hU26','hOne','hNine']
assert len(names)==51
audit_out=aprefix+ah+':\n    ('+ac+') ∧\n    '+appendix+' :=\n  '+new_name+' '+' '.join(names)+'\n\n#print axioms literal_'+new_name+'\nend P196.Research.'+module+'Audit\n'
(root/(module+'Audit.lean')).write_text(audit_out)
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text());deps[str(parent/(old_module+'.olean'))]=hashlib.sha256((parent/(old_module+'.olean')).read_bytes()).hexdigest()
(root/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
driver=(parent/'verify_three_stages.py').read_text()
driver=driver.replace(old_module,module).replace('fourteen_eight_eighteen_excludes_next_nine','REMOVED_GENERIC')
driver=driver.replace(old_name,new_name)
driver=driver.replace("['REMOVED_GENERIC', '"+new_name+"']","['"+new_name+"']").replace("['REMOVED_GENERIC','"+new_name+"']","['"+new_name+"']")
assert 'REMOVED_GENERIC' not in driver
(root/'verify_three_stages.py').write_text(driver)
def fp(s):
 b=s.encode();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
(root/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps([dict(name=n,source_path=p,span=fp(s),exact_occurrences=out.count(s)) for n,s,p in copies],indent=2)+'\n')
(root/'PARENT_BOUNDARY_BINDING.json').write_text(json.dumps({'source_parent':'4148902a127bd38ade971a74198f8e6ec0eeb33f','readback':'e369dac8d2927712b679773af21b494d794e7db7','source':fp(source),'audit':fp(audit),'whole_parent_source_conclusion':conclusion,'whole_parent_literal_conclusion':ac,'arguments':names,'appendix':appendix,'full_original196_endpoint_compiled':False},indent=2)+'\n')
print(json.dumps({'source':fp(out),'audit':fp(audit_out),'arguments':len(names),'exact_private_copies':len(copies),'new_private_proofs':3,'dependency_objects':len(deps)}))
