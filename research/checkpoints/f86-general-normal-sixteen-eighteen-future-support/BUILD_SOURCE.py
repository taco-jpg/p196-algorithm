from pathlib import Path
import json,re,hashlib

B=Path(__file__).resolve().parent
P=Path('/workspace/scratch/cap-normal-sixteen-eighteen-ancestors-0002')
Q=Path('/workspace/scratch/cap-normal-sixteen-eighteen-nine-exclusion-0002')
G=Path('/workspace/scratch/audit-complementary-future-nine-eighteen-nine-0001')
M='NormalSixteenEighteenFutureSupport'
E='same_u26_nine_one_nine_eighteen_future_support'
parent=(P/'NormalSixteenEighteenAncestors.lean').read_text()
parent_audit=(P/'audit_repair/NormalSixteenEighteenAncestorsAudit.lean').read_text()
generic=(G/'ComplementaryFutureNineEighteenNine.lean').read_text()
older=(Q/'NormalSixteenEighteenNineExclusion.lean').read_text()
def fp(s):
 b=s.encode() if isinstance(s,str) else s
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def span(s,n):
 ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def) (\w+)',s))
 for i,m in enumerate(ms):
  if m.group(1)==n:return s[m.start():ms[i+1].start() if i+1<len(ms) else s.index('#print axioms',m.start())]
 raise ValueError(n)
def interface(s,n):
 h=span(s,n).split(':=',1)[0].rstrip();i=h.index('(');groups=[]
 while i<len(h):
  if h[i]==':':return groups,h[i+1:].strip(),h
  if h[i]!='(':i+=1;continue
  begin=i;i+=1;depth=1
  while depth:depth+=(h[i]=='(')-(h[i]==')');i+=1
  groups.append(h[begin:i])
 raise ValueError('interface')
gp,cp,_=interface(parent,'same_u26_nine_one_nine_eighteen_ancestor_ports')
ga,ca,_=interface(parent_audit,'literal_same_u26_nine_one_nine_eighteen_ancestor_ports')
assert gp==ga
args=[n for g in gp for n in g[1:g.index(':')].split()]
assert len(args)==51
prefix=parent[:parent.index('private theorem row_bit')]
prefix=prefix.replace('import NormalSixteenEighteenNineExclusion','import NormalSixteenEighteenAncestors').replace('namespace P196.Research.NormalSixteenEighteenAncestors','namespace P196.Research.'+M)
prefix+='open P196.Research.NormalSixteenEighteenAncestors\n\n'
copies=[];pieces=[]
for n in ['row_bit','row_high','row_low','row_ng','row_grow','bit_cases','eighteen_high','two_bits_small','nine_small_forces_both']:
 t=span(generic,n);pieces.append(t);copies.append(dict(name=n,supplier='ComplementaryFutureNineEighteenNine',span=fp(t)))
for n in ['current_nine_port','selected_eighteen_row']:
 t=span(older,n);pieces.append(t);copies.append(dict(name=n,supplier='NormalSixteenEighteenNineExclusion',span=fp(t)))
scalars='''private theorem high_small_successor (y z a b : Nat)
    (hy : y ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (highY : (y + a) / 10 = 1)
    (highZ : (z + b) / 10 = 1)
    (he : z = y % 10 + (y + a) % 10)
    (small : z % 10 + (z + b) % 10 ≤ 9) :
    y = 9 ∨ (14 ≤ y ∧ y ≤ 17) := by
  have ylo : 9 ≤ y := by
    clear highZ he small
    omega
  by_cases y9 : y = 9
  · exact Or.inl y9
  · have y10 : 10 ≤ y := by omega
    have balance : z + 20 = 2 * y + a := by
      clear highZ small
      omega
    have zlo : 9 ≤ z := by
      clear highY he balance small
      omega
    have zhi : z ≤ 14 := by
      clear hy ha highY he balance ylo y10 y9
      by_cases z9 : z = 9
      · omega
      · have z10 : 10 ≤ z := by omega
        omega
    exact Or.inr ⟨by omega,by omega⟩

private theorem growing_eighteen_support (q y alpha beta : Nat)
    (hq : q ≤ 18) (ha : alpha ≤ 1) (hb : beta ≤ 1)
    (hcut : alpha = (q + beta) / 10)
    (he : y = (q + 1) % 10 + (18 + alpha) % 10)
    (hy : y = 9 ∨ (14 ≤ y ∧ y ≤ 17)) :
    q = 0 ∨ (5 ≤ q ∧ q ≤ 9) ∨ (14 ≤ q ∧ q ≤ 17) := by
  have choices : q ≤ 8 ∨ q = 9 ∨ 10 ≤ q := by omega
  rcases choices with small | nine | large
  · have alpha0 : alpha = 0 := by
      clear he hy
      omega
    have ey : y = q + 9 := by
      rw [alpha0] at he
      omega
    rcases hy with y9 | upper
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · have alpha1 : alpha = 1 := by
      clear he hy
      omega
    have ey : y = q := by
      rw [alpha1] at he
      omega
    rcases hy with y9 | upper
    · omega
    · exact Or.inr (Or.inr ⟨by omega,by omega⟩)

'''
generic_theorem='''theorem future_nine_eighteen_successor_support (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hi : i + 2 < L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (hqi : q i = 9) (hqn : q (i + 1) = 18)
    (hql : carry q i = 1) (hBi : nextColumns q L i = 0)
    (hBl : carry (nextColumns q L) i = 0) :
    carry (nextColumns q L) ((L + 1) - (i + 2)) = 1 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - (i + 2)) = 1 ∧
    carry (nextColumns q L) (i + 2) = 0 ∧
    carry (nextColumns (nextColumns q L) (L + 1)) (i + 2) = 0 ∧
    (nextColumns q L (i + 2) = 9 ∨
      (14 ≤ nextColumns q L (i + 2) ∧ nextColumns q L (i + 2) ≤ 17)) ∧
    (q (i + 2) = 0 ∨ (5 ≤ q (i + 2) ∧ q (i + 2) ≤ 9) ∨
      (14 ≤ q (i + 2) ∧ q (i + 2) ≤ 17)) := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  change B i = 0 at hBi
  change carry B i = 0 at hBl
  have hC : Admissible (L + 1) C := by
    simpa only [C,nextWidth,hB0,if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have hi0 : i < L := by omega
  have hi1 : i + 1 < L := by omega
  have hiB : i < L + 1 := Nat.lt.step hi0
  have hi1B : i + 1 < L + 1 := Nat.lt.step hi1
  have hi2B : i + 2 < L + 1 := Nat.lt.step hi
  have qb2 := row_bit q L (L - (i + 2)) hq (Nat.sub_le _ _)
  have qh1 : carry q (L - (i + 1)) = 1 := by
    have he := row_high q L (i + 1) hq hi1
    change carry q (L - (i + 1)) = (q (i + 1) + carry q (L - (i + 2))) / 10 at he
    rw [hqn] at he
    exact he.trans (eighteen_high _ qb2)
  have ql1 : carry q (i + 1) = 1 := by rw [row_low q i,hqi,hql]
  have ql2 : carry q (i + 2) = 1 := by
    simpa only [Nat.add_assoc,hqn,ql1] using row_low q (i + 1)
  have b1 : B (i + 1) = 9 := by
    simpa only [hqn,ql1,hqi,qh1,Nat.reduceAdd,Nat.reduceMod] using row_grow q L i hq hi1 hg
  have bl1 : carry B (i + 1) = 0 := by rw [row_low B i,hBi,hBl]
  have bl2 : carry B (i + 2) = 0 := by
    simpa only [Nat.add_assoc,b1,bl1] using row_low B (i + 1)
  have bb1 := row_bit B (L + 1) ((L + 1) - (i + 1)) hB (Nat.sub_le _ _)
  have ci : C i = carry B ((L + 1) - (i + 1)) % 10 := by
    simpa only [hBi,hBl,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using row_ng B (L + 1) i hB hiB hB0
  have cib : C i ≤ 1 := calc
    C i = carry B ((L + 1) - (i + 1)) % 10 := ci
    _ ≤ carry B ((L + 1) - (i + 1)) := Nat.mod_le _ _
    _ ≤ 1 := bb1
  have clb := row_bit C (L + 1) i hC (Nat.le_of_lt hiB)
  have cl1 : carry C (i + 1) = 0 := by
    rw [row_low C i]
    exact Nat.div_eq_of_lt (two_bits_small _ _ cib clb)
  have bb2 := row_bit B (L + 1) ((L + 1) - (i + 2)) hB (Nat.sub_le _ _)
  have cb2 := row_bit C (L + 1) ((L + 1) - (i + 2)) hC (Nat.sub_le _ _)
  have c1 : C (i + 1) = 9 + (9 + carry B ((L + 1) - (i + 2))) % 10 := by
    simpa only [Nat.add_assoc,b1,bl1,Nat.reduceAdd,Nat.reduceMod] using row_ng B (L + 1) (i + 1) hB hi1B hB0
  have d1 : C (i + 1) % 10 + (C (i + 1) + carry C ((L + 1) - (i + 2))) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) (i + 1) hC hi1B hC0
    simp only [Nat.add_assoc,cl1,Nat.add_zero] at he
    rw [← he]
    exact hsmall (i + 1) hi1B
  obtain ⟨bh2,ch2,cn1⟩ := nine_small_forces_both _ _ _ bb2 cb2 c1 d1
  have cl2 : carry C (i + 2) = 0 := by
    simpa only [Nat.add_assoc,cn1,cl1] using row_low C (i + 1)
  have bb3 := row_bit B (L + 1) ((L + 1) - (i + 3)) hB (Nat.sub_le _ _)
  have cb3 := row_bit C (L + 1) ((L + 1) - (i + 3)) hC (Nat.sub_le _ _)
  have highB : (B (i + 2) + carry B ((L + 1) - (i + 3))) / 10 = 1 := by
    have he := row_high B (L + 1) (i + 2) hB hi2B
    simpa only [Nat.add_assoc,bh2] using he.symm
  have highC : (C (i + 2) + carry C ((L + 1) - (i + 3))) / 10 = 1 := by
    have he := row_high C (L + 1) (i + 2) hC hi2B
    simpa only [Nat.add_assoc,ch2] using he.symm
  have c2 : C (i + 2) = B (i + 2) % 10 +
      (B (i + 2) + carry B ((L + 1) - (i + 3))) % 10 := by
    simpa only [Nat.add_assoc,bl2,Nat.add_zero] using row_ng B (L + 1) (i + 2) hB hi2B hB0
  have d2 : C (i + 2) % 10 + (C (i + 2) + carry C ((L + 1) - (i + 3))) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) (i + 2) hC hi2B hC0
    simp only [Nat.add_assoc,cl2,Nat.add_zero] at he
    rw [← he]
    exact hsmall (i + 2) hi2B
  have profile := high_small_successor _ _ _ _ (hB.2.2.1 (i + 2) hi2B) bb3 cb3 highB highC c2 d2
  have qb3 := row_bit q L (L - (i + 3)) hq (Nat.sub_le _ _)
  have qcut : carry q (L - (i + 2)) = (q (i + 2) + carry q (L - (i + 3))) / 10 := by
    simpa only [Nat.add_assoc] using row_high q L (i + 2) hq hi
  have b2 : B (i + 2) = (q (i + 2) + 1) % 10 + (18 + carry q (L - (i + 2))) % 10 := by
    simpa only [Nat.add_assoc,ql2,hqn] using row_grow q L (i + 1) hq hi hg
  have support := growing_eighteen_support _ _ _ _ (hq.2.2.1 (i + 2) hi) qb2 qb3 qcut b2 profile
  exact ⟨bh2,ch2,bl2,cl2,profile,support⟩

'''
rowtuples=[(12,4,10,0,0,1,0),(12,5,12,5,1,1,1),(13,6,13,6,0,0,0),(13,6,13,7,0,0,1),(13,6,14,8,0,1,0),(14,8,17,14,0,0,0),(14,8,17,15,0,0,1),(14,8,18,16,0,1,0),(14,8,18,17,0,1,1)]
def rowbody(vals):
 return '(\n    '+' ∨\n    '.join('('+' ∧ '.join(v+' = '+str(n) for v,n in zip(vals,row))+')' for row in rowtuples)+')'
rowdef='def EighteenFutureRows (u t r q a b c : Nat) : Prop :=\n    '+rowbody(['u','t','r','q','a','b','c'])+'\n\n'
rowproof='''private theorem eighteen_following_rows (u t r q a b c : Nat)
    (ulo : 12 ≤ u) (uhi : u ≤ 14) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (highT : (t + b) / 10 = 0) (highR : (r + c) / 10 = 1)
    (et : t = u % 10 + (u + a) % 10)
    (er : r = (t + 1) % 10 + (t + b) % 10)
    (eq : q = r % 10 + (r + c) % 10)
    (support : q = 0 ∨ (5 ≤ q ∧ q ≤ 8) ∨ (14 ≤ q ∧ q ≤ 17)) :
    EighteenFutureRows u t r q a b c := by
  have choices : u = 12 ∨ u = 13 ∨ u = 14 := by omega
  rcases choices with rfl | rfl | rfl <;>
    rcases bit_cases a ha with rfl | rfl <;>
    rcases bit_cases b hb with rfl | rfl <;>
    rcases bit_cases c hc with rfl | rfl <;>
    simp only [Nat.reduceMod,Nat.reduceAdd] at et <;> subst t <;>
    simp only [Nat.reduceMod,Nat.reduceAdd] at er <;> subst r <;>
    simp only [Nat.reduceMod,Nat.reduceAdd] at eq <;> subst q <;>
    simp [EighteenFutureRows] at highT highR support ⊢

'''
appendix='''(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 →
      carry (nextColumns (Q U L) L) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) ((L + 1) - 33) = 1 ∧
      carry (nextColumns (Q U L) L) 33 = 0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L + 1)) 33 = 0 ∧
      (Q U L 33 = 0 ∨ (5 ≤ Q U L 33 ∧ Q U L 33 ≤ 8) ∨
        (14 ≤ Q U L 33 ∧ Q U L 33 ≤ 17)) ∧
      EighteenFutureRows (U 33) (T U L 33) (R U L 33) (Q U L 33)
        (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34)))'''
head='theorem '+E+'\n    '+' '.join(gp)+' :\n    ('+cp+') ∧\n    '+appendix
proof=''' := by
  have current := same_u26_nine_one_nine_eighteen_ancestor_ports
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25
    hUh26 hTh26 hRh26 hU26 hOne hNine
  refine ⟨current, ?_⟩
  intro q30nine u31nine q32eighteen
  obtain ⟨uLo,uHi,_sameU,_pl33,_ph33,_ports⟩ := current.2 q30nine u31nine q32eighteen
  have qNotNine := current.1.2 q30nine u31nine q32eighteen
  have repeated := current.1.1
  obtain ⟨_a31,_p31,_v34,l36,_ql32,row32,_six,_nine32⟩ := repeated.2 q30nine u31nine
  have selected32 : NineReturnRows (U 32) (T U L 32) (R U L 32) 18
      (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)) := by
    simpa only [q32eighteen] using row32
  obtain ⟨u32,t32,r32,_uh33,th33,rh33⟩ := selected_eighteen_row _ _ _ _ _ _ selected32
  have row31 := repeated.1.1.2 q30nine
  have selected31 : NineNextRows 9 (T U L 31) (R U L 31) (Q U L 31)
      (carry U (L - 32)) (carry (T U L) (L - 32)) (carry (R U L) (L - 32)) := by
    simpa only [u31nine] using row31
  obtain ⟨_t31,_r31,q31,_uh32,_th32,_rh32⟩ := current_nine_port _ _ _ _ _ _ selected31
  obtain ⟨ql31,b31,bl31,_cl31,_q3,_q8,_q12,_q17,_next⟩ :=
    repeated.1.1.1.1.1.2 q30nine q31
  clear current repeated row32 selected32 row31 selected31 _ports _six _nine32 _next
  have qb33 := row_bit (Q U L) L (L - 33) hQ (Nat.sub_le _ _)
  have qh32 : carry (Q U L) (L - 32) = 1 := by
    have he : carry (Q U L) (L - 32) = (Q U L 32 + carry (Q U L) (L - 33)) / 10 :=
      row_high (Q U L) L 32 hQ (by omega)
    rw [q32eighteen] at he
    exact he.trans (eighteen_high _ qb33)
  have qh31 : carry (Q U L) (L - 31) = 1 := by
    have he : carry (Q U L) (L - 31) = (Q U L 31 + carry (Q U L) (L - 32)) / 10 :=
      row_high (Q U L) L 31 hQ (by omega)
    rw [q31,qh32] at he
    exact he
  have b31zero : nextColumns (Q U L) L 31 = 0 := by
    simpa only [qh31] using b31
  obtain ⟨bh33,ch33,bl33,cl33,_bSupport,qSupport⟩ :=
    future_nine_eighteen_successor_support (Q U L) L 31 hQ hB (by omega)
      hcQ hcB hcC hsmall q31 q32eighteen ql31 b31zero bl31
  change Q U L 33 = 0 ∨ (5 ≤ Q U L 33 ∧ Q U L 33 ≤ 9) ∨
    (14 ≤ Q U L 33 ∧ Q U L 33 ≤ 17) at qSupport
  have support : Q U L 33 = 0 ∨ (5 ≤ Q U L 33 ∧ Q U L 33 ≤ 8) ∨
      (14 ≤ Q U L 33 ∧ Q U L 33 ≤ 17) := by
    rcases qSupport with zero | small | large
    · exact Or.inl zero
    · exact Or.inr (Or.inl ⟨small.1,by omega⟩)
    · exact Or.inr (Or.inr large)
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
  have rows := eighteen_following_rows _ _ _ _ _ _ _ uLo uHi ub34 tb34 rb34 highT highR et er eq support
  exact ⟨bh33,ch33,bl33,cl33,support,rows⟩

'''
source=prefix+''.join(pieces)+scalars+generic_theorem+rowdef+rowproof+head+proof+'#print axioms '+E+'\nend P196.Research.'+M+'\n'
generic_header=generic_theorem.split(':= by',1)[0].rstrip()
gg,cg,_=interface(source,'future_nine_eighteen_successor_support')
generic_args=[n for g in gg for n in g[1:g.index(':')].split()]
literal_rows=rowbody(['U 33','T U L 33','R U L 33','Q U L 33','carry U (L - 34)','carry (T U L) (L - 34)','carry (R U L) (L - 34)'])
literal_appendix=appendix.replace('EighteenFutureRows (U 33) (T U L 33) (R U L 33) (Q U L 33)\n        (carry U (L - 34)) (carry (T U L) (L - 34)) (carry (R U L) (L - 34))',literal_rows)
audit_prefix=prefix.replace('import NormalSixteenEighteenAncestors','import '+M).replace('namespace P196.Research.'+M,'namespace P196.Research.'+M+'Audit')
audit=audit_prefix+generic_header.replace('theorem future_','theorem literal_future_',1)+' :=\n  P196.Research.'+M+'.future_nine_eighteen_successor_support '+' '.join(generic_args)+'\n\n'
audit+='theorem literal_'+E+'\n    '+' '.join(ga)+' :\n    ('+ca+') ∧\n    '+literal_appendix+' :=\n  P196.Research.'+M+'.'+E+' '+' '.join(args)+'\n\n#print axioms literal_'+E+'\nend P196.Research.'+M+'Audit\n'
for n,t in [(M+'.lean',source),(M+'Audit.lean',audit)]:
 assert not (B/n).exists();(B/n).write_text(t)
(B/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps(copies,indent=2)+'\n')
(B/'PARENT_BOUNDARY_BINDING.json').write_text(json.dumps(dict(schema=1,parent_commit='53e349fbe4537d127ba07b9e345178dd244fcf90',parent_readback='8ffd0855eaadbb40132d3a9fd23577a8b5d4912e',source=fp(parent),audit=fp(parent_audit),arguments=args,whole_parent_source_conclusion=cp,whole_parent_literal_conclusion=ca,appendix=appendix,literal_appendix=literal_appendix),indent=2)+'\n')
dep=json.loads((P/'INPUT_OBJECT_BINDINGS.json').read_text());dep[str(P/'NormalSixteenEighteenAncestors.olean')]='737388f55bdb24d828e0bd221323ecdf6ac84c7644dbbe76e48485e9552f3d48'
(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(dep,indent=2)+'\n')
driver=(P/'verify_three_stages.py').read_text().replace('NormalSixteenEighteenAncestors',M).replace('same_u26_nine_one_nine_eighteen_ancestor_ports',E)
(B/'verify_three_stages.py').write_text(driver)
(B/'PREEXECUTION.json').write_text(json.dumps(dict(schema=1,status='READY_NEW_COMPONENT_ONLY',source=fp(source),audit=fp(audit),dependencies=len(dep),actual_arguments=51,generic_arguments=len(generic_args),new_public_assumptions=[],new_helper_native_runs=0,old_stage_reruns=0,whole_original196_chain_compiled=False,finite_enumeration_runs=0,rows=rowtuples,scope='Owned normal Q16 / U29nine branch; SAME q31=9,q32=18 future cuts and actual correlated row33, no low-Q-zero frame assumption.'),indent=2)+'\n')
print(json.dumps(dict(source=fp(source),audit=fp(audit),actual_arguments=len(args),generic_arguments=len(generic_args),dependencies=len(dep),row_count=len(rowtuples))))
