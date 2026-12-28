from pathlib import Path
import json,hashlib,re
ROOT=Path('/workspace/scratch/audit-three-twelve-ten-same-predecessor-return-0001')
ROOT.mkdir(parents=True,exist_ok=True)
MODULE='ThreeTwelveTenSamePredecessorReturn'
NS='P196.Research.'+MODULE
provider=Path('/workspace/scratch/audit-seventeen-one-return40-six-high100-first-native-0001/supplier/SixHigh100SamePredecessorExclusion.lean').read_text()
def fp(s):
 b=s.encode() if isinstance(s,str) else s
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
copies=[];helpers=''
for n in ['row_bit','row_high','row_low','row_ng','row_grow','room_after_nonhead']:
 start=provider.index('private theorem '+n+' ');end=provider.find('\nprivate theorem ',start+1)
 if end<0:end=provider.index('\ntheorem ',start+1)
 s=provider[start:end];helpers+=s+'\n';copies.append({'name':n,'span':s,'binding':fp(s)})
scalars='''private theorem three_twelve_predecessor_lower (z low p back u : Nat)
    (hb : back≤1) (hp : p=3 ∨ p=12)
    (e : u=(z+low)%10+(p+back)%10) : 2≤u := by
  rcases hp with h | h
  · subst p
    have small : 3+back<10 := by omega
    rw [Nat.mod_eq_of_lt small] at e
    omega
  · subst p
    have modulo : (12+back)%10=2+back := by omega
    rw [modulo] at e
    omega

private theorem low011_high000_two_rows (u t r q a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hlo : 2≤u)
    (hu : (u+a)/10=0) (ht : (t+b)/10=0) (hr : (r+c)/10=0)
    (et : t=u%10+(u+a)%10)
    (er : r=(t+1)%10+(t+b)%10)
    (eq : q=(r+1)%10+(r+c)%10) :
    (u=2 ∧ t=4 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=0 ∧ c=0) ∨
    (u=4 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=1 ∧ b=0 ∧ c=0) := by
  have uSmall : u<10 := by omega
  have uaSmall : u+a<10 := by omega
  have tBound : t≤9 := by omega
  have tbSmall : t+b<10 := by omega
  have rBound : r≤9 := by omega
  have et0 : t=2*u+a := by
    rw [Nat.mod_eq_of_lt uSmall,Nat.mod_eq_of_lt uaSmall] at et
    omega
  have er0 : r=(t+1)%10+(t+b) := by
    simpa only [Nat.mod_eq_of_lt tbSmall] using er
  by_cases tIs9 : t=9
  · have b0 : b=0 := by omega
    have r9 : r=9 := by
      simpa only [tIs9,b0,Nat.reduceAdd,Nat.reduceMod] using er0
    have c0 : c=0 := by omega
    have u4 : u=4 := by omega
    have a1 : a=1 := by omega
    have q9 : q=9 := by
      simpa only [r9,c0,Nat.reduceAdd,Nat.reduceMod] using eq
    exact Or.inr ⟨u4,tIs9,r9,q9,a1,b0,c0⟩
  · have tpSmall : t+1<10 := by omega
    rw [Nat.mod_eq_of_lt tpSmall] at er0
    have t4 : t=4 := by omega
    have u2 : u=2 := by omega
    have a0 : a=0 := by omega
    have b0 : b=0 := by omega
    have r9 : r=9 := by omega
    have c0 : c=0 := by omega
    have q9 : q=9 := by
      simpa only [r9,c0,Nat.reduceAdd,Nat.reduceMod] using eq
    exact Or.inl ⟨u2,t4,r9,q9,a0,b0,c0⟩

private theorem incoming_two_forces_nine (z p low back next : Nat)
    (hz : z≤18) (hp : p=3 ∨ p=12) (hb : back≤1) (hn : next≤1)
    (hl : low=p/10) (eh : back=(z+next)/10)
    (e : 2=(z+low)%10+(p+back)%10) :
    p=12 ∧ low=1 ∧ z=9 ∧ back=0 ∧ next=0 := by
  rcases hp with h | h
  · subst p
    have small : 3+back<10 := by omega
    rw [Nat.mod_eq_of_lt small] at e
    omega
  · subst p
    have low1 : low=1 := by omega
    have back0 : back=0 := by omega
    have z9 : z=9 := by omega
    have next0 : next=0 := by omega
    exact ⟨rfl,low1,z9,back0,next0⟩

private theorem incoming_four_one_ten (z p low back next : Nat)
    (hz : z≤18) (hp : p=3 ∨ p=12) (hb : back≤1) (hn : next≤1)
    (hl : low=p/10) (eh : back=(z+next)/10)
    (e : 4=(z+low)%10+(p+back)%10) :
    (z=1 ∧ back=0) ∨ (z=10 ∧ back=1) := by
  have bs : back=0 ∨ back=1 := by omega
  rcases hp with p3 | p12 <;> rcases bs with b0 | b1
  · have z1 : z=1 := by omega
    exact Or.inl ⟨z1,b0⟩
  · have z10 : z=10 := by omega
    exact Or.inr ⟨z10,b1⟩
  · have z1 : z=1 := by omega
    exact Or.inl ⟨z1,b0⟩
  · have z10 : z=10 := by omega
    exact Or.inr ⟨z10,b1⟩

'''
header='''theorem same_three_twelve_low011_high000_return
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hi : i+1<W) (hPi : P i=3 ∨ P i=12) (hPl : carry P i=0)
    (hUl : carry U (i+1)=0)
    (hTl : carry (nextColumns U L) (i+1)=1)
    (hRl : carry (nextColumns (nextColumns U L) L) (i+1)=1)
    (hUh : carry U (L-(i+1))=0)
    (hTh : carry (nextColumns U L) (L-(i+1))=0)
    (hRh : carry (nextColumns (nextColumns U L) L) (L-(i+1))=0) :
    i+2<W ∧
    U (i+1)=4 ∧ nextColumns U L (i+1)=9 ∧
    nextColumns (nextColumns U L) L (i+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L (i+1)=9 ∧
    carry U (i+2)=0 ∧ carry (nextColumns U L) (i+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) (i+2)=1 ∧
    carry U (L-(i+2))=1 ∧ carry (nextColumns U L) (L-(i+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-(i+2))=0 ∧
    carry P (i+1)=P i/10 ∧
    ((P (i+1)=1 ∧ carry P (W-(i+1))=0 ∧ carry P (i+2)=0) ∨
     (P (i+1)=10 ∧ carry P (W-(i+1))=1 ∧ carry P (i+2)=1))'''
proof=''' := by
  have hiL : i+1<L := by omega
  have ep := row_grow P W i hP hi hGrowP
  rw [hPU (i+1) (by omega)] at ep
  have pb := row_bit P W (W-(i+1)) hP (Nat.sub_le _ _)
  have pd := row_bit P W (W-(i+2)) hP (Nat.sub_le _ _)
  have lower := three_twelve_predecessor_lower
    (P (i+1)) (carry P (i+1)) (P i) (carry P (W-(i+1))) (U (i+1)) pb hPi ep
  have pl : carry P (i+1)=P i/10 := by
    simpa only [hPl,Nat.add_zero] using row_low P i
  have ph := row_high P W (i+1) hP hi
  simp only [Nat.add_assoc,Nat.reduceAdd] at ph
  have eu := row_high U L (i+1) hU hiL
  have th := row_high (nextColumns U L) L (i+1) hT hiL
  have rh := row_high (nextColumns (nextColumns U L) L) L (i+1) hR hiL
  have et := row_ng U L (i+1) hU hiL hcU
  have er := row_ng (nextColumns U L) L (i+1) hT hiL hcT
  have eq := row_ng (nextColumns (nextColumns U L) L) L (i+1) hR hiL hcR
  simp only [Nat.add_assoc,Nat.reduceAdd,hUh] at eu
  simp only [Nat.add_assoc,Nat.reduceAdd,hTh] at th
  simp only [Nat.add_assoc,Nat.reduceAdd,hRh] at rh
  simp only [Nat.add_assoc,Nat.reduceAdd,hUl,Nat.add_zero] at et
  simp only [Nat.add_assoc,Nat.reduceAdd,hTl] at er
  simp only [Nat.add_assoc,Nat.reduceAdd,hRl] at eq
  have ab := row_bit U L (L-(i+2)) hU (Nat.sub_le _ _)
  have bb := row_bit (nextColumns U L) L (L-(i+2)) hT (Nat.sub_le _ _)
  have cb := row_bit (nextColumns (nextColumns U L) L) L (L-(i+2)) hR (Nat.sub_le _ _)
  have rows := low011_high000_two_rows
    (U (i+1)) (nextColumns U L (i+1)) (nextColumns (nextColumns U L) L (i+1))
    (nextColumns (nextColumns (nextColumns U L) L) L (i+1))
    (carry U (L-(i+2))) (carry (nextColumns U L) (L-(i+2)))
    (carry (nextColumns (nextColumns U L) L) (L-(i+2)))
    ab bb cb lower eu.symm th.symm rh.symm et er eq
  rcases rows with ⟨u2,t4,_r9,_q9,a0,b0,_c0⟩ | ⟨u4,t9,r9,q9,a1,b0,c0⟩
  · have ep2value : 2=(P (i+1)+carry P (i+1))%10+(P i+carry P (W-(i+1)))%10 := by
      simpa only [u2] using ep
    have incoming := incoming_two_forces_nine
      (P (i+1)) (P i) (carry P (i+1)) (carry P (W-(i+1))) (carry P (W-(i+2)))
      (hP.2.2.1 (i+1) hi) hPi pb pd pl ph ep2value
    obtain ⟨_p12,_pl1,p9,_back0,next0⟩ := incoming
    have hi2W : i+2<W := by
      simpa only [Nat.add_assoc,Nat.reduceAdd] using
        room_after_nonhead P W (i+1) hP hi hP0 (by rw [p9]; decide)
    have hi2L : i+2<L := by omega
    have epNext := row_grow P W (i+1) hP (by simpa only [Nat.add_assoc,Nat.reduceAdd] using hi2W) hGrowP
    simp only [Nat.add_assoc,Nat.reduceAdd] at epNext
    rw [hPU (i+2) (by omega),p9,next0,Nat.add_zero,Nat.reduceMod] at epNext
    have uLower : 9≤U (i+2) := by omega
    have uhNext := row_high U L (i+2) hU hi2L
    simp only [Nat.add_assoc,Nat.reduceAdd,a0] at uhNext
    have uIs9 : U (i+2)=9 := by omega
    have backBound := row_bit U L (L-(i+3)) hU (Nat.sub_le _ _)
    have uBack0 : carry U (L-(i+3))=0 := by omega
    have lowU0 : carry U (i+2)=0 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd,u2,hUl,Nat.reduceDiv] using row_low U (i+1)
    have etNext := row_ng U L (i+2) hU hi2L hcU
    simp only [Nat.add_assoc,Nat.reduceAdd,uIs9,lowU0,uBack0,Nat.reduceMod] at etNext
    have tIs18 : nextColumns U L (i+2)=18 := by simpa only [Nat.reduceAdd] using etNext
    have thNext := row_high (nextColumns U L) L (i+2) hT hi2L
    simp only [Nat.add_assoc,Nat.reduceAdd,b0] at thNext
    have tUpper : nextColumns U L (i+2)≤9 := by omega
    exact False.elim ((by decide : ¬ ((18 : Nat)≤9)) (tIs18 ▸ tUpper))
  · have ep4value : 4=(P (i+1)+carry P (i+1))%10+(P i+carry P (W-(i+1)))%10 := by
      simpa only [u4] using ep
    have incoming := incoming_four_one_ten
      (P (i+1)) (P i) (carry P (i+1)) (carry P (W-(i+1))) (carry P (W-(i+2)))
      (hP.2.2.1 (i+1) hi) hPi pb pd pl ph ep4value
    have head := folded_emission_overflow P W 0 hP.1 hGrowP
    rw [hPU 0 (Nat.zero_lt_succ W)] at head
    have u01 : U 0=1 := by
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,hGrowP,hP0,
        carry,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] using head
    have carryOne0 : carry U 1=0 := by
      change (U 0+0)/10=0
      rw [u01]
      decide
    have hi2W : i+2<W := by
      by_cases room : i+2<W
      · exact room
      · have index : L-(i+2)=1 := by omega
        have highOne := a1
        rw [index] at highOne
        exact False.elim ((by decide : (1 : Nat)≠0) (highOne.symm.trans carryOne0))
    have ul2 : carry U (i+2)=0 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd,u4,hUl,Nat.reduceDiv] using row_low U (i+1)
    have tl2 : carry (nextColumns U L) (i+2)=1 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd,t9,hTl,Nat.reduceDiv] using row_low (nextColumns U L) (i+1)
    have rl2 : carry (nextColumns (nextColumns U L) L) (i+2)=1 := by
      simpa only [Nat.add_assoc,Nat.reduceAdd,r9,hRl,Nat.reduceDiv] using row_low (nextColumns (nextColumns U L) L) (i+1)
    refine ⟨hi2W,u4,t9,r9,q9,ul2,tl2,rl2,a1,b0,c0,pl,?_⟩
    have lowBound := row_bit P W (i+1) hP (by omega)
    have lowNext := row_low P (i+1)
    simp only [Nat.add_assoc,Nat.reduceAdd] at lowNext
    rcases incoming with ⟨p1,k0⟩ | ⟨p10,k1⟩
    · have lp0 : carry P (i+2)=0 := by omega
      exact Or.inl ⟨p1,k0,lp0⟩
    · have lp1 : carry P (i+2)=1 := by omega
      exact Or.inr ⟨p10,k1,lp1⟩

'''
options='''open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''
src='import P196.Foundations.LychrelDigitSums\n\nnamespace '+NS+'\n'+options+helpers+scalars+header+proof+'#print axioms same_three_twelve_low011_high000_return\nend '+NS+'\n'
args='P U W L i hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hi hPi hPl hUl hTl hRl hUh hTh hRh'
assert len(args.split())==25
audit='import '+MODULE+'\n'+options+header.replace('theorem same_','theorem literal_same_',1)+' :=\n  '+NS+'.same_three_twelve_low011_high000_return\n    '+args+'\n\n#print axioms literal_same_three_twelve_low011_high000_return\n'
(ROOT/(MODULE+'.lean')).write_text(src)
(ROOT/(MODULE+'Audit.lean')).write_text(audit)
(ROOT/'SOURCE_ONLY_SCOPE.json').write_text(json.dumps({'schema':1,'status':'DRAFT_SOURCE_ONLY_UNCOMPILED','module':MODULE,'source':fp(src),'audit':fp(audit),'generic_arguments':args.split(),'complete_public_header':header,'exact_copied_helpers':copies,'new_native_processes':0,'no_new_native_authority':True,'prior_column50_seconds':'612.2148865589926','intended_actual_application':'Existing Q42=15,Q44=15,U46=4,Q48=3,Q49=10 row. P0=10 is derived from original SAME A0=9 and growing A→P. All future/canonical premises stay in the actual consumer.','result':'Full U/T/R/Q successor4/9/9/9 with low011/reflected100, SAME next P in1/10, strict next width and exact P carry ports. The apparent U-next2 row contradicts the SAME P-next9 emission one more column later.','whole_branch_or_uniform_invariant':False,'canonical_admission':False,'P196':'UNDECIDED'},indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'source':fp(src),'audit':fp(audit),'public_arguments':25,'private_helpers':len(re.findall(r'(?m)^private theorem ',src)),'native_processes':0},indent=2))
