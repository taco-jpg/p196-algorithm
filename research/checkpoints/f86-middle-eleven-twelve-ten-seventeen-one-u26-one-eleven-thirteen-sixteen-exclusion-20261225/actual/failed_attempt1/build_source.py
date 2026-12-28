from pathlib import Path
import hashlib,json
P=Path(__file__).resolve().parent;base=Path('/workspace/scratch')
module='SeventeenOneU26OneElevenThirteenElevenExclusion';name='same_u26_one_eleven_thirteen_eleven_excluded'
old=(base/'audit-seventeen-one-u26-one-eleven28-twenty29-0001/SeventeenOneU26OneEleven28TwentyRows29.lean').read_text()
start=old.index('private theorem row_bit');end=old.index('def ElevenTwentyRows29')
helpers=old[start:end]
prefix='''import SeventeenOneU26OneFiftyTwoPairs2829
import SeventeenOneU26OneThirteenSixteenFutureLower30
import GrowingNineReflectedObstruction

namespace P196.Research.SeventeenOneU26OneElevenThirteenElevenExclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneForward27
open P196.Research.SeventeenOneU26OneNine27FutureFrame28
open P196.Research.SeventeenOneU26OneFiftyTwoPairs2829
open P196.Research.SeventeenOneU26OneThirteenSixteenFutureLower30
open P196.Research.GrowingNineReflectedObstruction
open P196.Research.OneDoubleGrowthPort
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''
private='''private theorem selected_pair (t0 r0 a0 b0 c0 t r q a b c : Nat)
    (h : ((11,t0,r0,13,a0,b0,c0),(11,t,r,q,a,b,c)) ∈ AllowedPairs52) :
    t=4 ∧ r=8 ∧ q=16 ∧ a=1 := by
  simp [AllowedPairs52] at h
  omega

private theorem one_ap_bound (a b p : Nat) (hb : b≤1)
    (hp : p=(a+1)%10+(11+b)%10) : p≤11 := by
  have hm := Nat.mod_lt (a+1) (by decide : 0<10)
  have h : b=0 ∨ b=1 := by omega
  rcases h with rfl | rfl <;> simp only [Nat.reduceAdd,Nat.reduceMod] at hp <;> omega

private theorem finite_nine_port : ∀ (p : Fin 12) (b : Fin 2),
    11=p.val%10+(1+(p.val+b.val)/10)%10 → p.val=9 ∧ b.val=1 := by decide

private theorem nine_port (p b : Nat) (hp : p≤11) (hb : b≤1)
    (he : 11=p%10+(1+(p+b)/10)%10) : p=9 ∧ b=1 :=
  finite_nine_port ⟨p,Nat.lt_succ_of_le hp⟩ ⟨b,Nat.lt_succ_of_le hb⟩ he

private theorem eleven_bit_div (b : Nat) (hb : b≤1) : (11+b)/10=1 := by omega

private theorem small_bit_div (x b : Nat) (hx : x≤8) (hb : b≤1) :
    (x+b)/10=0 := Nat.div_eq_of_lt (by omega)

private theorem mod_nine_port (p u b : Nat) (hp : p≤18) (hb : b≤1)
    (hu : u=p%10) (hh : 1=(u+b)/10) : p=9 ∧ u=9 ∧ b=1 := by
  have hm := Nat.mod_lt p (by decide : 0<10)
  omega

private theorem nine_quotient_bit (b : Nat) (hb : b≤1) (he : 1=(9+b)/10) : b=1 := by omega

private theorem future_forces_tbit (r t b q : Nat) (ht : t≤1) (hb : b≤1)
    (hr : r=t) (hq : q=r%10+(r+b)%10) (hl : 2≤q) : t=1 := by
  have hs : r<10 := by omega
  have hsb : r+b<10 := by omega
  rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hsb] at hq
  omega

'''
combined=(base/'audit-seventeen-one-u26-one-fiftytwo-pairs-0001/SeventeenOneU26OneFiftyTwoPairs2829.lean').read_text()
a=combined.index('theorem same_u26_one_nine27_fiftytwo_pairs28_29');b=combined.index(' :\n    30 ≤ V',a)
header=combined[a:b].replace('same_u26_one_nine27_fiftytwo_pairs28_29',name)+' :\n    U 28=11 → Q U L 28=13 → U 29≠11'
args='A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine'
future=old[old.index('    have hRows27 :='):old.index('    have hBad :=')]
future='\n'.join(x[2:] if x.startswith('  ') else x for x in future.splitlines())+'\n'
body=''' := by
  intro hU28 hQ28 hU29
  obtain ⟨hV30,hL32,hA28U,hP28U,hAl29,hPl29,_,hPairs⟩ :=
    same_u26_one_nine27_fiftytwo_pairs28_29 '''+args+'''
  rw [hU28,hQ28,hU29] at hPairs
  obtain ⟨hT29,hR29,hQ29,hUh30⟩ := selected_pair _ _ _ _ _ _ _ _ _ _ _ hPairs
  have hA28 : A 28=11 := hA28U.trans hU28
  have hP28 : P 28=1 := Nat.add_right_cancel (show P 28+10=1+10 from hP28U.trans hU28)
  have h29V : 29<V := Nat.lt_of_lt_of_le (by decide : 29<30) hV30
  have h29W : 29<W := by rw [hWV]; exact Nat.lt.step h29V
  have h30L : 30<L := Nat.lt_of_lt_of_le (by decide : 30<32) hL32
  have h31L : 31<L := Nat.lt_of_lt_of_le (by decide : 31<32) hL32
  have hPort := same_one_double_growth_port A P U V W 28 hA hP hWV h29V
    hGrowA hGrowP hAP hPU hA0 hA28 hAl29 hP28 hPl29
    (by simpa only [hU29] using (by decide : 5≤11))
  have h30V : 30<V := hPort.1
  have h30W : 30<W := by rw [hWV]; exact Nat.lt.step h30V
  have h31W : 31<W := by rw [hWV]; exact Nat.succ_lt_succ h30V
  have ab29 := row_bit A V (V-29) hA (Nat.sub_le V 29)
  have pb30 := row_bit P W (W-30) hP (Nat.sub_le W 30)
  have p29eq : P 29=(A 29+1)%10+(11+carry A (V-29))%10 := by
    simpa only [hAP 29 (Nat.lt.step h29V),hAl29,hA28] using row_grow A V 28 hA h29V hGrowA
  have p29bound := one_ap_bound _ _ _ ab29 p29eq
  have ph29 := row_high P W 29 hP h29W
  have u29eq : 11=P 29%10+(1+(P 29+carry P (W-30))/10)%10 := by
    rw [← ph29]
    simpa only [hPU 29 (Nat.lt.step h29W),hU29,hPl29,hP28,Nat.add_zero] using row_grow P W 28 hP h29W hGrowP
  obtain ⟨hP29,hPh30⟩ := nine_port _ _ p29bound pb30 u29eq
  have hPl30 : carry P 30=0 := by rw [row_low P 29,hP29,hPl29]
  have u30eq : U 30=P 30%10 := by
    simpa only [hPU 30 (Nat.lt.step h30W),hPl30,hP29,hPh30,Nat.add_zero] using row_grow P W 29 hP h30W hGrowP
  have ub31 := row_bit U L (L-31) hU (Nat.sub_le L 31)
  have hu30 := row_high U L 30 hU h30L
  rw [hUh30] at hu30
  obtain ⟨hP30,hU30,hUh31⟩ := mod_nine_port _ _ _ (hP.2.2.1 30 h30W) ub31 u30eq hu30
  have pb31 := row_bit P W (W-31) hP (Nat.sub_le W 31)
  have ph30 := row_high P W 30 hP h30W
  rw [hPh30,hP30] at ph30
  have hPh31 := nine_quotient_bit _ pb31 ph30
  have hPl31 : carry P 31=0 := by rw [row_low P 30,hP30,hPl30]
  have ub29 := row_bit U L 29 hU (Nat.le_of_lt (Nat.lt_trans (by decide : 29<30) h30L))
  have tb29 := row_bit (T U L) L 29 hT (Nat.le_of_lt (Nat.lt_trans (by decide : 29<30) h30L))
  have rb29 := row_bit (R U L) L 29 hR (Nat.le_of_lt (Nat.lt_trans (by decide : 29<30) h30L))
  have hUl30 : carry U 30=1 := by rw [row_low U 29,hU29]; exact eleven_bit_div _ ub29
  have hTl30 : carry (T U L) 30=0 := by
    rw [row_low (T U L) 29,hT29]; exact small_bit_div _ _ (by decide : 4≤8) tb29
  have hRl30 : carry (R U L) 30=0 := by
    rw [row_low (R U L) 29,hR29]; exact small_bit_div _ _ (by decide : 8≤8) rb29
  have hUl31 : carry U 31=1 := by rw [row_low U 30,hU30,hUl30]
  have hT30 : T U L 30=0 := by
    simpa only [T,hU30,hUl30,hUh31] using row_ng U L 30 hU h30L hcU
  have tb31 := row_bit (T U L) L (L-31) hT (Nat.sub_le L 31)
  have rb31 := row_bit (R U L) L (L-31) hR (Nat.sub_le L 31)
  have tmod : carry (T U L) (L-31)%10=carry (T U L) (L-31) :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt tb31 (by decide : 1<10))
  have r30eq : R U L 30=carry (T U L) (L-31) := by
    simpa only [R,hT30,hTl30,Nat.zero_add,Nat.add_zero,Nat.zero_mod,tmod] using
      row_ng (T U L) L 30 hT h30L hcT
  have q30eq : Q U L 30=R U L 30%10+(R U L 30+carry (R U L) (L-31))%10 := by
    simpa only [Q,hRl30,Nat.add_zero] using row_ng (R U L) L 30 hR h30L hcR
'''+future+'''  have q30lower := future_sixteen_thirteen_sixteen_lower30 (Q U L) L hQ hB
    (Nat.le_trans (by decide : 31≤32) hL32) hcQ hcB hcC hsmall hQ27 ql28 bl28 cl28 hQ28 hQ29
  have hTh31 := future_forces_tbit _ _ _ _ tb31 rb31 r30eq q30eq q30lower
  exact growing_nine_reflected_impossible P U W L 30 hP hU hT h31W h31L hGrowP hcU
    hPU hP30 hPl31 hPh31 hUl31 hUh31 hTh31
'''
s=prefix+helpers+private+header+body+'\n#print axioms '+name+'\nend P196.Research.'+module+'\n'
audit='import '+module+'\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nopen P196.Research.'+module+'\nset_option autoImplicit false\nset_option Elab.async false\n'+header.replace('theorem '+name,'example',1)+' := by\n  exact '+name+' '+args+'\n#print axioms '+name+'\n'
P.joinpath(module+'.lean').write_text(s);P.joinpath(module+'Audit.lean').write_text(audit)
runner=(base/'audit-seventeen-one-u26-one-fiftytwo-pairs-0001/verify_three_stages.py').read_text().replace("module = 'SeventeenOneU26OneFiftyTwoPairs2829'","module = '"+module+"'")
deps=[('audit-seventeen-one-u26-one-fiftytwo-pairs-0001','SeventeenOneU26OneFiftyTwoPairs2829'),('audit-seventeen-one-u26-one-thirteen-sixteen-future-lower30-0001','SeventeenOneU26OneThirteenSixteenFutureLower30'),('audit-growing-nine-reflected-obstruction-0001','GrowingNineReflectedObstruction')]
extra=''
for d,m in deps:
 report=json.loads((base/d/'LEAN_VERIFICATION.json').read_text());assert report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
 q=base/d/(m+'.olean');assert hashlib.sha256(q.read_bytes()).hexdigest()==report['object']['sha256']
 extra+='dependency_objects['+repr(str(q))+'] = '+repr(report['object']['sha256'])+'\n'
runner=runner.replace('for path, expected in dependency_objects.items():',extra+'for path, expected in dependency_objects.items():',1)
runner=runner.replace('os.pathsep.join([str(root),','os.pathsep.join([str(root),'+','.join(repr(str(base/d)) for d,_ in deps)+',',1)
P.joinpath('verify_three_stages.py').write_text(runner)
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'status':'NEW_EXACT_CONDITIONAL_EXCLUSION_UNCOMPILED','guards':['U28=11','Q28=13'],'conclusion':'U29!=11','complete_same_history_telescope_retained':True,'finite_width_boundary':'The prior one-port proves30<V; the final obstruction only requires31<W and31<L, never31<V.','claimed_whole_branch_closure':False,'P196':'UNDECIDED'},indent=2)+'\n')
print(json.dumps({'source':len(s.encode()),'audit':len(audit.encode())}))
