from pathlib import Path
import json,hashlib,re
P=Path(__file__).resolve().parent
module='SeventeenOneU26OneTwelveNineEntry30'
oldp=Path('/workspace/scratch/audit-seventeen-one-u26-one-fiftytwo-pairs-0001')
old=(oldp/'SeventeenOneU26OneFiftyTwoPairs2829.lean').read_text()
start=old.index('theorem same_u26_one_nine27_fiftytwo_pairs28_29')
head=old[start:old.index(' :\n',start)+2].replace('same_u26_one_nine27_fiftytwo_pairs28_29','same_u26_one_twelve_nine_enters_complementary30')
call=re.search(r'same_u26_one_nine27_pairs28_29 (A P U[^\n]+)',old).group(1)
generic=Path('/workspace/scratch/audit-complementary-nine-seven-step-0001/ComplementaryNineSevenStep.lean').read_text()
helpers=generic[generic.index('private theorem row_bit'):generic.index('private theorem complementary_large_nine')]
prefix='''import SeventeenOneU26OneFiftyTwoPairs2829
import ComplementaryNineSevenStep

namespace P196.Research.SeventeenOneU26OneTwelveNineEntry30
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneFiftyTwoPairs2829
open P196.Research.TwoDoubleGrowthPort
open P196.Research.ComplementaryNineSevenStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''+helpers
selector='''private theorem selected_nine (t0 r0 q0 a0 b0 c0 t r q a b c : Nat)
    (h : ((12,t0,r0,q0,a0,b0,c0),(9,t,r,q,a,b,c)) ∈ AllowedPairs52) :
    t0=4 ∧ r0=9 ∧ t=9 ∧ r=9 ∧ q=9 ∧ a=0 ∧ b=1 ∧ c=0 := by
  simp [AllowedPairs52,Prod.mk.injEq] at h
  omega

'''
concl='''
    U 28=12 → U 29=9 →
    32≤V ∧ 34≤L ∧ P 29=7 ∧
    A 29=4+9*carry A (V-29) ∧ carry A 30=carry A (V-29) ∧
    P 30=11 ∧ A 30=7+9*carry A (V-30) ∧ carry A 31=carry A (V-30) ∧
    U 30=9 ∧ T U L 30=9 ∧ R U L 30=9 ∧ Q U L 30=9 ∧
    carry U 30=1 ∧ carry (T U L) 30=0 ∧ carry (R U L) 30=1 ∧
    carry U (L-31)=0 ∧ carry (T U L) (L-31)=1 ∧ carry (R U L) (L-31)=0 ∧
    carry P 30=0 ∧ carry P (W-30)=1 ∧ carry P 31=1'''
proof=''' := by
  intro hu28 hu29
  obtain ⟨hv,hl,aa,pp,al,pl,_,pairs⟩ := same_u26_one_nine27_fiftytwo_pairs28_29 CALL
  have chosen := pairs
  rw [hu28,hu29] at chosen
  obtain ⟨ht28,hr28,ht29,hr29,hq29,uh30,th30,rh30⟩ := selected_nine
    (T U L 28) (R U L 28) (Q U L 28)
    (carry U (L-29)) (carry (T U L) (L-29)) (carry (R U L) (L-29))
    (T U L 29) (R U L 29) (Q U L 29)
    (carry U (L-30)) (carry (T U L) (L-30)) (carry (R U L) (L-30)) chosen
  have a28 : A 28=12 := aa.trans hu28
  have p28 : P 28=2 := by omega
  have ports := same_two_double_growth_port A P U V W 28 hA hP hWV (by omega)
    hGrowA hGrowP hAP hPU a28 al p28 pl
  have p29 : P 29=7 := (ports.2.2 hu29).1
  have ab28 := row_bit A V (V-29) hA (Nat.sub_le V 29)
  have ah28e := row_high A V 28 hA (by omega)
  have ah28 : carry A (V-28)=1 := by rw [a28] at ah28e; omega
  have a28match : A 28=3+9*carry A (V-28) := by rw [a28,ah28]
  have a29match := matched_e_step A V 29 3 4 hA (by decide) (by omega)
    hGrowA (by decide) (by decide) a28match
    (by rw [al,ah28]) (by rw [hAP 29 (by omega),p29])
  obtain ⟨a29,al30⟩ := a29match
  have ub28 := row_bit U L 28 hU (by omega)
  have tb28 := row_bit (T U L) L 28 hT (by omega)
  have ul29 : carry U 29=1 := by rw [row_low U 28,hu28]; omega
  have tl29 : carry (T U L) 29=0 := by rw [row_low (T U L) 28,ht28]; omega
  have rb29 := row_bit (R U L) L 29 hR (by omega)
  have qe : Q U L 29=(R U L 29+carry (R U L) 29)%10+
      (R U L 29+carry (R U L) (L-30))%10 :=
    row_ng (R U L) L 29 hR (by omega) hcR
  rw [hq29,hr29,rh30] at qe
  have rl29 : carry (R U L) 29=1 := by omega
  have step := complementary_nine_seven_step A P U V W L 29 hWV hLW hA hP hU hT hR
    (by omega) hGrowA hGrowP hcU hcT hcR hAP hPU hA0 a29 al30 p29 hu29 ht29 hr29
    ul29 tl29 rl29 uh30 th30 rh30
  obtain ⟨hv32,p30,a30,al31,u30,t30,r30,q30,ul30,tl30,rl30,uh31,th31,rh31,pl30,ph30,pl31⟩ := step
  exact ⟨by omega,by omega,p29,a29,al30,p30,a30,al31,u30,t30,r30,q30,
    ul30,tl30,rl30,uh31,th31,rh31,pl30,ph30,pl31⟩
'''.replace('CALL',call)
name='same_u26_one_twelve_nine_enters_complementary30'
s=prefix+selector+head+concl+proof+'\n#print axioms '+name+'\nend P196.Research.'+module+'\n'
a='import '+module+'\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24\nopen P196.Research.'+module+'\nset_option autoImplicit false\nset_option Elab.async false\n'+head.replace('theorem '+name,'example',1)+concl+' := by\n  exact '+name+' '+call+'\n#print axioms '+name+'\n'
P.joinpath(module+'.lean').write_text(s);P.joinpath(module+'Audit.lean').write_text(a)
r=(oldp/'verify_three_stages.py').read_text().replace("module = 'SeventeenOneU26OneFiftyTwoPairs2829'","module = '"+module+"'")
deps=[('/workspace/scratch/audit-seventeen-one-u26-one-fiftytwo-pairs-0001/SeventeenOneU26OneFiftyTwoPairs2829.olean','8524ae955af168e356da3d7a7c0a40e475164cfdfd917c57bc42fdee46e22db6'),('/workspace/scratch/audit-complementary-nine-seven-step-0001/ComplementaryNineSevenStep.olean','b996308a4ccdebe26b5073d8abbb5ce8f80e85c675cce83b4f59094bcd67a648')]
r=r.replace('for path, expected in dependency_objects.items():', ''.join('dependency_objects['+repr(x)+'] = '+repr(y)+'\n' for x,y in deps)+'for path, expected in dependency_objects.items():',1)
r=r.replace('os.pathsep.join([str(root),','os.pathsep.join([str(root),'+','.join(repr(str(Path(x).parent)) for x,_ in deps)+',',1)
P.joinpath('verify_three_stages.py').write_text(r)
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_ACTUAL_ENTRY','same_original_fifty_hypotheses_retained':True,'new_guards':['U28=12','U29=9'],'conclusion':'SAME A/P gives P29=7 with matched A29 base4; the checked generic complementary frame then yields P30=11, A30 base7, U/T/R/Q30=9, lowUTR30=101, reflectedUTR31=010, V>=32/L>=34.','no_future_carry_polarity_assumed':True,'whole_branch_exclusion':False,'self_propagating_claim':False,'full_consumer_unchanged':True},indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'audit_bytes':len(a.encode())}))
