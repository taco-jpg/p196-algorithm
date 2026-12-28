from pathlib import Path
import json
P=Path(__file__).resolve().parent
old=Path('/workspace/scratch/audit-seventeen-one-u26-one-nine-two-future-lower30-0001/SeventeenOneU26OneNineTwoFutureLower30.lean').read_text()
module='GrowingNineReflectedObstruction';name='growing_nine_reflected_impossible'
prefix=old[:old.index('private theorem bit_small_div')].replace('SeventeenOneU26OneNineTwoFutureLower30',module)
header='''theorem growing_nine_reflected_impossible (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hiP : i+1<W) (hiU : i+1<L)
    (hg : carry P W=1) (hcU : carry U L=0)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hp : P i=9) (hpl : carry P (i+1)=0)
    (hph : carry P (W-(i+1))=1)
    (hul : carry U (i+1)=1) (huh : carry U (L-(i+1))=1)
    (hth : carry (nextColumns U L) (L-(i+1))=1) : False'''
proof=''' := by
  have ue : U (i+1)=P (i+1)%10 := by
    simpa only [hPU (i+1) (Nat.lt.step hiP),hp,hpl,hph,Nat.add_zero] using
      row_grow P W i hP hiP hg
  have us : U (i+1)<10 := by rw [ue]; exact Nat.mod_lt _ (by decide : 0<10)
  have ub := row_bit U L (L-((i+1)+1)) hU (Nat.sub_le L ((i+1)+1))
  have uh := row_high U L (i+1) hU hiU
  rw [huh] at uh
  have ueq : U (i+1)=9 := by omega
  have unext : carry U (L-((i+1)+1))=1 := by rw [ueq] at uh; omega
  have teq : nextColumns U L (i+1)=0 := by
    simpa only [ueq,hul,unext] using row_ng U L (i+1) hU hiU hcU
  have tb := row_bit (nextColumns U L) L (L-((i+1)+1)) hT (Nat.sub_le L ((i+1)+1))
  have th := row_high (nextColumns U L) L (i+1) hT hiU
  rw [hth,teq,Nat.zero_add] at th
  omega
'''
s=prefix+header+proof+'\n#print axioms '+name+'\nend P196.Research.'+module+'\n'
a='import '+module+'\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.'+module+'\nset_option autoImplicit false\nset_option Elab.async false\n'+header.replace('theorem '+name,'example',1)+' := by\n  exact '+name+' P U W L i hP hU hT hiP hiU hg hcU hPU hp hpl hph hul huh hth\n#print axioms '+name+'\n'
P.joinpath(module+'.lean').write_text(s);P.joinpath(module+'Audit.lean').write_text(a)
r=Path('/workspace/scratch/audit-seventeen-one-u26-one-nine-two-future-lower30-0001/verify_three_stages.py').read_text().replace('SeventeenOneU26OneNineTwoFutureLower30',module);P.joinpath('verify_three_stages.py').write_text(r)
print(json.dumps({'source':len(s.encode()),'audit':len(a.encode())}))
