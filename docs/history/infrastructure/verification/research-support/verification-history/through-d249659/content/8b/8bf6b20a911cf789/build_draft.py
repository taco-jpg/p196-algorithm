from pathlib import Path
import re,json,hashlib
P=Path(__file__).resolve().parent
OLD=Path('/workspace/library-files/p196-root100-thirteen-zero-eleven-source-5c8c105226cc/BThirteenZeroElevenReturn.lean')
s=OLD.read_text()
def split_body(name):
    body=s.split('def '+name,1)[1].split('\n\ntheorem ',1)[0].split(':=',1)[1].strip()
    before,after=body.split('\n    Canonical',1)
    return before,'    Canonical'+after
p6105,b6105=split_body('SixTenFiveEarlierAt')
p13011,b13011=split_body('ThirteenZeroElevenEarlierAt')
def6105='''def SixTenFiveFourthAt (t n : Nat) (d : Nat → Nat) : Prop :=
  '''+p6105+'''
    (
'''+b6105+'''
    ) ∧ (carry (columnSum r R) R=0 →
      (((columnSum r R 3=9 ∧ carry (columnSum r R) 4=0 ∧
          carry (columnSum r R) (R-4)=1 ∧ columnSum d n 3=9) ∨
        (columnSum r R 3=10 ∧ carry (columnSum r R) 4=1 ∧
          columnSum d n 3=carry (columnSum r R) (R-4))) ∧
       (columnSum d n 3=0 ∨ columnSum d n 3=1 ∨ columnSum d n 3=9)))
'''
def13011='''def ThirteenZeroElevenFourthAt (t n : Nat) (d : Nat → Nat) : Prop :=
  '''+p13011+'''
    (
'''+b13011+'''
    ) ∧ SixTenFiveFourthAt (t-1) R r
'''
intro='''import P196.Direct196Overflow.BThirteenZeroElevenReturn
import P196.Direct196Overflow.BThreeFiveTwoFourthBound

/-!
SOURCE_ONLY selected fourth refinement. The two imported parents are still
native-pending at this source freeze. Every original selected-row clause is
retained literally. The new352 bound is applied to that SAME actual NG source;
the G branch, its arbitrary bits, width5 corner and complete trace remain.
-/
namespace Direct196Overflow.BSixTenFiveFourthReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open BThirteenZeroElevenReturn
open Actual196FourteenSourceNineReturnSlice (prefix_four)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

'''
names=['refine_six_ten_five_fourth','previous_six_ten_five_fourth','refine_thirteen_zero_eleven_fourth','previous_thirteen_zero_eleven_fourth']
preds=['SixTenFiveFourthAt','ThirteenZeroElevenFourthAt']
ns='Direct196Overflow.BSixTenFiveFourthReturn'
prints='\n'.join('#print axioms '+ns+'.'+n for n in names+preds)+'\n'
src=intro+def6105+'\n'+(P/'proof6105.fragment.lean').read_text()+'\n'+def13011+'\n'+(P/'proof13011.fragment.lean').read_text()+'\n'+prints+'end '+ns+'\n'
out=P/'BSixTenFiveFourthReturn.lean';out.write_text(src)
opens=intro[intro.index('open Lychrel196'):intro.index('set_option autoImplicit false')]
audit='import P196.Direct196Overflow.BSixTenFiveFourthReturn\n\nnamespace '+ns+'Audit\n'+opens+'open '+ns+'\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 1000000\n\n'
metadata={'module':'P196.'+ns,'theorems':[],'predicates':[]}
for name in names:
    header=src.split('theorem '+name,1)[1].split(' :=',1)[0].strip()
    args,result=header.rsplit(' :\n',1)
    audit+='example : ∀ '+re.sub(r'\((history|room|can|head) :',r'(_\1 :',args)+',\n    '+result.strip()+' :=\n  '+ns+'.'+name+'\n\n'
    metadata['theorems'].append(dict(name=ns+'.'+name,header=header,arguments=args,result=result.strip()))
for name,decl in zip(preds,[def6105,def13011]):
    body=decl.split(':=',1)[1].strip()
    audit+='#check ('+ns+'.'+name+' : Nat → Nat → (Nat → Nat) → Prop)\n\n'
    audit+='example (t n : Nat) (d : Nat → Nat) :\n  '+ns+'.'+name+' t n d =\n  ('+body+') := rfl\n\n'
    metadata['predicates'].append(dict(name=ns+'.'+name,signature='Nat → Nat → (Nat → Nat) → Prop',definition=decl.strip()))
audit+=prints+'end '+ns+'Audit\n'
(P/'BSixTenFiveFourthReturn.full4.audit.lean').write_text(audit)
(P/'public_types.json').write_text(json.dumps(metadata,indent=2,ensure_ascii=False)+'\n')
for p in [out,P/'BSixTenFiveFourthReturn.full4.audit.lean']:
    b=p.read_bytes();print(p.name,len(b),hashlib.sha256(b).hexdigest(),hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
