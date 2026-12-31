#!/usr/bin/env python3
"""Pure text construction from complete frozen parent definitions; no Lean."""
from pathlib import Path
import re,json
W=Path(__file__).resolve().parent
NS='Direct196Overflow.BOneSevenSixThreeSelectedReturn'
PARENT='_root_.Direct196Overflow.BTwoFourteenTwelveSixReturn.'
TEN='_root_.Direct196Overflow.BTenSixZeroFourthReturn.'
FIFTEEN='_root_.Direct196Overflow.BTenFifteenZeroFourth.'
old=(W/'references/1763.source.lean').read_text()
def declaration(s,name):
 m=re.search(r'^(?:private )?(?:theorem|def) '+name+r'\b',s,re.M);assert m
 n=re.search(r'^(?:private )?(?:theorem|def|macro) |^#print|^end ',s[m.end():],re.M)
 return s[m.start():m.end()+n.start() if n else len(s)].rstrip()
def extend(oldname,newname,addition):
 decl=declaration(old,oldname);header,rhs=decl.split(':=',1)
 pos=rhs.index(',\n',rhs.index('∃ '))+2
 prefix,body=rhs[:pos],rhs[pos:]
 selected_rhs=prefix+'    (\n'+body+'\n    ) ∧ '+addition
 restored=selected_rhs[:len(prefix)]+selected_rhs[len(prefix)+len('    (\n'):].split('\n    ) ∧ '+addition,1)[0]
 assert restored==rhs
 return header.replace('def '+oldname,'def '+newname,1)+':='+selected_rhs+'\n',{
  'old_name':oldname,'new_name':newname,'old_header':header,'old_rhs':rhs,
  'literal_prefix':prefix,'literal_existential_body':body,'addition':addition,
  'selected_rhs':selected_rhs,'inverse_rhs':restored,'literal_inverse':True}

one,one_inverse=extend('OneSevenSixThreeEarlierAt','OneSevenSixThreeSelectedAt',
 'a=b ∧ b=c ∧\n    ((a=0 ∧ b=0 ∧ c=0) ∨ (a=1 ∧ b=1 ∧ c=1)) ∧\n'
 '    (a=0 → '+TEN+'TenSixZeroThreeEarlierAt (t-1) R r)')
two,two_inverse=extend('TwoFourteenTwelveSixEarlierAt','TwoFourteenTwelveSixSelectedAt',
 'OneSevenSixThreeSelectedAt (t-1) R r')

prefix='''import P196.Direct196Overflow.BTwoFourteenTwelveSixReturn
import P196.Direct196Overflow.BTenSixZeroFourthReturn
import P196.Direct196Overflow.BTenFifteenZeroFourth

/-! SOURCE_ONLY_UNCOMPILED_PENDING_THREE_PARENTS.
Pure SAME-history composition. The entire old existential body is one
literal conjunct. The original bit order plus1060/10150 exclusions select
000 or111. The000 arm retains the entire10603 three-older history on the
SAME selected row. No row, scalar proof, width or clock premise is added.
-/
namespace Direct196Overflow.BOneSevenSixThreeSelectedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
open _root_.Direct196Overflow.BTwoFourteenTwelveSixReturn
  (OneSevenSixThreeEarlierAt TwoFourteenTwelveSixEarlierAt)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

'''

proof_one='''theorem refine_one_seven_six_three_history
    (t n : Nat) (d : Nat → Nat)
    (history : PARENTOneSevenSixThreeEarlierAt t n d) :
    OneSevenSixThreeSelectedAt t n d := by
  obtain ⟨can,head,room,clock,r,R,a,b,c,f,body⟩ := history
  have kept := body
  rcases body with ⟨canR,_adR,_width,_roomR,_clockR,abit,bbit,cbit,_fbit,
    ba,bc,_next,_maps,_one,source,_rest⟩
  rcases (show a=0 ∨ a=1 by omega) with a0 | a1
  · have b0 : b=0 := by omega
    have lowHead : wordPrefix (columnSum r R) 4=[10,6,0,3+9*c] := by
      simpa only [a0,b0,Nat.mul_zero,Nat.add_zero] using source
    obtain ⟨c0,deeper⟩ := TENprevious_ten_six_zero_three_or_twelve
      (t-1) R c r cbit canR lowHead
    exact ⟨can,head,room,clock,r,R,a,b,c,f,kept,by omega,by omega,
      Or.inl ⟨a0,b0,c0⟩,fun _ => deeper⟩
  · have b1 : b=1 := by
      by_cases selected : b=1
      · exact selected
      · have b0 : b=0 := by omega
        have highZero : wordPrefix (columnSum r R) 4=[10,15,0,3+9*c] := by
          simpa only [a1,b0,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.reduceAdd] using source
        exact False.elim (FIFTEENactual_ten_fifteen_zero_three_family_impossible
          (t-1) R c r cbit canR highZero)
    have c1 : c=1 := by omega
    exact ⟨can,head,room,clock,r,R,a,b,c,f,kept,by omega,by omega,
      Or.inr ⟨a1,b1,c1⟩,fun impossible => False.elim (by omega)⟩

theorem previous_one_seven_six_three_selected
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[1,7,6,3]) :
    OneSevenSixThreeSelectedAt t n d :=
  refine_one_seven_six_three_history t n d
    (PARENTprevious_one_seven_six_three t n d can head)

'''
proof_two='''theorem refine_two_fourteen_twelve_six_history
    (t n : Nat) (d : Nat → Nat)
    (history : PARENTTwoFourteenTwelveSixEarlierAt t n d) :
    TwoFourteenTwelveSixSelectedAt t n d := by
  obtain ⟨can,head,room,clock,r,R,body⟩ := history
  have kept := body
  rcases body with ⟨_canR,_adR,_width,_roomR,_clockR,_next,_maps,_zero,_source,
    _low1,_far1,_low2,_far2,_low3,_far3,_low4,_far4,
    _cut1,_cut2,_cut3,_cut4,_raw,inner⟩
  have selected := refine_one_seven_six_three_history (t-1) R r inner
  exact ⟨can,head,room,clock,r,R,kept,selected⟩

theorem previous_two_fourteen_twelve_six_selected
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[2,14,12,6]) :
    TwoFourteenTwelveSixSelectedAt t n d :=
  refine_two_fourteen_twelve_six_history t n d
    (PARENTprevious_two_fourteen_twelve_six t n d can head)

'''
def qualify(s):return s.replace('PARENT',PARENT).replace('FIFTEEN',FIFTEEN).replace('TEN',TEN)
names=['refine_one_seven_six_three_history','previous_one_seven_six_three_selected',
 'refine_two_fourteen_twelve_six_history','previous_two_fourteen_twelve_six_selected',
 'OneSevenSixThreeSelectedAt','TwoFourteenTwelveSixSelectedAt']
source=prefix+one+'\n'+qualify(proof_one)+two+'\n'+qualify(proof_two)+'end '+NS+'\n\n'
source+=''.join('#print axioms '+NS+'.'+name+'\n' for name in names)
(W/'BOneSevenSixThreeSelectedReturn.lean').write_text(source)
(W/'definition_inverse.json').write_text(json.dumps({'status':'EXACT_LITERAL_PARENT_BODY_EXTENSION',
 'source_parent':'references/1763.source.lean','inverses':[one_inverse,two_inverse]},indent=2,ensure_ascii=False)+'\n')
print('Wrote complete source with two exact parent-body inverses; no Lean invocation.')
