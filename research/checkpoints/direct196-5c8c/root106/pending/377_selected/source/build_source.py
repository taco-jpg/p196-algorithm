from pathlib import Path
import re,json,hashlib
P=Path(__file__).resolve().parent
B=Path('/workspace/library-files/p196-research-scratch-5c8c105226cc')
old377=B/'root103-six-fourteen-fifteen-boundary-name-retry-v2/stage/sources/P196/Direct196Overflow/BSixFourteenFourteenReturn.lean'
old3779=B/'root105-three-seven-seven-nine-scalar-native-retry-v2/stage/sources/P196/Direct196Overflow/BThreeSevenSevenNineReturn.lean'
ns='Direct196Overflow.BThreeSevenSevenSelectedReturn'
def body(p,n):
 s=p.read_text().split('def '+n+' (t n : Nat) (d : Nat → Nat) : Prop :=\n',1)[1]
 return s.split('\n\ntheorem ',1)[0]
def selected(old,new):
 pre,inner=old.split('∃ (r : Nat → Nat) (R a j f l c : Nat),\n',1)
 return ('def '+new+' (t n : Nat) (d : Nat → Nat) : Prop :=\n'+pre+
  '∃ (r : Nat → Nat) (R a j f l c : Nat),\n    ('+inner.lstrip()+') ∧ j=1\n')
oldbody=body(old377,'ThreeSevenSevenEarlierAt')
oldnine=body(old3779,'ThreeSevenSevenNineEarlierAt')
defs=selected(oldbody,'ThreeSevenSevenSelectedAt')+'\n'+selected(oldnine,'ThreeSevenSevenNineSelectedAt')
intro='''import P196.Direct196Overflow.BThreeThreeFiveObstruction
import P196.Direct196Overflow.BThreeSevenSevenNineReturn

/-! SOURCE_ONLY_UNCOMPILED_PENDING_621_AND_335.
Both original existential history bodies are preserved byte-for-byte inside
the SAME witnesses, followed only by j=1. This removes both third-three
predecessor alternatives using the two new actual exclusions.
-/
namespace Direct196Overflow.BThreeSevenSevenSelectedReturn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail)
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem actual_twelve_source_third_bit
    (t n a j : Nat) (d : Nat → Nat) (abit : a<2) (jbit : j<2)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[12,4+9*a,3+9*j]) : j=1 := by
  by_cases zero : j=0
  · rcases (show a=0 ∨ a=1 by omega) with azero | aone
    · have bad : wordPrefix (columnSum d n) 3=[12,4,3] := by
        simpa only [zero,azero,Nat.reduceMul,Nat.reduceAdd] using head
      exact False.elim (BSixTwoOneObstruction.actual_twelve_four_three_impossible
        t n d can bad)
    · have bad : wordPrefix (columnSum d n) 3=[12,13,3] := by
        simpa only [zero,aone,Nat.reduceMul,Nat.reduceAdd] using head
      exact False.elim (BThreeThreeFiveObstruction.actual_twelve_thirteen_three_impossible
        t n d can bad)
  · omega

'''
proofs='''
theorem refine_three_seven_seven_selected
    (t n : Nat) (d : Nat → Nat)
    (history : BSixFourteenFourteenReturn.ThreeSevenSevenEarlierAt t n d) :
    ThreeSevenSevenSelectedAt t n d := by
  obtain ⟨can,head,room,clock,r,R,a,j,f,l,c,body⟩ := history
  have kept := body
  rcases body with ⟨canR,_adR,_roomR,_clockR,_width,_next,_map,_one,
    abit,jbit,_fbit,_lbit,_cbit,source,_rest⟩
  have selected := actual_twelve_source_third_bit (t-1) R a j r abit jbit canR source
  exact ⟨can,head,room,clock,r,R,a,j,f,l,c,kept,selected⟩

theorem previous_three_seven_seven_selected
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,7,7]) :
    ThreeSevenSevenSelectedAt t n d := by
  exact refine_three_seven_seven_selected t n d
    (BSixFourteenFourteenReturn.previous_three_seven_seven t n d room can head)

theorem refine_three_seven_seven_nine_selected
    (t n : Nat) (d : Nat → Nat)
    (history : BThreeSevenSevenNineReturn.ThreeSevenSevenNineEarlierAt t n d) :
    ThreeSevenSevenNineSelectedAt t n d := by
  obtain ⟨can,head,room,clock,r,R,a,j,f,l,c,body⟩ := history
  have kept := body
  rcases body with ⟨old,_selectedFourth⟩
  rcases old with ⟨canR,_adR,_roomR,_clockR,_width,_next,_map,_one,
    abit,jbit,_fbit,_lbit,_cbit,source,_rest⟩
  have selected := actual_twelve_source_third_bit (t-1) R a j r abit jbit canR source
  exact ⟨can,head,room,clock,r,R,a,j,f,l,c,kept,selected⟩

theorem previous_three_seven_seven_nine_selected
    (t n : Nat) (d : Nat → Nat) (room : 5≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 4=[3,7,7,9]) :
    ThreeSevenSevenNineSelectedAt t n d := by
  exact refine_three_seven_seven_nine_selected t n d
    (BThreeSevenSevenNineReturn.previous_three_seven_seven_nine t n d room can head)
'''
names=re.findall(r'^theorem (\w+)',proofs,re.M)
preds=['ThreeSevenSevenSelectedAt','ThreeSevenSevenNineSelectedAt']
prints='\n'+''.join('#print axioms '+ns+'.'+n+'\n' for n in names+preds)
src=intro+defs+proofs+prints+'end '+ns+'\n'
assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',src)
S=P/'BThreeSevenSevenSelectedReturn.lean';S.write_text(src)
opens=intro.split('namespace '+ns+'\n',1)[1].split('private theorem',1)[0]
audit='import P196.Direct196Overflow.BThreeSevenSevenSelectedReturn\nnamespace '+ns+'\n'+opens
headers={}
for n in names:
 h='theorem '+n+src.split('theorem '+n,1)[1].split(' := by',1)[0]
 headers[n]=h
 args='t n d history' if n.startswith('refine') else 't n d room can head'
 audit+=h.replace('theorem '+n,'example',1)+' :=\n  '+n+' '+args+'\n\n'
for n in preds:
 b=defs.split('def '+n+' (t n : Nat) (d : Nat → Nat) : Prop :=\n',1)[1].split('\n\ndef ',1)[0].rstrip()
 audit+='#check ('+n+' : Nat → Nat → (Nat → Nat) → Prop)\n\n'
 audit+='example (t n : Nat) (d : Nat → Nat) :\n    '+n+' t n d = (\n'+b+') := rfl\n\n'
A=P/'BThreeSevenSevenSelectedReturn.full4.audit.lean';A.write_text(audit+prints+'end '+ns+'\n')
def pin(p):
 b=p.read_bytes();return dict(path=str(p),bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
record=dict(status='SOURCE_ONLY_UNCOMPILED_PENDING_621_AND_335',source=pin(S),audit=pin(A),original_generic_history=pin(old377),original_nine_history=pin(old3779),full_public_headers=headers,full_theorem_assertions=4,definition_signatures=2,definition_body_assertions=2,pending_parents=['P196.Direct196Overflow.BSixTwoOneObstruction','P196.Direct196Overflow.BThreeThreeFiveObstruction'],same_witnesses=['r','R','a','j','f','l','c'],appended_conjunct='j=1',native_actions=0)
for old,new in [(oldbody,'ThreeSevenSevenSelectedAt'),(oldnine,'ThreeSevenSevenNineSelectedAt')]:
 pre,inner=old.split('∃ (r : Nat → Nat) (R a j f l c : Nat),\n',1)
 b=defs.split('def '+new+' (t n : Nat) (d : Nat → Nat) : Prop :=\n',1)[1].split('\n\ndef ',1)[0].rstrip()
 assert b==pre+'∃ (r : Nat → Nat) (R a j f l c : Nat),\n    ('+inner.lstrip()+') ∧ j=1'
record['literal_body_checks']=2
(P/'source_record.json').write_text(json.dumps(record,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:record[k] for k in ['status','source','audit','literal_body_checks']}))
