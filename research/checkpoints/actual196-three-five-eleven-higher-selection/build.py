import pathlib,json,re,hashlib
P=pathlib.Path('/tmp/p196-root95-3511-higher');P.mkdir(exist_ok=True)
M=json.loads(pathlib.Path('/tmp/p196-root95-m220-169-inputs/MANIFEST.json').read_text());providers={p['module']:p for p in M['providers']}
parent=providers['P196.Actual196NongrowthAdjacency.ThreeFiveElevenFiveStepSelection'];old=pathlib.Path(parent['source']['path']).read_text()
selected=pathlib.Path('/tmp/p196-root95-higher-selected/TenEighteenNineSelectedFourth.lean').read_text()
oldName='actual196_three_five_eleven_five_step_selection';selectedName='actual196_ten_eighteen_nine_higher_selected_history'
oldRaw=re.search(r'^theorem '+oldName+r'([\s\S]*?)\s*:=',old,re.M).group(1).rstrip()
selectedRaw=re.search(r'^theorem '+selectedName+r'([\s\S]*?)\s*:=',selected,re.M).group(1).rstrip()
selectedBody=selectedRaw[selectedRaw.index('(TenEighteenEarlierAt'):]
adapted=re.sub(r'\b(k|W|d)\b',lambda m:{'k':'(k-5)','W':'K','d':'t'}[m.group(0)],selectedBody)
names=old[old.rfind('  exact ⟨hk3,p,q,r,L,'):].split('⟨',1)[1].split('⟩',1)[0].strip()
assert all(re.fullmatch(r'\s*\w+\s*',x) for x in names.split(','))
pattern='(columnSum d W 3 = 9 ∨ columnSum d W 3 = 10 ∨\n           columnSum d W 3 = 11 ∨ columnSum d W 3 = 12 ∨ columnSum d W 3 = 18)'
payload='columnSum s J 3 = 4 ∧ columnSum t K 3 = 13 ∧\n          8≤K ∧ 10≤W ∧ 10≤k ∧\n          '+pattern+' ∧\n          '+adapted
raw=oldRaw+' ∧\n          (u = 1 → '+payload+') ∧\n          (u = 1 ↔ columnSum s J 3 = 4)'
module='P196.Actual196NongrowthAdjacency.ThreeFiveElevenHigherSelection';name='actual196_three_five_eleven_higher_selection'
header='''import Lean
import P196.Actual196NongrowthAdjacency.ThreeFiveElevenFiveStepSelection
import P196.Actual196NongrowthAdjacency.TenEighteenNineSelectedFourth

/-! SOURCE_ONLY_UNCOMPILED. The full existing3511 fifth history is retained.
The neutral-nine arm uses the newly accepted higher-fourth selection on the
SAME fifth row. The zero-third alternatives remain explicit and unchanged.
The original current fourth is correlated through all three earlier joins.
-/
namespace '''+module+'''
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow.BTenEighteenZeroNineReturn
open Actual196TwoFourteenOuterAncestry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

macro "threeFiveHigherBase[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem original_fourth_pattern
    (e f g r q p c n y : Nat)
    (_he : e≤1) (_hf : f≤1) (_hg : g≤1) (_hc : c≤1) (_hn : n≤1)
    (_r : r=(4+1)%10+(4+e)%10)
    (_reverse : 1=(r+g)/10)
    (_q : q+10*(r/10+1)=2*r+g)
    (_small : q+f<10) (_p : p=2*q+f)
    (_high : c=(p+n)/10)
    (_y : y=(p+1)%10+(18+c)%10) :
    y=9 ∨ y=10 ∨ y=11 ∨ y=12 ∨ y=18 := by
  omega

'''
proof=''' := by
  obtain ⟨'''+names+'''⟩ :=
    ThreeFiveElevenFiveStepSelection.actual196_three_five_eleven_five_step_selection
      k W d hcanon hW h0 h1 h2
  have sharp : u = 1 → '''+payload+''' := by
    intro one
    have neutral : wordPrefix (columnSum t K) 3=[10,18,9] := by
      simpa only [one,Nat.mul_one] using htcols
    have higher := TenEighteenNineSelectedFourth.actual196_ten_eighteen_nine_higher_selected_history
      (k-5) K t htclock neutral (hu1Profile one).2
    have thirteen : columnSum t K 3=13 := higher.2
    have room : 8≤K := higher.1.2.2.1
    have clock : 5≤k-5 := higher.1.2.1
    have four : columnSum s J 3=4 := by
      have eq := htfourth
      rw [hv1] at eq
      omega
    have rEquation : columnSum r L 3=(4+1)%10+(4+e)%10 := by
      simpa only [four] using hsfourth
    have qEquation :
        columnSum q L 3+10*(columnSum r L 3/10+1)=2*columnSum r L 3+g := by
      simpa only [hrlo4] using hqfourth
    have low3 := congrArg (fun xs : List Nat => xs.getD 3 0) hplow
    change carry (columnSum p L) 3=1 at low3
    have third := congrArg (fun xs : List Nat => xs.getD 2 0) hpcols
    change columnSum p L 2=18 at third
    have cbit := carry_bounded (columnSum p L) L hpa.2.2.1 (L-3) (Nat.sub_le L 3)
    have nbit := carry_bounded (columnSum p L) L hpa.2.2.1 (L-4) (Nat.sub_le L 4)
    have transition := (folded_carry_transition (columnSum p L) L 3
      (by omega) hpa.2.2.2.1).2
    have reverse : carry (columnSum p L) (L-3)=
        (columnSum p L 3+carry (columnSum p L) (L-4))/10 := by
      simpa only [show L-1-3=L-4 by omega] using transition
    have emitted := threeFiveHigherBase[growing_emission]
      (columnSum p L) L 3 hpa (by decide) (by omega) hpg
    rw [low3,third] at emitted
    have current : columnSum d W 3=
        (columnSum p L 3+1)%10+(18+carry (columnSum p L) (L-3))%10 :=
      (hpjoin 3 (by omega)).symm.trans emitted
    have pattern := original_fourth_pattern e f g
      (columnSum r L 3) (columnSum q L 3) (columnSum p L 3)
      (carry (columnSum p L) (L-3)) (carry (columnSum p L) (L-4))
      (columnSum d W 3) he hf hg cbit nbit rEquation hrupperEquation
      qEquation hqfourthBound hpfourth reverse current
    exact ⟨four,thirteen,room,by omega,by omega,pattern,higher⟩
  have iffFour : u=1 ↔ columnSum s J 3=4 :=
    ⟨fun one => (sharp one).1,hsFour⟩
  exact ⟨'''+names+''',sharp,iffFour⟩

#print axioms '''+module+'.'+name+'\nend '+module+'\n'
source=header+'theorem '+name+raw+proof
audit='import '+module+'\n\n'+header.split('namespace '+module+'\n',1)[1].split('macro ',1)[0]+'example'+raw+' := by\n  exact '+module+'.'+name+' k W d hcanon hW h0 h1 h2\n\n#print axioms '+module+'.'+name+'\n'
(P/'ThreeFiveElevenHigherSelection.lean').write_text(source);(P/'ImportedAudit.lean').write_text(audit);(P/'TYPE.txt').write_text(raw)
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
api=dict(schema='p196-full-api-v1',status='SOURCE_ONLY_UNCOMPILED',module=module,source=pin(source.encode()),audit=pin(audit.encode()),endpoints=[module+'.'+name],raw_public_types={module+'.'+name:raw},argument_order={module+'.'+name:['k','W','d','hcanon','hW','h0','h1','h2']},parent_type=pin(oldRaw.encode()),selected_type=pin(selectedRaw.encode()),selected_conclusion_substitution={'k':'(k-5)','W':'K','d':'t'},parent_field_count=len(names.split(',')),parent_fields=[x.strip() for x in names.split(',')],parent_source=parent['source'],parent_object=parent['object'],selected_original_result='/tmp/p196-root95-selected-m220-run-1/p196-root95-evidence/targets/TenEighteenNineSelectedFourth/RESULT.json',prior_accepted_proof_executions=0)
(P/'API_BINDINGS.json').write_text(json.dumps(api,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:api[k] for k in ['module','source','audit','parent_type','selected_type','parent_field_count']}))
