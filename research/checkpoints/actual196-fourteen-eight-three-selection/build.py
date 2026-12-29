from pathlib import Path
import json,re,hashlib
P=Path('/tmp/p196-root95-fourteen-eight-three')
module='P196.Actual196NongrowthAdjacency.FourteenEightThreeSelection'
head='''import P196.Actual196FourteenSourceNineReturnSlice07

/-! SOURCE_ONLY_UNCOMPILED. Boundary741 and actual143 bit selection.
The accepted interior inverse uniqueness theorem is reused directly. -/
namespace P196.Actual196NongrowthAdjacency.FourteenEightThreeSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open Agent107.FoldedTransducer
open Actual196FourteenSourceNineReturnSlice
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
set_option maxRecDepth 100000

'''
def cert(ports):
    s='(SevenColumn.NoOverflow.nil _ _)'
    for z in reversed(ports):s='(SevenColumn.NoOverflow.cons (z := '+str(z)+') (by decide) (by decide) (by decide) (by decide) '+s+')'
    return s
rows=[('seven_four_one',[7,4,1],[3,12,0],[1,0,0]),('fourteen_eight_three',[14,8,3],[7,4,1],[0,0,1]),('fourteen_eight_twelve',[14,8,12],[7,4,6],[0,0,0]),('fourteen_seventeen_three',[14,17,3],[7,8,11],[0,1,1]),('fourteen_seventeen_twelve',[14,17,12],[7,8,16],[0,1,0])]
def ls(a):return '['+','.join(map(str,a))+']'
source=head
for name,target,origin,ports in rows:
    source+='private theorem '+name+'_nongrowing_source\n    (s : List Nat) (h : SevenColumn.NoOverflow '+ls(target)+' s 0 0) :\n    s='+ls(origin)+' := by\n'
    source+='  have fixed : SevenColumn.NoOverflow '+ls(target)+' '+ls(origin)+' 0 0 :=\n    '+cert(ports)+'\n'
    source+='  exact Actual196BSecondNongrowingRootOneNongrowingUniqueness.interior_nongrowing_unique\n    '+ls(target)+' s '+ls(origin)+' 0 0\n'
    source+='    (by\n      intro v hv\n      simp only [List.mem_cons,List.mem_singleton] at hv\n      rcases hv with rfl | rfl | rfl <;> decide)\n    (by decide) (by decide) h fixed\n\n'
source+=(P/'PUBLIC.txt').read_text()+'\nend '+module+'\n'
names={'actual196_seven_four_one_impossible':['k','W','d','hW','hcanon','hprefix'],'actual196_fourteen_eight_three_selected_predecessor':['k','W','p','z','d','hW','hp','hz','hcanon','hprefix']}
raw={module+'.'+n:re.search(r'^theorem '+n+r'([\s\S]*?)\s*:=',source,re.M).group(1).rstrip() for n in names}
audit='import '+module+'\n\n'+head.split('\nnamespace '+module+'\n',1)[1]
for n,args in names.items():
    full=module+'.'+n;source+='\n#print axioms '+full+'\n';audit+='\nexample'+raw[full]+' :=\n  '+full+' '+' '.join(args)+'\n\n#print axioms '+full+'\n'
(P/'FourteenEightThreeSelection.lean').write_text(source);(P/'ImportedAudit.lean').write_text(audit)
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
api=dict(status='SOURCE_ONLY_UNCOMPILED',module=module,source=pin(source.encode()),audit=pin(audit.encode()),endpoints=list(raw),raw_public_types=raw,argument_order={module+'.'+n:a for n,a in names.items()},full_endpoint_count=2,explicit_caller_argument_count=16,complete_predicate_bodies={},native_invocations=0)
(P/'API_BINDINGS.json').write_text(json.dumps(api,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(source=api['source'],audit=api['audit'],raw_type_bytes=[len(x.encode()) for x in raw.values()],callers=16)))
