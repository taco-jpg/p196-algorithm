"""One SAME-row consumer construction; no Lean or old comparison execution."""
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
old_path=Path('/workspace/scratch/p196-root370-M2247-low-native-v113/sources/P196/Direct196Nongrowth/M2247LowNParents.lean')
bound_path=Path('/workspace/scratch/p196-direct386-N1123-fifth-upper-v117/normalization-r1/sources/P196/Direct196Nongrowth/N1123FifthUpperBound.lean')
def pin(t):
 b=t.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
old=old_path.read_text();bound=bound_path.read_text()
assert pin(old)['git_blob']=='2684428a88ce6f656b5feffe1e293248c9ac46e2'
assert pin(bound)['git_blob']=='e3baa2957c574d3ab78062b3af9f965ed56696a0'
start=old.index('theorem m_2247_low_n_parents\n');end=old.index(' := by',start)
old_head=old[start:end];cut=old_head.index(' :\n    6 ≤ K')
binders=old_head[:cut];old_result=old_head[cut+len(' :\n'):]
name='m_2247_low_late_nongrowing_nine'
new_binders=binders.replace('theorem m_2247_low_n_parents','theorem '+name,1)
assert new_binders.count('(ht : 1 ≤ t)')==1
new_binders=new_binders.replace('(ht : 1 ≤ t)','(ht : 2 ≤ t)',1)
consequence='''    (carry (columnSum r N) N = 0 →
      columnSum m K 4 = 9 ∧ columnSum r N 4 = 9 ∧
      carry (columnSum r N) 5 = 0 ∧ backCarry (columnSum r N) N 5 = 1 ∧
      ∃ p P, Canonical (orbit n (t - 2)) p P ∧
        5 ≤ P ∧ carry (columnSum p P) P = 1 ∧ P + 1 = N ∧
        nextWidth (columnSum p P) P = N ∧
        (∀ i, i < N → nextColumns (columnSum p P) P i = columnSum r N i) ∧
        columnSum r N 4 ≤ 11)'''
head=new_binders+' :\n    (\n'+old_result+'\n    ) ∧\n'+consequence
proof=(root/'PROOF.lean.txt').read_text()
prefix='''import P196.Direct196Nongrowth.M2247LowNParents
import P196.Direct196Nongrowth.N1123FifthUpperBound

/-!
SOURCE_ONLY_UNCOMPILED. SAME supplied canonical rows retain the entire accepted
MLow full12 result as the first grouped conjunct. Explicit age t>=2 supplies the
actual preceding row of N at t-1. The upper bound11 removes only the three
nongrowing tails13/14; the tail9 ports and every growing alternative remain.
No inverse/rank/classifier/native or accepted proof is replayed by construction.
-/
namespace P196.Direct196Nongrowth.M2247LowLateNongrowingNine
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

'''
source=prefix+head+' := by\n'+proof+'\n#print axioms '+name+'\nend P196.Direct196Nongrowth.M2247LowLateNongrowingNine\n'
audit='''import P196.Direct196Nongrowth.M2247LowLateNongrowingNine
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

'''+head.replace('theorem '+name,'example',1)+''' := by
  exact P196.Direct196Nongrowth.M2247LowLateNongrowingNine.m_2247_low_late_nongrowing_nine n t hn ht r m N K hr hm hK hWord

#check P196.Direct196Nongrowth.M2247LowLateNongrowingNine.m_2247_low_late_nongrowing_nine
#print axioms P196.Direct196Nongrowth.M2247LowLateNongrowingNine.m_2247_low_late_nongrowing_nine
'''
sp=root/'sources/P196/Direct196Nongrowth/M2247LowLateNongrowingNine.lean';ap=root/'audit/ImportedAudit.lean'
for p,t in [(sp,source),(ap,audit)]:
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('x') as f:f.write(t)
data={'schema':'direct386-MLow-late-consumer-input-v1','old_source':{'path':str(old_path),**pin(old),'text':old},'bound_source':{'path':str(bound_path),**pin(bound),'text':bound},'old_full12_header':old_head,'old_result_literal':old_result,'new_full12_header':head,'new_consequence':consequence,'proof':{'path':str(root/'PROOF.lean.txt'),**pin(proof),'text':proof},'domain_delta':{'only_original_premise_change':'1 <= t becomes 2 <= t','reason':'The retained N at t-1 has its actual predecessor.','same_rows':['r','N','m','K'],'new_older_witness':['p','P'],'old_growing_alternatives_retained':True},'accepted_MLow_result':{'git_blob':'baf990f98a50f00a5e088261d3b4ca745a0e3328','status':'CONTINUATION_TWO_PASS_EXACT_SAME_OBJECT','body_read':True},'bound_qualification':{'complete':'67c1e9cb07ee0b983d3148104fbe98841f3b8068','historical_author':120,'focused_delta':51,'status':'SOURCE_ONLY_UNCOMPILED'},'preexecution_dispatch_aborts':2,'counts':{'source_constructions':1,'source_comparisons':0,'native':0,'old_comparisons':0,'inverse_or_rank_runs':0}}
with (root/'INPUT.json').open('x') as f:f.write(json.dumps(data,indent=2)+'\n')
meta={'schema':'direct386-MLow-late-consumer-first-freeze-v1','status':'SOURCE_ONLY_UNCOMPILED','module':'P196.Direct196Nongrowth.M2247LowLateNongrowingNine','endpoint':name,'full_arity':12,'source':{'path':str(sp),**pin(source)},'audit':{'path':str(ap),**pin(audit)},'input':pin((root/'INPUT.json').read_text()),'builder':pin(Path(__file__).read_text()),'same_supplied_rows':['r','N','m','K'],'selected_nongrowing_tail':{'M4':9,'N4':9,'lowerN5':0,'backN5':1},'all_old_growing_alternatives_retained':True,'source_constructions':1,'source_comparisons':0,'native':0}
with (root/'METADATA.json').open('x') as f:f.write(json.dumps(meta,indent=2)+'\n')
print(json.dumps(meta))
