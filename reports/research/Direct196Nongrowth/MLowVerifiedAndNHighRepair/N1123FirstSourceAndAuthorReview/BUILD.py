from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
DONOR = Path('/workspace/scratch/p196-388-N1122-isolated-recovery1-prepared-v115/sources/P196/Direct196Nongrowth/NOneOneTwoTwoHighParents.lean')
FOUNDATION = Path('/workspace/scratch/p196-root370-M2247-low-native-v113/sources/P196/Foundations/LychrelDigitSums.lean')
PREFIX = Path('/workspace/scratch/p196-root370-M2247-low-native-v113/sources/P196/Drafts/ResearchMainExistenceAttempt/PrefixObstruction.lean')

def pin(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

donor = DONOR.read_text()
assert pin(donor.encode())['git_blob'] == 'a84482c676a766243dc33c533b774f435ab010f4'
starts = list(re.finditer(r'^(?:private )?theorem (\w+)', donor, re.M))
blocks = {m.group(1):donor[m.start():starts[i+1].start() if i+1<len(starts) else len(donor)]
          for i,m in enumerate(starts)}
names = ['fringe_carry_equations','fringe_growing_equation','canonical_next_map','bit_one',
         'one_step_clock','scalar_zero_or_nine','growing_from_first_one','scalar_growing_one',
         'scalar_third_after_zero','scalar_third_after_nine','growing_initial_profile']
selected = [blocks[n] for n in names]
new = (ROOT/'NEW_BODY.lean.txt').read_text()
header = '''import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction

/-!
SOURCE_ONLY_UNCOMPILED. Corrected sharp fifth-column bound for output prefix1123.
The earlier proposed bound10 was not written as a Lean theorem and is false for
the explicit finite row retained below. Bound11 leaves reflected carry4 free.
The eleven initial helpers are literal private-declaration reuse from exact
NOneOneTwoTwoHighParents source a84482c676a766243dc33c533b774f435ab010f4.
No prior prefix classifier, inverse table, rank proof, provider or native suite is rerun.
The raw domain has predecessor width>=5; the canonical domain has positive age
and the SAME supplied predecessor/current rows with current width>=6.
No claim is made for an unsupplied predecessor at age0, or for MLow at time1.
-/
namespace P196.Direct196Nongrowth.N1123FifthUpperBound
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

'''
source = header + ''.join(selected) + new + '\nend P196.Direct196Nongrowth.N1123FifthUpperBound\n'
public_names = ['one_one_two_three_next_fifth_le_eleven','canonical_one_one_two_three_fifth_le_eleven','one_one_two_three_fifth_ten_counterexample']
audit = '''import P196.Direct196Nongrowth.N1123FifthUpperBound
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.N1123FifthUpperBound
set_option autoImplicit false
set_option Elab.async false

'''
calls = ['q N hq hN hWord','n t hn ht p d N L hp hd hL hWord','']
for name, args in zip(public_names,calls):
    start = new.index('theorem '+name)
    end = new.index(' := by',start)
    decl = new[start:end]
    signature = decl.replace('theorem '+name,'example',1)
    audit += signature+' := by\n  exact P196.Direct196Nongrowth.N1123FifthUpperBound.'+name+(' '+args if args else '')+'\n\n'
for name in public_names:
    audit += '#check P196.Direct196Nongrowth.N1123FifthUpperBound.'+name+'\n'
    audit += '#print axioms P196.Direct196Nongrowth.N1123FifthUpperBound.'+name+'\n'

source_path = ROOT/'sources/P196/Direct196Nongrowth/N1123FifthUpperBound.lean'
audit_path = ROOT/'audit/ImportedAudit.lean'
for p,s in [(source_path,source),(audit_path,audit)]:
    p.parent.mkdir(parents=True,exist_ok=True)
    with p.open('x') as f:f.write(s)
input_record = {
    'schema':'direct386-N1123-fifth-upper-construction-input-v1',
    'donor':{'path':str(DONOR),**pin(donor.encode()),'text':donor},
    'foundation':{'path':str(FOUNDATION),**pin(FOUNDATION.read_bytes())},
    'prefix_provider':{'path':str(PREFIX),**pin(PREFIX.read_bytes())},
    'new_body':{'path':str(ROOT/'NEW_BODY.lean.txt'),**pin(new.encode()),'text':new},
    'literal_reused_declarations':[{ 'name':n,**pin(b.encode()),'text':b} for n,b in zip(names,selected)],
    'claim_notice':{'taskId':'p196-root370-N1123-next-fifth-le-ten','holder':370,'fence':1,
                    'updatedAt':1798513711782,'expiresAt':1798514611782,
                    'correction':'Root corrected public scope to bound11 before any source construction; historical task name is retained.'},
    'failed_proposal':{'statement':'nextColumns q N 4 <= 10 under prefix1123',
                      'status':'PRE_SOURCE_PROPOSAL_WITHDRAWN','lean_source_builds':0,'native_attempts':0,
                      'reason':'Reflected output contribution at4 uses q3+backCarry q N 4, not q3+backCarry q N 3.',
                      'candidate_counterexample':[10,0,2,1,9,10,9,1,2,0,10],
                      'Lean_counterexample_status':'SOURCE_ONLY_UNCOMPILED'},
    'counts':{'source_constructions':1,'native':0,'inverse_or_rank_runs':0,'old_comparisons':0}
}
with (ROOT/'INPUT.json').open('x') as f:f.write(json.dumps(input_record,indent=2)+'\n')
meta={'schema':'direct386-N1123-fifth-upper-first-freeze-v1','status':'SOURCE_ONLY_UNCOMPILED',
      'module':'P196.Direct196Nongrowth.N1123FifthUpperBound',
      'source':{'path':str(source_path),**pin(source.encode())},'audit':{'path':str(audit_path),**pin(audit.encode())},
      'input':pin((ROOT/'INPUT.json').read_bytes()),'builder':pin(Path(__file__).read_bytes()),
      'endpoints':public_names,'full_arities':[5,12,0],'literal_donor_declarations':11,
      'native':0,'source_comparisons':0,'false_bound10_source_attempts':0,
      'scope':'Raw fifth<=11 plus SAME canonical transport and explicit counterexample to10. MLow conditional consumer deferred.'}
with (ROOT/'METADATA.json').open('x') as f:f.write(json.dumps(meta,indent=2)+'\n')
print(json.dumps(meta))
