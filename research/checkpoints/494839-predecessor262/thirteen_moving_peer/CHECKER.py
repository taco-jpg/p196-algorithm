from pathlib import Path
import hashlib
import json
import re
import shutil
from binding_helpers import pin, parse

R = Path('/workspace/scratch/494839441414')
D = R / 'semantic_pending/root_cp262_moving_dual_peer'
P = D / 'packet'
P.mkdir(parents=True, exist_ok=True)
PREFIX = 'P196.W20ScalarT240.'
checks = []

def ck(name, value):
    checks.append({'name': name, 'pass': bool(value)})

def save(path, value):
    f = P / path
    f.parent.mkdir(parents=True, exist_ok=True)
    text = json.dumps(value, ensure_ascii=False, indent=2) + '\n'
    f.write_text(text)
    return pin(text)

primary = {
    'Terminal5ThirteenMovingDualAlgebra': '9a154ba1280afa038bce19fc1303dccd67d304fc',
    'Terminal5ThirteenMovingDualActual': '9d9d4a7510e6081840da89b6e1c57098b2587820',
}
locations = {n: R / 'root_pending/checkpoint262/source/P196/W20ScalarT240' / (n + '.lean') for n in primary}
locations.update({
    'Terminal5ThreeNineSixthAlgebra': R / 'root_pending/checkpoint256/source/P196/W20ScalarT240/Terminal5ThreeNineSixthAlgebra.lean',
    'Terminal9FourElevenProfileAlgebra': R / 'root_pending/checkpoint262/source/P196/W20ScalarT240/Terminal9FourElevenProfileAlgebra.lean',
    'Terminal9FourElevenProfileActual': R / 'root_pending/checkpoint262/source/P196/W20ScalarT240/Terminal9FourElevenProfileActual.lean',
    'MovingColumnDualTrap': R / 'semantic_pending/moving_column_dual_trap/source/P196/W20ScalarT240/MovingColumnDualTrap.lean',
})
ref = R / 'semantic_pending/root_cp259_selection_peer/packet/reference/P196/W20ScalarT240'
for name in ['Spec','OuterHead','ColumnNormalization','ActualPrefixForward','Terminal76BoundaryAlgebra']:
    locations[name] = ref / (name + '.lean.txt')
locations['Terminal9FourNineSmallAlgebra'] = R / 'root_pending/checkpoint257/source/P196/W20ScalarT240/Terminal9FourNineSmallAlgebra.lean'
called_names = {
    'Terminal5ThreeNineSixthAlgebra': ['row6','row7','row8','row9'],
    'Terminal9FourElevenProfileAlgebra': ['ElevenResult'],
    'Terminal9FourElevenProfileActual': ['caps_phase9_5121411_selected_fifth_profile'],
    'MovingColumnDualTrap': ['moving_no_dual_trap'],
    'Spec': ['capsB','edgeB','scalarCarry','leftLow','cut','clock','advance','norm'],
    'OuterHead': ['HeadData','caps_head_data'],
    'ColumnNormalization': ['lowCarryAt','highCarryAt','highDigitAt','highDigitAt_eq'],
    'ActualPrefixForward': ['forwardPrefix','caps_forward_prefix'],
    'Terminal76BoundaryAlgebra': ['step'],
    'Terminal9FourNineSmallAlgebra': ['highTwo'],
}
whole, own, called, prints = [], [], [], []
for name, local in locations.items():
    text = local.read_text()
    role = 'primary' if name in primary else 'reference'
    path = ('source' if role == 'primary' else 'reference') + '/P196/W20ScalarT240/' + name + '.lean.txt'
    target = P / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text)
    ns, rows = parse(text, PREFIX + name, path, None if role == 'primary' else called_names[name])
    for row in rows:
        if name == 'Spec' and row['name'] == 'norm':
            index = row['full'].index('\n  |')
            row['type'], row['separator'], row['body'] = row['full'][:index], '\n  |', row['full'][index+4:]
            for field in ['full','type','body']:
                row[field+'_pin'] = pin(row[field])
    whole.append({'module': PREFIX+name,'namespace':ns,'role':role,'path':path,'pin':pin(text),
                  'source_text':text,'local_source':str(local),'imports':re.findall(r'^import (\S+)$',text,re.M)})
    (own if role == 'primary' else called).extend(rows)
    if role == 'primary':
        prints.extend({'module':PREFIX+name,'command':m.group(),'qualified_name':ns+'.'+m.group(1)}
                      for m in re.finditer(r'^#print axioms (\S+)$',text,re.M))
sm = {w['module']:w for w in whole}
texts = {w['module'].rsplit('.',1)[-1]:w['source_text'] for w in whole}
for w in whole:
    ck(w['module']+' whole source identity',pin((P/w['path']).read_bytes())==w['pin'])
for name, expected in primary.items():
    ck(name+' exact frozen source',sm[PREFIX+name]['pin']['git_blob']==expected)
    ck(name+' no proof holes or new axioms',re.search(r'\b(?:sorry|admit)\b|^\s*axiom\s',texts[name],re.M) is None)
    ck(name+' no external evaluator directives',re.search(r'\bnative_decide\b|^#(?:eval|reduce)',texts[name],re.M) is None)
    ck(name+' complete direct import sources',all(i in sm for i in sm[PREFIX+name]['imports']))
for row in own+called:
    text=sm[row['module']]['source_text']; sp=row['span']
    ck(row['source_scoped_id']+' exact character span',text[sp['char_start']:sp['char_end']]==row['full'])
    ck(row['source_scoped_id']+' exact byte span',text.encode()[sp['byte_start']:sp['byte_end']].decode()==row['full'])
    ck(row['source_scoped_id']+' exact type/body partition',row['type']+row['separator']+row['body']==row['full'])
    for field in ['full','type','body']:
        ck(row['source_scoped_id']+' '+field+' identity',pin(row[field])==row[field+'_pin'])
norm=next(x for x in called if x['module']==PREFIX+'Spec' and x['name']=='norm')
ck('Spec.norm equation-style signature excludes inner let binding',norm['type']=='def norm : List Nat → Nat → List Nat × Nat' and norm['separator']=='\n  |')

a=texts['Terminal5ThirteenMovingDualAlgebra']; s=texts['Terminal5ThirteenMovingDualActual']
ck('Finite image retains fifth set4/5/6/7/8/12/13','p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=12 ∨ p=13' in a)
ck('Finite image is exact same row9 with its own fifth','q=[5,12,14,11,q.getD 4 0] ∧ FifthChoices (q.getD 4 0)' in a)
ck('DualTuple contains exact row8 literal and two distinct zero cuts','row8 13 m a b c=[1,13,17,15,14,9] ∧ d.val=0 ∧ e.val=0' in a)
ck('After uses actual-derived ElevenResult as necessary premise','ElevenResult ((row9 13 m a b c d).getD 4 0) e.val →' in a)
ck('Residual conclusion retains m13 plus both actual carries','DualTuple m a b c d e ∨ (m.val=13 ∧ a.val=1 ∧ e.val=1)' in a)
ck('Four finite branches cover both13 and17',all('theorem '+n+' :' in a for n in ['image_13','image_17','after_13','after_17']))
counter=next(x for x in own if x['name']=='four_cuts_alone_counterexample')
ck('Earlier shortcut explicitly refuted by finite counterexample','¬ DualTuple 13 0 0 0 0 1' in counter['type'])
ck('Counterexample makes no caps witness claim','capsB' not in counter['type'])
ck('Actual theorem does not call rejected shortcut',s.count('four_cuts_alone_counterexample')==0)
public=next(x for x in own if x['name']=='caps_phase5_7103913_selected_sixth_carries')
ck('Actual width is six', '(hw : 6≤width)' in public['type'])
ck('Actual initial word is exact same phase5 row','(hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,13,m])' in public['type'])
ck('Only selected sixth13/17 is assumed','(hm : m=13 ∨ m=17)' in public['type'])
ck('No ElevenResult, DualTuple or future Selection caller premise',not any(k in public['type'] for k in ['ElevenResult','DualTuple','Selection']))
ck('Same caps/base in five prefix transports',s.count('caps_forward_prefix width rows hc base hb')==5)
for phase,k,r,bit,eq in [(5,6,6,'a','aa'),(6,6,6,'b','ba'),(7,6,6,'c','ca'),(8,6,5,'d','da'),(9,5,5,'e','ea')]:
    ck('Actual phase'+str(phase)+' exact crop',re.search(r'\b'+str(phase)+r' \(by decide\) '+str(k)+r' \(by decide\) \w+ '+str(r)+r' \(by decide\)',s) is not None)
    ck('Actual phase'+str(phase)+' independent actual inlet','obtain ⟨'+bit+','+eq+',' in s)
ck('Phase9 adapter consumes its exact actual image','image.2 (q9.trans image.1)' in s)
ck('Phase9 result uses the same cut5 witness e','rw [ea]\n    exact actual_profile' in s)
ck('Actual row8 literal comes from same q8','q8.trans literal8' in s)
ck('Actual source high cut6 derives from d','da.symm.trans hd' in s)
ck('Actual target high cut5 derives from e','ea.symm.trans he' in s)
ck('Actual low carry computed from full prefix and exact leftLow','unfold lowCarryAt\n      rw [actual8]\n      rcases hb with rfl | rfl | rfl <;> decide' in s)
ck('Actual previous digit uses index5 and actual high cut6','rw [value8,carry8] at h' in s and 'highDigitAt_eq (rows.getD (base+8) []) (scalarCarry (base+8)) 5' in s)
ck('Both actual edges use same rows and caps','actual_edge width rows hc (base+7)' in s and 'actual_edge width rows hc (base+8)' in s)
ck('Exact moving8 phase modes','clock (base+8-1)=0' in s and 'advance (base+8-1)≠1' in s and 'clock (base+8)=1' in s and 'advance (base+8)=1' in s)
ck('Moving target is phase9 at index6minus1','(scalarCarry ((base+8+1)%240)) (6-1)=0' in s)
ck('Moving trap receives actual Q7,Q8,Q9 in order','(rows.getD (base+7) []) (rows.getD (base+8) []) (rows.getD (base+9) [])' in s)
ck('Moving trap is called at positive index6 and exact width','edgeA edge8data clockA advanceA clockB advanceB 6 (by decide) hw' in s)
ck('All four trap fields are independently supplied','low8 carry8 targetCarry previous8' in s)
ck('Residual maps both carries back to same actual rows','aa.symm.trans residual.2.1,ea.symm.trans residual.2.2' in s)
ck('Corollary17 uses same theorem with explicit selected right case','17 (Or.inr rfl) hentry' in s)
ck('Corollary13 exposes both carries without exclusion','13 (Or.inl rfl) hentry).2' in s)
ck('No different-base row equality',not any(k in s for k in ['rows.getD (base+80)','rows.getD ((base+80)','rows.getD ((base + 80)']))
ck('Frozen generic trap source exact',sm[PREFIX+'MovingColumnDualTrap']['pin']['git_blob']=='fcb6b9c920b45743bea0b3894d4288acc1af2697')
ck('Corrected phase9 adapter source exact',sm[PREFIX+'Terminal9FourElevenProfileActual']['pin']['git_blob']=='d84a2e553ed928e8af234ea376c0d5e22522c10f')

observations=[]
for receipt in sorted((R/'root_pending/checkpoint262/native').glob('*/RECEIPT.json')):
    j=json.loads(receipt.read_text()); module=j.get('module')
    if module not in {PREFIX+n for n in primary}|{PREFIX+'MovingColumnDualTrap',PREFIX+'Terminal9FourElevenProfileActual',PREFIX+'Terminal9FourElevenProfileAlgebra'}:
        continue
    if j.get('source_git_blob')!=sm[module]['pin']['git_blob']:
        continue
    records={}
    for leaf in ['RECEIPT.json','SOURCE.lean.txt','STDOUT.txt','STDERR.txt']:
        src=receipt.parent/leaf
        if src.exists():
            dst=P/'native_observations'/receipt.parent.name/leaf
            dst.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(src,dst)
            records[leaf]={'path':str(dst.relative_to(P)),**pin(dst.read_bytes())}
    if j['status']=='PASS':
        out=(receipt.parent/'STDOUT.txt').read_text()
        ns=sm[module]['namespace']
        selectors=[ns+'.'+m.group(1) for m in re.finditer(r'^#print axioms (\S+)$',sm[module]['source_text'],re.M)]
        ck(module+' retained PASS exit0',j['exit_code']==0)
        ck(module+' retained exact audit count',j['axiom_prints']==len(selectors))
        ck(module+' retained selectors complete',all(k in out for k in selectors))
        ck(module+' retained audits exclude sorryAx','sorryAx' not in out)
        ck(module+' retained stdout digest',hashlib.sha256(out.encode()).hexdigest()==j['stdout_sha256'])
    observations.append({'module':module,'status':j['status'],'records':records,'ownership':'Root sole original; no reviewer invocation'})

api_pin=save('COMPLETE_API.json',{'schema':'P196_CP262_THIRTEEN_MOVING_DUAL_API_PEER_V1',
    'own_declarations':own,'called_declarations':called,'whole_sources':whole,'prints':prints,
    'counts':{'own':len(own),'called':len(called),'whole_sources':len(whole),'prints':len(prints)},
    'scope':'Exact new source and complete directly used contracts; not a transitive native restoration claim.'})
source_index=save('SOURCE_INDEX.json',{'schema':'P196_CP262_THIRTEEN_MOVING_DUAL_SOURCE_INDEX_V1','sources':[{k:v for k,v in w.items() if k!='source_text'} for w in whole]})
failed=[x for x in checks if not x['pass']]
comparison=save('COMPARISON.json',{'schema':'P196_CP262_THIRTEEN_MOVING_DUAL_PEER_COMPARISON_V1','checks':checks,'passed':len(checks)-len(failed),'failed':len(failed),
    'physical_evaluations':0,'finite_predicate_evaluations':0,'native_invocations':0})
prior_reviews={}
for label,src in [('FOURTH11',R/'semantic_pending/root_cp262_eleven_peer/packet/REVIEW.json'),('MOVING_DUAL',R/'semantic_pending/moving_column_dual_trap/packet/REVIEW.json')]:
    dest=P/'prior'/ (label+'_REVIEW.json');dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dest)
    prior_reviews[label]={'path':str(dest.relative_to(P)),**pin(dest.read_bytes())}
review=save('REVIEW.json',{'schema':'P196_CP262_THIRTEEN_MOVING_DUAL_PEER_V1','status':'CLOSED' if not failed else 'BLOCKED',
    'subjects':primary,'checks':{'passed':len(checks)-len(failed),'failed':failed},'api':api_pin,'source_index':source_index,'comparison':comparison,
    'findings':[],'reused_reviews':prior_reviews,
    'conclusions':[
        'The actual phase9 future gate supplies the missing condition; the rejected four-cut-only shortcut is not a premise.',
        'The exact Q8 prefix establishes low carry1 and previous reverse digit9. Independent actual suffix cuts establish highB6=0 and highC5=0.',
        'The two actual edges are Q7 to Q8 and Q8 to Q9. The moving destination cut is6-1, with the actual modulo240 target scalar.',
        'The generic dual trap ends at the same Q8 scalar exits, including width6 where the entry is already the exit.',
        'The residual statement forces selected m13 with both stated actual carries1; the m17 corollary is an exclusion, while m13 is not excluded.',
        'All public assumptions retain the same rows/caps/base and exact width6. No global construction or full-period word equality is claimed.'
    ],'native_observations':observations,'native_owner':'Root','reviewer_native_invocations':0,
    'qualification':'Independent source/math/API review plus retained Root receipt binding only; no physical/query/predicate/native replay.'})
for name in ['build_peer.py','binding_helpers.py']:
    shutil.copyfile(D/name,P/('CHECKER.py' if name=='build_peer.py' else name))
files={str(f.relative_to(P)):pin(f.read_bytes()) for f in sorted(P.rglob('*')) if f.is_file() and f.name not in ['INDEX.json','HANDOFF.json']}
index=save('INDEX.json',{'schema':'P196_CP262_THIRTEEN_MOVING_DUAL_PEER_INDEX_V1','files':files})
handoff=save('HANDOFF.json',{'schema':'P196_CP262_THIRTEEN_MOVING_DUAL_PEER_HANDOFF_V1','status':'CLOSED' if not failed else 'BLOCKED',
    'review':review,'api':api_pin,'index':index,'source_index':source_index,'subjects':primary,
    'checks':{'passed':len(checks)-len(failed),'failed':len(failed)},'files':len(files)+2,'native_owner':'Root','reviewer_native_invocations':0})
print(json.dumps({'review':review,'handoff':handoff,'index':index,'api':api_pin,'counts':{'own':len(own),'called':len(called),'whole':len(whole),'prints':len(prints)},'checks':len(checks),'failed':failed,'files':len(files)+2},ensure_ascii=False))
assert not failed
