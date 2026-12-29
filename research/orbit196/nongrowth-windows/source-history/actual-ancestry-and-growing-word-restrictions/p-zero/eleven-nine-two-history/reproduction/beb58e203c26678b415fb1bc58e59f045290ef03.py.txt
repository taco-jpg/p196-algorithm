#!/usr/bin/env python3
"""Capture complete immutable metadata and bounded physical identities; no proof or codec."""
from pathlib import Path
import hashlib,json,stat

ROOT=Path('/workspace/scratch/p196-manager365-native-recovery/orbit-eleven-nine-peer156')
AUTHOR=Path('/workspace/scratch/p196-manager365-native-recovery/recovered153-cap-eleven-nine-two/current-author')
def enc(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(x):
    b=x.encode() if isinstance(x,str) else x
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(name,text):
    p=ROOT/name
    if p.exists():assert p.read_text()==text,name
    else:p.write_text(text)
raw={'in:'+k:v for k,v in json.loads((AUTHOR/'complete-inputs.json').read_text())['inputs'].items()}
for k in ['intake','index','helpers','configuration','reproduction','publication-history']:
    raw['author:'+k]=(AUTHOR/(k+'.json')).read_text()
h=json.loads(raw['author:helpers'])
for k in h['outputs']:raw['out:'+k]=(AUTHOR/(k+'.lean' if k=='current_source' else k+'.json')).read_text()
assert pin(raw['author:intake'])=={'blob':'0af379d897b381e572f455319f353e23f2065b47','sha256':'389deac1bb04511385553d885b35b37c47ac8492d5e0ecb92887fcaf6d481f2a','bytes':32644}
assert pin(raw['author:index'])=={'blob':'32e217506f7830f1f3c2eb45885359a9954566fd','sha256':'3a41310dfa25e830ddd81c62e6999a156f9b41bcd1d49430fea686a7633f9885','bytes':24580}
assert pin(raw['author:helpers'])['blob']=='28955822946675d305a2f5aadf3eba430b2fcc50'
for k,p in h['inputs'].items():assert pin(raw['in:'+k])==p,k
for k,p in h['outputs'].items():assert pin(raw['out:'+k])==p,k
raw['parent:publication']=Path('/workspace/scratch/p196-manager365-native-recovery/orbit-correlated-ancestry-peer155/publication-completion.json').read_text()
assert pin(raw['parent:publication'])['blob']=='9a75eff193e383e70441a3d7965cc0215221ad0f'
g=json.loads(raw['in:native_gate']);cfg=json.loads(raw['author:configuration'])
files=[]
for module,label in [(cfg['module'],'current'),(cfg['parent_module'],'parent')]:
    suffix='/'+module.replace('.','/')
    source=[(p,v) for p,v in g['sources'].items() if p.endswith(suffix+'.lean')]
    objects=[(g['recovered_object_path'],g['object'])] if label=='current' else [(p,v) for p,v in g['parent_objects'].items() if p.endswith(suffix+'.olean')]
    assert len(source)==len(objects)==1
    for kind,rows in [('source',source),('object',objects)]:
        path,expected=rows[0];p=Path(path);s=p.lstat();actual=pin(p.read_bytes())
        assert actual==expected and not p.is_symlink() and s.st_nlink==1 and stat.S_IMODE(s.st_mode)==0o444
        files.append({'role':label+'_'+kind,'path':path,'expected':expected,'actual':actual,'mode':'0444','links':s.st_nlink,'symlink':p.is_symlink()})
physical={'schema':'Orbit.ElevenNinePeer.BoundedPhysicalReadback.v1','status':'PASS','files':files,'proof_invocations':0,'object_decodes':0,'object_encodings':0,'closed_parent_reproductions_repeated':0}
raw['physical_readback']=enc(physical);save('physical-readback.json',raw['physical_readback'])
prep={'schema':'Orbit.ElevenNinePeer.PreparationHistory.v1','status':'CURRENT_REVIEW_PREPARED','events':[{'kind':'READONLY_SCHEMA_INSPECTION','detail':'Read the exact current source, complete author builder, current driver, all five new selected interfaces and original strict failure. Bounded re-reads recovered text omitted by the tool-output display limit; no candidate or audit output was changed.'}],'reviewer_only_audit_failures':[],'candidate_findings':[],'candidate_changes':[],'closed_author_reproduction_reused':pin(raw['author:reproduction'])}
raw['reviewer_preparation']=enc(prep);save('reviewer-preparation.json',raw['reviewer_preparation'])
math=[
('nine_lower_zero_upper_one_cases','The quotient-one and residue-sum-nine equations force z=1 and a in {9,14}. The unused bound is retained under an alpha-renamed binder; source9 is not passed to inverse uniqueness.'),
('ElevenNineTwoNineFourth','The complete fourth alternatives retain e,v: v0/e0 gives3; v0/e1 gives4 or9; v1 gives8. No reverse-port alternative is dropped from the retained NoOverflow witness.'),
('ElevenNineTwoNongrowingCases','Both local source-nine branches remain. The second branch keeps its conditional fourth coefficient and is not claimed actual merely from its scalar relation.'),
('eleven_nine_two_nongrowing_cases','Emitted11 gives head5/next reverse1. The explicit emitted9 split gives source9/lower0 or14/lower1. Emitted2 then gives source11/reverse0 or10/reverse1, followed by the stated fourth equations on the same NoOverflow list.'),
('five_fourteen_ten_growing_upper','The growing tail fixes its next source at18. The public balance theorem with A9,B1,p1 fixes the following source and carry; the public output bound with A1 gives w<=11.'),
('five_fourteen_ten_forward_nongrowing','The public short-forward mode lemma excludes the growing arm whenever w>11 using the proved bound. All admissibility and four-column width guards remain.'),
('five_fourteen_ten_eighteen_nongrowing_impossible','The first three nongrowing outputs determine the lower/reverse states for the fourth output. The exact accepted output18/upper-one obstruction applies; no new enumeration or actual-membership assumption occurs.'),
('actual_five_fourteen_ten_eighteen_impossible','The actual four-column relation supplies the earlier canonical witness. Its growing mode is excluded by w18>11, and its nongrowing relation is impossible. Width>=5 is explicit and positivity is supplied by the accepted actual interface.'),
('ElevenNineTwoRefinedCases','Only the actual source14/v1 case is removed. The source14/v0 arm and every source9 fourth-coefficient alternative remain.'),
('ElevenNineTwoEarlierHistory','The complete supplied ElevenNineTwoPorts is its first conjunct; the appended SAME nongrowing step includes canonicality, width, every output column and the exact NoOverflow relation.'),
('actual_eleven_nine_two_history','The actual head11 forces nongrowth of the same previous row. Its local alternatives are refined by the actual [5,14,10,18] exclusion; hkeep preserves the consumed original port record exactly.'),
('eleven_nine_two_vone_source','The retained v=1 choice selects the exact existing [5,9,11,8] predecessor. The complete original step and all earlier parameter identities are preserved.'),
('CorrelatedBZeroNextAncestry','The old three nongrowing steps and final growing predecessor are byte-preserved, with only the final same-row port field strengthened to a history containing those ports.'),
('correlated_bzero_next_ancestry','Passes every original witness, width, map and inequality through unchanged, refining only the already supplied f,Q,e,v,n with its actual canonical row.'),
('correlated_bzero_next_preserve_history','Projects every old witness and takes the first field of the new history. This is the exact old CorrelatedBZeroAncestry record, not a weaker existence claim.'),
('correlated_bzero_next_original_earlier_source','The retained f occurs at t-15 and its same-width nongrowing predecessor at t-16. W+5=L and Q+1=W give K+6=L and K>=8; actual-width positivity gives strict earlier time without an added original age hypothesis.')]
scopes=[
'All sixteen current declarations and eleven endpoint contracts were read independently; inherited whole-proof authorities are reused.',
'Both source-nine cases and every fourth boundary are retained before the actual exclusion.',
'The only excluded actual family is [5,14,10,18] with its explicit width guard.',
'The v1 survivor is the SAME [5,9,11,8] canonical predecessor, not an exclusion.',
'All original terminal n implications and e,v identities remain inside ElevenNineTwoPorts.',
'The original ancestry projection retains every canonical witness, width, port, full map and strict inequality.',
'All128 prior rows and their source/object identities and197 current edges are fully bound to closed native receipts.',
'The actual parent Orbit2641 source/API peer is reused with its original publication history.',
'The original06b1 strict failure, rejected sorryAx outputs and exact four repair groups are preserved.',
'One public binder alpha name changed; all propositions remain, fifteen proof/definition bodies remain exact, and only actual-history preservation changes one proof body.',
'The current strict/replay/imported11 stages are reused as evidence; no proof is rerun.',
'The existing object packet is treated only as exact opaque ASCII; no encoding or decoding occurs.',
'The thirteen supplied forward packets validate only their explicit scalar equations and supply no orbit-membership claim.',
'The author75-check reproduction is reused, not invoked again; the independent current reviewer has a separate reproducible audit.',
'Canonical adoption, global decimal196, and complete b0 exclusion remain separate and unclaimed.',
'This review is additive CP156; all frozen CP155 artifacts and author labels remain unchanged.']
config={'schema':'Orbit.ElevenNinePeer.Configuration.v1','reviewer':'/root/orbit_route','author':'/root/cap_analysis','module':cfg['module'],'namespace':cfg['namespace'],'input_pins':{k:pin(v) for k,v in raw.items()},'mathematics':[{'name':n,'assessment':'PASS','disposition':d} for n,d in math],'scope':scopes}
save('complete-inputs.json',enc({'schema':'Orbit.ElevenNinePeer.CompleteInputCapture.v1','inputs':raw}));save('configuration.json',enc(config))
print(enc({'inputs':len(raw),'total_complete_text_bytes':sum(len(x.encode()) for x in raw.values()),'physical':pin(raw['physical_readback']),'preparation':pin(raw['reviewer_preparation']),'configuration':pin(enc(config)),'mathematics':len(math),'scope':len(scopes)}))
