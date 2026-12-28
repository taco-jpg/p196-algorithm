from pathlib import Path
import hashlib, json, re

r=Path(__file__).resolve().parent
p=Path('/home/agent/uniform-upper-ten-lower-return-interior-0001')
m='UpperTenLowerNineSuccessor'

def fp(path):
    path=Path(path);n=path.stat().st_size;sha=hashlib.sha256();git=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1048576),b''):
            sha.update(block);git.update(block)
    return {'bytes':n,'sha256':sha.hexdigest(),'git_blob_sha1':git.hexdigest(),'mode':'100644'}

def save(name,value):
    (r/name).write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')

def split(h):
    depth=0
    for k,c in enumerate(h):
        depth+=(c=='(')-(c==')')
        if c==':' and depth==0:return h[:k],h[k+1:].strip()
    raise ValueError('Missing type delimiter')

assert not (r/'DRAFT_FREEZE.json').exists()
s=(r/(m+'.lean')).read_text();a=(r/(m+'Audit.lean')).read_text()
oldname='same_u26_nine_one_fourteen_upper_ten_lower_return_interior'
name='same_u26_nine_one_fourteen_upper_ten_lower_nine_successor'
prior=json.loads((p/'PUBLIC_INTERFACES.json').read_text())[oldname]
types=json.loads((r/'PUBLIC_INTERFACES.json').read_text());current=types[name]
checks=[]
def ck(n,c):checks.append({'name':n,'passed':bool(c)})
oldPre,oldCon=split(prior['header']);newPre,newCon=split(current['header'])
oldLiteralPre,oldLiteralCon=split(prior['literal_audit_header']);newLiteralPre,newLiteralCon=split(current['literal_audit_header'])
added=(r/'ADDED_CONCLUSION.lean.txt').read_text().strip()
ck('same51_names',len(current['argument_names'])==51 and current['argument_names']==prior['argument_names'])
ck('same51_telescope',newPre.replace(name,oldname,1)==oldPre)
ck('same51_literal_telescope',newLiteralPre.replace(name,oldname,1)==oldLiteralPre)
ck('whole_parent_conclusion',newCon=='('+oldCon+') ∧\n    '+added)
ck('whole_parent_literal_conclusion',newLiteralCon.startswith('('+oldLiteralCon+') ∧\n    '))
ck('single_parent_import',re.findall(r'^import (.+)$',s,re.M)==['UpperTenLowerReturnInterior'])
ck('two_publics',list(types)==['same_lower_nine_low_zero_successor',name])
ck('generic_twenty_arguments',len(types['same_lower_nine_low_zero_successor']['argument_names'])==20)
ck('same_parent_application',s.count(oldname+' '+' '.join(prior['argument_names']))==1)
ck('new_width_only_in_conclusion','38 < V' not in newPre and '38 < V' in added)
ck('lower36_guard_only_in_conclusion','LowerMismatch A V 36' not in newPre and 'LowerMismatch A V 36 →' in added)
ck('new_native_processes_zero',not (r/(m+'.olean')).exists() and not (r/'LEAN_VERIFICATION.json').exists())
ck('no_sorry_admit_axiom',re.search(r'\b(?:sorry|admit|axiom)\b',s) is None)
for n,t in types.items():
    ck('source_type.'+n,s.count(t['header']+' := by')==1)
    ck('compact_audit.'+n,('example'+t['header'][len('theorem '+n):]+' :=') in a)
    ck('literal_audit.'+n,('example'+t['literal_audit_header'][len('theorem '+n):]+' :=') in a)
    ck('full_applications.'+n,a.count(n+' '+' '.join(t['argument_names']))==2)
    ck('axiom_query.'+n,a.count('#print axioms '+n+'\n')==1)
    ck('expanded.'+n,re.search(r'\b(?:Matched|LowerMismatch|UpperMismatch|FourteenNextValues|FourteenAncestorRows|FourteenFilteredRows|FourteenWrapRows|HighExitBad|UpperFiveRows|UpperFiveHighProfiles|EightMatchedPorts|UpperTenNextValues|ElevenZeroProfiles)\b',t['literal_audit_header']) is None)
fragment=(r/'reference/FROZEN_FOLLOWING_LOWER_DRAFT.lean.txt').read_text()
ck('exact_three_private_fragment_transfer',(r/'FOLLOWING_SCALARS.lean.txt').read_text()==fragment[fragment.index('private theorem ten_eleven_next_zero_ports'):])
ck('private_fragment_in_source',(r/'FOLLOWING_SCALARS.lean.txt').read_text() in s)
ck('same_future_classifier_reuse','two_nongrowth_profile_adjacent' in s and '¬ Compatible 11 8' in s and '¬ Compatible 11 7' in s)
ck('clear_parent_before_local_omega','clear previous current currentPort' in s)
ck('actual_zero_contradiction','exact False.elim (notZero' in s)
ck('generic_boundary_retained','i + 1 = V ∧ P (i + 1) = 10 ∧ U (i + 1) = 0' in s)
ck('generic_same_ancestor_api','same_lower_ancestor_phase_step A P V i' in s)
ck('matched_width_api','matched_terminal_room A V (i + 1)' in s)
parent_record=json.loads((p/'LEAN_VERIFICATION.json').read_text())
ck('parent_threepass',parent_record['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
ck('parent_whole_readback',json.loads((p/'PUBLICATION.json').read_text())['all_whole_bodies_and_raw_delta'])
deps=json.loads((p/'INPUT_OBJECT_BINDINGS.json').read_text());deps[str(p/'UpperTenLowerReturnInterior.olean')]=parent_record['object']['sha256']
ck('dependency_count',len(deps)==59)
for path,digest in deps.items():ck('dependency.'+path,fp(path)['sha256']==digest)
save('INPUT_OBJECT_BINDINGS.json',deps)
report={'schema':1,'status':'PASS_SOURCE_TEXT_AND_SAVED_CUSTODY_ONLY' if all(c['passed'] for c in checks) else 'FAIL','checks':checks,'passed':sum(c['passed'] for c in checks),'failed':sum(not c['passed'] for c in checks),'source':fp(r/(m+'.lean')),'audit':fp(r/(m+'Audit.lean')),'native_processes':0,'proof_acceptance':False,'qualification':'This preparation checks exact types, source transfers and existing object identities. It does not check the new Lean proof.'}
save('PREPARED_STRUCTURE_REPORT.json',report)
paths=[m+'.lean',m+'Audit.lean','SOURCE_PREFIX.lean.txt','FOLLOWING_SCALARS.lean.txt','LOWER_NINE_SCALARS.lean.txt','GENERIC.lean.txt','ACTUAL_PROOF.lean.txt','ADDED_CONCLUSION.lean.txt','PUBLIC_INTERFACES.json','LITERAL_TYPE_EXPANSION.json','PARENT_CONCLUSION_PRESERVATION.json','INPUT_OBJECT_BINDINGS.json','prepare_source.py','freeze_preparation.py','PREPARED_STRUCTURE_REPORT.json','reference/FROZEN_FOLLOWING_LOWER_DRAFT.lean.txt']
save('DRAFT_FREEZE.json',{'schema':1,'status':'FROZEN_SOURCE_PREPARATION_UNCOMPILED','files':{n:fp(r/n) for n in paths},'parent_publication':json.loads((p/'PUBLICATION.json').read_text()),'public_argument_counts':[20,51],'native_launches':0,'current_proof_acceptance':False,'scope':'Same actual51 UpperTen following-lower branch. Generic Pi9/low-next0/LowerMismatch retains its terminal case. The actual-history join is intended to exclude that terminal zero, derive38<V and classify its matched-base1..8 or lower-nine/eighteen successor. Entire checked parent conclusion retained. No original17 wrapper work.'})
(r/'README_PREPARATION.md').write_text('# Following lower-nine successor preparation\n\nThis exact source and fully expanded literal audit are uncompiled. The data-only preparation report is not proof acceptance. The same 51 inputs and full checked LowerReturnInterior conclusion are retained. Its generic P=9 lower-mismatch step retains a terminal U-next=0 alternative; the actual-history proof is intended to exclude that alternative using the same future Compatible relation. No native process, original acquisition or wrapper construction occurs here.\n')
print(json.dumps({'status':report['status'],'passed':report['passed'],'failed':report['failed'],'source':report['source'],'audit':report['audit'],'native_processes':0}))
