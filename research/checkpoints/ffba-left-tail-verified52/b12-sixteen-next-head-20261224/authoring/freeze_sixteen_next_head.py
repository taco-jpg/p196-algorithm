from pathlib import Path
import hashlib, json, re, shutil

ROOT = Path(__file__).resolve().parent
FROZEN = Path('/workspace/scratch/ffba608bf883/provenance/completion36_assembly/frozen')
NAME = 'RootEightThirteenTwelveSixteenNextHead'
SOURCE = ROOT/(NAME+'.lean')
PACKET = ROOT/'b12_sixteen_next_head_candidate'
assert not PACKET.exists()
PACKET.mkdir()

def copy(source, relative):
    target = PACKET/relative
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

copy(SOURCE, NAME+'.lean')
copy(ROOT/'sixteen_next_head_helpers.lean.txt','authoring/sixteen_next_head_helpers.lean.txt')
copy(ROOT/'build_sixteen_next_head.py','authoring/build_sixteen_next_head.py')
copy(Path(__file__),'authoring/freeze_sixteen_next_head.py')
copy(ROOT/'RootEightThirteenTwelveLateHeadCorrelations.lean','support/RootEightThirteenTwelveLateHeadCorrelations.lean')
copy(ROOT/'RootEightThirteenTwelveLateReverseFronts.lean','support/RootEightThirteenTwelveLateReverseFronts.lean')
for n in ['RootEightPhaseSixThirteenTwelveFourthPullback','RootEightNeutralSixteenEarlierFront','RootEightPhaseSevenTwelveOneEdges']:
    copy(FROZEN/'source_text/P196/UniformCapLeftTailDynamics'/(n+'.lean.txt'),'support/'+n+'.lean')
copy(ROOT.parent/'accepted501-preparation/frozen/accepted501_core.json','accepted501_core.json')
copy(ROOT/'b12_sixteen_next_head_freeze_history/failure.json','authoring/freeze_history.json')

text = SOURCE.read_text()
parent = (ROOT/'RootEightThirteenTwelveLateHeadCorrelations.lean').read_text()
opening = (PACKET/'support/RootEightPhaseSixThirteenTwelveFourthPullback.lean').read_text()
assert digest(text.encode()) == '1769c2e3783fce1548a9fc9ee5f508b5d3aa391b16932cb2ccc4630ad7b56f3f'
assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',text)
endpoint_names = ['sixteen_phase8_next_rows','returning_phase10_twelve_one_sixteen_next_head']
headers = []
for name in endpoint_names:
    m = re.search(r'^theorem '+name+r'\b.*? := by',text,re.M|re.S)
    assert m
    namespace = 'UniformCapLeftTailDynamics.'+('ThirteenTwelveSixteenNextHead.' if name == endpoint_names[0] else '')
    headers.append({'name':namespace+name,'statement':m[0][:-len(' := by')],
                    'statement_sha256':digest(m[0][:-len(' := by')].encode())})
old_header = re.search(r'^theorem returning_phase10_twelve_one_late_head_correlations\b.*? := by',parent,re.M|re.S)[0][:-len(' := by')]
normalized = headers[1]['statement'].replace('returning_phase10_twelve_one_sixteen_next_head','returning_phase10_twelve_one_late_head_correlations',1)
assert normalized.startswith(old_header+' ∧')
old_ctor = re.search(r'  exact ⟨(hold,h8,h9,.*?)⟩\n\n#print',parent,re.S)[1]
new_ctor = re.search(r'  exact ⟨(hold,h8,h9,.*?)⟩\n\n#print',text,re.S)[1]
assert new_ctor == old_ctor+',hsixteen'
assert len([x.strip() for x in old_ctor.replace('\n','').split(',')]) == 70
old_pattern = re.search(r'  obtain ⟨(oU,oa,oA,.*?)⟩ := hopenCopy',opening,re.S)[1]
new_pattern = re.search(r'  obtain ⟨(oU,oa,oA,.*?)⟩ := hopen',text,re.S)[1]
assert old_pattern == new_pattern
(PACKET/'endpoint_statements.json').write_text(json.dumps(headers,indent=2)+'\n')
report = {
 'schema':'p196-b12-sixteen-next-head-author-source-report/v1',
 'status':'COMPLETE_LEAN_SOURCE_NATIVE_AND_INDEPENDENT_REVIEW_PENDING',
 'module':'P196.UniformCapLeftTailDynamics.'+NAME,
 'source_sha256':digest(text.encode()),'source_utf8_bytes':len(text.encode()),
 'public_endpoints':[h['name'] for h in headers],
 'parent_header_literal_prefix_preserved':True,'parent_constructor_fields':70,'new_constructor_fields':71,
 'original_opening_destructure_identical':True,
 'source_specification':{
  'same_original_family':'ReturningLeftCap 0 Q with original R,z,V,B and PhaseTenTwelveOneTwoFourTrace',
  'arm':'The uniquely identified Q7 is8::13::12::F; F.head16 is conditional, never assumed globally.',
  'actual_nonempty_tail':'The existing complete phase6 residual theorem supplies F.tail nonempty and reverse-inlet0 exit0 on the identical F.',
  'late_words':'E=aligned F1 0++8 and phase8Residual E0 6=D++16, with actual D.tail reverse-inlet1 exit1.',
  'new_correlated_rows':['2,0,5,0,9','2,1,6,0,10','3,0,7,0,11','3,1,8,0,12','6,1,14,1,9','7,0,15,1,10','7,1,16,1,11','8,0,17,1,12','8,1,18,1,13'],
  'row_columns':['F.tail.head','F.tail.tail.reverse0 exit','E.tail.head','E.tail.reverse0 exit','D.tail.head'],
  'extra_actual_carry':'D.tail.head9 forces D.tail.tail.reverse1 exit1.',
  'next_head_domain':[2,3,6,7,8]},
 'proof_argument':[
  'Write F=16::H. Its actual H.reverse0 exit0 gives E=13::G with G=aligned H1 0++8.',
  'The whole phase8 cons equation gives D=10::L and phase8Residual G1 13=L++16. Exact lengths retain L nonempty.',
  'Write H=h::M and G=g::K. Set c=exitCarry M.reverse0 and q=exitCarry K.reverse0. Actual H exit0 gives h+c<10, g=(h+1)%10+h+c and k=(g+q)/10.',
  'The identical L head j is(g+1)%10+(13+k)%10. Its actual reverse1 exit1 gives j>=9, retaining a further carry1 when j=9.',
  'Case splitting the bounded h and carry c inside Lean gives the nine displayed correlated rows. No external numeric query was used.'
 ],
 'not_claimed':['No whole F16 exclusion.','No complete cap witness, First228 witness, original196 bridge or P196 decision.','Source review and kernel acceptance are not yet claimed.'],
 'outside_completion36':True,
 'actions':{'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'accepted_replays':0,'archive_reads':0,'intake_calls':0}
}
(PACKET/'author_report.json').write_text(json.dumps(report,indent=2)+'\n')
files=[]
for p in sorted(PACKET.rglob('*')):
    if p.is_file():
        raw=p.read_bytes();raw.decode('utf-8')
        files.append({'path':str(p.relative_to(PACKET)),'bytes':len(raw),'sha256':digest(raw),
          'git_blob_sha':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()})
manifest={'schema':'p196-b12-sixteen-next-head-source-packet/v1','status':report['status'],
          'files':files,'listed_files_excluding_manifest':len(files),'native_proof_calls':0}
(PACKET/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'packet':str(PACKET),'files':len(files)+1,'manifest_sha256':digest((PACKET/'manifest.json').read_bytes()),
                  'source_sha256':report['source_sha256'],'parent_fields':70,'new_fields':71,'public_endpoints':2},indent=2))
