from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
OLD=ROOT.parent/'after_four_center_gap_r1'
CORE=ROOT.parent/'after_four_center_core'
MOD='P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFourCenterGap'
NAME='same_rows_first_four_center_gap'
CMOD='P196.Direct196Nongrowth.ElevenSixFourteenAfterFourCenterCore'
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def dump(n,v):(ROOT/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
original=(OLD/'ElevenSixFourteenAfterFirstFourCenterGap.lean.txt').read_text()
meta=json.loads((OLD/'ENDPOINTS.json').read_text())
assert pin(original)==meta['source']
start=original.split('private theorem even_width_outgoing_impossible',1)[0]
start=start.replace('import P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour\n','import P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour\nimport '+CMOD+'\n',1)
decl=original.split('theorem '+NAME+'\n',1)[1].split(' := by\n',1)[0]
body='''  have hParent := same_rows_after_first_four_with_ordinary_cover a e u A E L i k
    ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hroom hstate hFour
    hNextRoom hNextQ
  refine ⟨hParent,?_⟩
  exact ElevenSixFourteenAfterFourCenterCore.exact_after_four_profiles_force_center_gap
    e u A E L (i+1) he hAE hEL heg heu hU0 hParent.1.2.2.2.1
    hParent.2.1 hParent.2.2.1 hhalf
'''
source=start+'theorem '+NAME+'\n'+decl+' := by\n'+body+'\n#print axioms '+NAME+'\n\nend '+MOD+'\n'
audit=(OLD/'ImportedAudit.lean.txt').read_text()
meta['source']=pin(source);meta['imports']+= [CMOD]
meta['status']='R2_THIN_CONSUMER_OF_STANDALONE_CENTER_CORE_NATIVE_PENDING'
(ROOT/'ElevenSixFourteenAfterFirstFourCenterGap.lean.txt').write_text(source)
(ROOT/'ImportedAudit.lean.txt').write_text(audit)
dump('ENDPOINTS.json',meta)
dump('REFACTOR.json',{'old_source':pin(original),'new_source':pin(source),'audit':pin(audit),
 'public_statement_unchanged':source.split('theorem '+NAME+'\n',1)[1].split(' := by\n',1)[0]==decl,
 'full_audit_unchanged':True,'core':json.loads((CORE/'ENDPOINTS.json').read_text()),
 'all_original_parent_fields_retained':True,'private_proofs_removed':3,'no_new_public_premise':True,
 'scope':'Reuse the standalone exact profile center theorem on the same e/u and widths. Both profile definitions are byte-identical across modules and definitionally equal.'})
files=[]
for p in sorted(ROOT.rglob('*')):
 if p.is_file() and p.name!='SOURCE_PACKET.json':
  s=p.read_text();files.append({'path':p.relative_to(ROOT).as_posix(),'content':s,**pin(s)})
dump('SOURCE_PACKET.json',{'schema':'p196-r91-after-first-four-center-gap-r2-v1',
 'status':'SOURCE_COMPLETE_NATIVE_PENDING','module':MOD,'source':pin(source),'audit':pin(audit),'files':files,'full_public_types':1})
print(json.dumps({'source':pin(source),'audit':pin(audit),'packet':pin((ROOT/'SOURCE_PACKET.json').read_text())},indent=2))
