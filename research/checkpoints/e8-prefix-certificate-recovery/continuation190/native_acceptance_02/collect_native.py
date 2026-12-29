from pathlib import Path
import hashlib,json
r=Path('/tmp/p196-root190-native')
rows=[('EightBulkTwelveNineForwardRefinement','v07'),('EightBulkTwelveNineInletRefinement','v08'),('EightBulkTwelveNineExclusion','v08'),('EightBulkLateTwentyFiveBoundary','v09'),('EightBulkTwelveEightForwardRefinement','v09'),('EightBulkTwelveEightExclusion','v09'),('EightBulkTwelveCornerSeventhElevenExclusion','v10')]
def pin(b):return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
files=[];objects=[];accepted=[]
def add(p):
 b=p.read_bytes();files.append({'relative':p.relative_to(r).as_posix(),'body':b.decode(),**pin(b)})
for name,attempt in rows:
 d=r/'evidence'/name;result=json.loads((d/attempt/'RESULT.json').read_text());assert result['status']=='PASS_STRICT_REPLAY_IMPORTED_AXIOMS';accepted.append(result)
 for f in sorted(d.rglob('*')):
  if f.is_file():add(f)
 src=r/'sources/P196/NeutralNineCap'/f'{name}.lean';add(src);assert files[-1]['sha256']==result['source']['sha256']
 for f in sorted((r/'source_history'/name).glob('*')):
  if f.is_file():add(f)
 obj=Path(result['object']['path']);b=obj.read_bytes();p=pin(b);assert p['sha256']==result['object']['sha256'];objects.append({'relative':obj.relative_to(r).as_posix(),**p})
for n in ['FIVE_PLAN04.json','FIVE_PLAN05.json','FORWARD_SOURCE03_REPAIR.json','INLET_SOURCE03_REPAIR.json','EXTRA_PLAN01.json','ELEVEN_PLAN01.json','run_new_extra.py']:
 add(r/n)
print(json.dumps({'files':files,'objects':objects,'accepted':accepted}))
