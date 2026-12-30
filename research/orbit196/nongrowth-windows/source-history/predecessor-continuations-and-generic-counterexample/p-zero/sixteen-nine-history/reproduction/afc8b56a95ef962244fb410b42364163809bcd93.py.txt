from pathlib import Path
import hashlib,json
ROOT=Path('/dev/shm/p196_2fda_native149/orbit-sixteen-nine-peer159')
AUTHOR=Path('/workspace/scratch/p196-manager365-native-recovery/recovered158-cap-sixteen-nine/author-current001')
def T(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def H(s):
 b=s.encode() if isinstance(s,str) else s
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def save(n,o):
 with (ROOT/n).open('x') as f:f.write(T(o))
a=json.loads((ROOT/'review-assessments.json').read_text());save('reading-correction.json',a['reading_correction'])
h=json.loads((AUTHOR/'helpers.json').read_text());m=json.loads((AUTHOR/'input-map.json').read_text())['inputs'];inputs={}
for r,p in h['configuration']['input_pins'].items():
 assert m[r]['pin']==p and H(Path(m[r]['path']).read_bytes())==p
 inputs['in/'+r]=m[r]
for role,n in [('intake','final-intake.json'),('index','final-index.json'),('helpers','helpers.json'),('reproduction','reproduction.json')]:
 p=AUTHOR/n;inputs['author/'+role]={'path':str(p),'pin':H(p.read_bytes())}
for n,pin in h['expected']['outputs'].items():
 if n=='complete-metadata-directions.json':continue
 p=AUTHOR/'outputs'/n;assert H(p.read_bytes())==pin;inputs['out/'+n]={'path':str(p),'pin':pin}
p=AUTHOR/'metadata-transport.json';inputs['metadata/transport']={'path':str(p),'pin':H(p.read_bytes())}
for part in json.loads(p.read_text())['parts']:
 q=AUTHOR/'metadata-parts'/f"part{part['index']}.txt";assert H(q.read_bytes())==part['pin'];inputs['metadata/part'+str(part['index'])]={'path':str(q),'pin':part['pin']}
peers={'author-reproduction-receipt':'author-reproduction002/receipt.json','author-reproduction-report':'author-reproduction002/reproduction.json','author-output-comparisons':'author-reproduction002/whole-output-comparisons.json','reproduction-failure001':'author-reproduction/process-exit.json','reproduction-recovery':'reproduction-recovery.json','reproduction-script001':'author-reproduce-once.mjs','reproduction-script002':'author-reproduce002.mjs','reproduction-wrapper-boundary':'reproduction-wrapper-boundary.json','reading-correction':'reading-correction.json','relocation':'relocation.json','ENOSPC-partial-verifier':'verifier-ENOSPC-partial.py'}
for role,n in peers.items():
 p=ROOT/n;inputs['peer/'+role]={'path':str(p),'pin':H(p.read_bytes())}
cfg={'schema':'Orbit.SixteenNine159.CompleteIndependentConfiguration.v1','reviewer':'/root/orbit_route','module':'P196.Actual196TwoFourteenPZeroAOneSixteenNine','namespace':'Actual196TwoFourteenPZeroAOne','current_source':{'blob':'65c3d7615dedfb7991dc81243d532c365075999b','sha256':'974d632e4a2e807c14c48062cd4d7e7316755e0b22d6d97564bc3290b3c25c62','bytes':20946},'compiler_sha256':'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023','checker_sha256':'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9','checker_revision':'e11f65c651edd58d68ba260015d2bfde5102cd7f','math':a['math'],'scope':a['scope'],'input_pins':{r:x['pin'] for r,x in inputs.items()},'verifier_corrections':[]}
save('configuration001.json',cfg);save('input-map001.json',{'schema':'Orbit.SixteenNine159.ExactInputMap.v1','inputs':inputs})
print(json.dumps({'inputs':len(inputs),'math':len(a['math']),'scope':len(a['scope']),'configuration':H(T(cfg))}))
