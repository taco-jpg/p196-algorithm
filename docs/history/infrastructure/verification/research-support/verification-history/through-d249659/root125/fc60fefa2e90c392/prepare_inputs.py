from pathlib import Path
import hashlib,json
ROOT=Path('/workspace/library-files/p196-root122-recovery')
W=ROOT/'5659_chain_review'
def pin(body):
 b=body.encode();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def exact_text(path,wanted):
 s=path.read_text()
 if pin(s)['git_blob']!=wanted and s.endswith('\n') and pin(s[:-1])['git_blob']==wanted:
  s=s[:-1];path.write_text(s)
 assert pin(s)['git_blob']==wanted,(str(path),pin(s))
 return s
pins={'generic':'4d32e25293bb11497a9a0c14ec2ccdb68d2a8c73','genericAudit':'4f076542ca1d7528cff28292d154430bcd8b8fc7','bridge':'2f522a5f50cf2e0d1fef2f7d10a616955179ff09','bridgeAudit':'dcc3458954c64a08151efcac7bd8adf2ac259982','thin':'5a0d91fe183da7858cf4c8597cc4abb3593a7f32','thinAudit':'02bba206778540b9e6a3457b0155946597206fd0','plan':'a89da9c8d931047b755f663393374104d0fc0356'}
subjects={k:exact_text(W/'frozen'/(k+'.txt'),sha) for k,sha in pins.items()}
bp={'terminal1410':'e0baf7d3e083a40106f0df85d552041e0a7415f6','bound71110':'ea5116bce05e8de55a2bd9a911824434ce6aa79c','edge132':'553919bfb4938dc7aede341c9e761f5de374ae1c'}
bases={k:exact_text(W/'bases'/(k+'.json'),sha) for k,sha in bp.items()}
three=json.loads((ROOT/'inputs/three_four_ten.json').read_text());bound=json.loads((ROOT/'inputs/bound71110.json').read_text());terminal=json.loads((ROOT/'inputs/terminal1410.json').read_text())
suppliers={}
for x in (three,bound,terminal):
 for n,b in x['suppliers'].items():
  if n in suppliers:assert suppliers[n]==b,n
  suppliers[n]=b
for n,b in json.loads((W/'remote_suppliers.json').read_text()).items():
 if n in suppliers:assert suppliers[n]==b,n
 suppliers[n]=b
suppliers['P196.Direct196Overflow.BThreeFourTenSaturated']=three['source']
suppliers['P196.Direct196Overflow.BSevenElevenTenFourthBound']=bound['source']
packet=exact_text(W/'source_packet.json','6e679434bbdd06c70ac4cc9d42ec18c0174f72a3')
result={'schema':'p196.root-distinct5659-chain-peer-input.v1','subjects':subjects,'subject_pins':pins,'baseline_plans':bases,'baseline_pins':bp,'suppliers':suppliers,'source_packet':packet,'native_actions':0}
out=W/'inputs.json';out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'input':str(out),'pin':pin(out.read_text()),'suppliers':len(suppliers)}))
