from pathlib import Path
import hashlib,json,re,difflib
BASE=Path('/workspace/scratch/ffba608bf883')
OUT=Path(__file__).resolve().parent
ACCEPTED=BASE/'provenance/accepted289_source_recovery/accepted_sources'
AUTHOR=BASE/'provenance/phase27_thirty_one_source_candidate/RootEightPhaseTwentyEightPrefix.lean'
def sha(b):return hashlib.sha256(b).hexdigest()
def dump(name,x):
 p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
 p.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
 return sha(p.read_bytes())
new=AUTHOR.read_bytes()
assert sha(new)=='759a5ca20e3e226b10616d7c46db760970e162356ad34a4083eaed89466cb002'
old=(OUT/'history/RootEightPhaseTwentyEightPrefix.727af.lean.txt').read_bytes()
assert sha(old)=='727afc9ae8003dbd9832fae50dab726cd80569ce39a9fb7eddef620d86247ea4'
before='  have hr1 : exitCarry E.reverse 1=0 := by'
after='  have hr1 : exitCarry E.reverse 1=1 := by'
s0=old.decode();s=new.decode()
assert s0.count(before)==1 and s0.replace(before,after)==s
assert s.replace(after,before)==s0
headers=lambda x:re.findall(r'^theorem\s+.*? := by',x,re.M|re.S)
assert len(headers(s))==4 and headers(s0)==headers(s)
for pattern in [r'^import .*$',r'^set_option .*$',r'^namespace .*$']:
 assert re.findall(pattern,s0,re.M)==re.findall(pattern,s,re.M)
assert not re.search(r'\b(sorry|admit|native_decide|by_contra|conv_lhs)\b',s)
source=OUT/'sources/RootEightPhaseTwentyEightPrefix.lean';source.parent.mkdir(exist_ok=True);source.write_bytes(new)
(OUT/'proof_only_delta.diff').write_text(''.join(difflib.unified_diff(s0.splitlines(True),s.splitlines(True),fromfile='original727af',tofile='successor759a')))
eps=['phase27_sixteen_prefix','phase28_fourteen_prefix','phase29_ten_prefix','phase30_two_prefix']
assert re.findall(r'^#print axioms\s+(\S+)',s,re.M)==eps
peer=Path('/tmp/p196_phase20_twenty_three_static_review_4313_2c9f/dependency_bindings.json')
assert sha(peer.read_bytes())=='e03071f8995300db8b823272fd5ef1ae15df9ce04099a0464ca2f0226def225d'
bindings=json.loads(peer.read_text())
needed=['P196.UniformCapGluing.Core','P196.N152CarrySeparation.NeutralRunInverse','P196.N152CarrySeparation.SevenFrameLiteralBridge','P196.N76LiteralBridge.Adapter','P196.N76WidthFourExclusion.WidthFourFrames']
apis=[]
for module in needed:
 rec=next(x for x in bindings['accepted_support_bindings'] if x['module']==module)
 p=ACCEPTED/Path(*module.split('.')).with_suffix('.lean');b=p.read_bytes()
 assert sha(b)==rec['source_sha256']
 dest=OUT/'accepted_api_sources'/Path(*module.split('.')).with_suffix('.lean.txt')
 dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(b)
 apis.append({'module':module,'source_sha256':sha(b),'source_bytes':len(b),'object_sha256':rec['object_sha256'],'object_bytes_opened':False,'snapshot':str(dest.relative_to(OUT))})
carry=ACCEPTED/'P196/N152CarrySeparation/CarrySeparation.lean'
cb=carry.read_bytes();assert sha(cb)=='082505ab8fd7e4448f4b6a89ea794b0f2b70c3897146b5b451d8eed0d3c06876'
dest=OUT/'accepted_api_sources/P196/N152CarrySeparation/CarrySeparation.lean.txt';dest.write_bytes(cb)
frames=(ACCEPTED/'P196/N76WidthFourExclusion/WidthFourFrames.lean').read_text()
frame_rows=re.findall(r'^  \{.*\}',frames.split('def frames : List Frame := [',1)[1].split('\n]',1)[0],re.M)
assert len(frame_rows)==76
selected=[]
for n,low,reverse,d,v in [(27,1,1,7,14),(28,0,1,5,10),(29,0,1,1,2),(30,1,0,2,4)]:
 row=frame_rows[n]
 fields=dict(re.findall(r'(\w+) := (\[[^\]]*\]|true|false|\d+)',row))
 assert fields['lowIn']==str(low)
 segment=s.split('theorem phase'+str(n)+'_',1)[1].split('\n\ndef ',1)[0].split('\n\ntheorem ',1)[0]
 assert '(tableFrame '+str(n)+').lowIn='+str(low) in segment
 assert 'leftFrame (tableFrame '+str(n)+') '+str(reverse)+' '+str(d)+' '+str(v) in segment
 selected.append({'phase':n,'exact_accepted_literal_row':row.strip(),'fields':fields,'leftFrame_override':{'highIn':reverse,'uniform_low_head':d,'uniform_high_right':d,'uniform_target_right':v}})
assert selected[0]['fields']['prefix0']=='true' and selected[0]['fields']['prefix1']=='false'
assert selected[1]['fields']['highLeft0']=='[7]' and selected[1]['fields']['highLeft1']=='[8]'
assert selected[2]['fields']['prefix0']=='false' and selected[2]['fields']['prefix1']=='true'
assert selected[3]['fields']['targetLeft']=='[6]' and selected[3]['fields']['targetRight']=='[]'
bh=dump('dependency_bindings.json',{'accepted_api_bindings':apis,'carry_definition_sha256':sha(cb),'accepted_literal_frames':selected,'accepted_binding_basis_sha256':sha(peer.read_bytes())})
vh=dump('validation.json',{'status':'PASS_SOURCE_DATA_ONLY','source_sha256':sha(new),'source_bytes':len(new),'original_sha256':sha(old),'exact_one_site_forward_inverse_delta':True,'four_public_headers_imports_options_other_bytes_unchanged':True,'dependency_bindings_sha256':bh,'endpoint_count':4,'compiler_calls':0,'checker_calls':0,'numeric_queries':0,'object_reads':0})
print(json.dumps({'validation_sha256':vh,'bindings_sha256':bh,'current_source_sha256':sha(new),'output':str(OUT)}))
