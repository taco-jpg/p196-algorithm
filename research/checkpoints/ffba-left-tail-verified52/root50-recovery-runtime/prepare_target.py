from pathlib import Path
import hashlib,json,re,sys
base=Path('/workspace/library-files/.p196-ffba-runtime39-private')
cfg=json.loads(Path(sys.argv[1]).read_text())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
template=base/'root50/build_phase31_ten_preimage_b1d50.py'
assert sha(template)=='6bdb00a62b56b4ead7023a68d260236512eb0cc73783910ed13d853985d3d5a5'
n=cfg['accepted_count']; accepted=base/cfg['accepted_folder']
for fn,h in cfg['accepted_pins'].items():assert sha(accepted/fn)==h
assert sha(base/cfg['source'])==cfg['source_sha256']
assert sha(base/cfg['peer'])==cfg['peer_sha256']
s=template.read_text()
pairs=[
 ("accepted=base/'accepted549_original_annex'",'accepted=base/'+repr(cfg['accepted_folder'])),
 ("work=base/'phase31_ten_preimage_b1d50'",'work=base/'+repr(cfg['work'])),
 ("source=base/'root49/preimage_repair/RootEightPhaseThirtyOneTenPreimage.lean'",'source=base/'+repr(cfg['source'])),
 ("module='P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneTenPreimage'",'module='+repr(cfg['module'])),
 ('b1d679fbd5a55330513fe015f527064e7fb9637c2eb3cbb085079fbaf0aebb62',cfg['source_sha256']),
 ("base/'root49/preimage_repair/review.json'",'base/'+repr(cfg['peer'])),
 ('1649c8efcb34bc10f79f042d92876aa7d04d2b89acd58fa3d53d723ace0d8fa9',cfg['peer_sha256']),
 ('core549',f'core{n}'),('accepted549_origins',f'accepted{n}_origins'),
 ('==549',f'=={n}'),("'count':549",f"'count':{n}"),
 ('f1bae2dd79712b6414865064ef3a74d7c3b75026caf285acc82b0ad11da8f728',cfg['accepted_pins'][f'core{n}.json']),
 ('1e7fbedf7865d4ddd83aea9e7d55163f9352784d7c925cdda36f701405e4b6f5',cfg['accepted_pins'][f'accepted{n}_origins.json']),
 ('8e08171c065d1558dc5743530dd5ff42041a02f4cc9bb8895562a6b319525c05',cfg['accepted_pins']['review.json']),
 ("'cpu_slot':7",f"'cpu_slot':{cfg['cpu']}"),
 ('assert 7 in os.sched_getaffinity(0)',f"assert {cfg['cpu']} in os.sched_getaffinity(0)"),
 ("P196_BUILD_CPU_SLOT']='7'",f"P196_BUILD_CPU_SLOT']='{cfg['cpu']}'"),
 ('p196_phase31_ten_preimage_b1d50_original_builder','p196_'+cfg['work']+'_original_builder'),
 ('AND_THREE_IN_MODULE_AXIOM_AUDITS',f"AND_{len(cfg['endpoints'])}_IN_MODULE_AXIOM_AUDITS")]
for old,new in pairs:
 assert old in s,old
 s=s.replace(old,new)
s=re.sub(r"^assert sha\(base/'root49/preimage_repair/repair.json'\).*\n",'',s,flags=re.M)
s,count=re.subn(r"assert rec\['axiom_audit_passed'\] and set\(rec\['axioms'\]\)==\{.*?\}",
 "assert rec['axiom_audit_passed'] and set(rec['axioms'])=="+repr(set(cfg['endpoints'])),s,flags=re.S)
assert count==1
p=base/cfg['wrapper'];assert not p.exists();p.write_text(s)
print(json.dumps({'wrapper':str(p),'wrapper_sha256':sha(p),'module':cfg['module'],'accepted_context':n,'cpu':cfg['cpu']}))
