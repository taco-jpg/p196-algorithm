from pathlib import Path
import hashlib,json,os,shutil
root=Path('/workspace/scratch/2fda1e9ac317/restored_after_native05/root_checkpoint34_working')
cat=json.loads((root/'PENDING_SYMBOLIC_SOURCES.json').read_bytes())
registry=json.loads((root/'ACCEPTED_PAIR_REGISTRY.json').read_bytes())
accepted={r['module']:r for r in registry['pairs']}
bindings=[]
def digest(b):return hashlib.sha256(b).hexdigest()
def copy_exact(src,dest):
 b=src.read_bytes()
 if dest.exists():
  assert dest.read_bytes()==b, str(dest)
 else:
  dest.parent.mkdir(parents=True,exist_ok=True)
  with dest.open('xb') as f:f.write(b)
 assert dest.read_bytes()==b
 dest.chmod(0o444)
 return b
for row in cat['sources']:
 rel=Path('sources')/Path(*row['module'].split('.')).with_suffix('.lean')
 dest=root/rel
 if dest.exists():b=dest.read_bytes()
 else:
  src=Path(row['local_path'])
  assert src.is_file() and not src.is_symlink(),str(src)
  b=copy_exact(src,dest)
 assert digest(b)==row['sha256'] and len(b)==row['bytes'],row['module']
 dest.chmod(0o444)
 bindings.append({'module':row['module'],'relative_path':str(rel),'sha256':digest(b),'bytes':len(b),'git_blob':row['blob'],'accepted':False})
old=root.parent/'root_hosted_continuation03'/'accepted'
new_pairs=[]
for group,stem in [('corridor','EightBulkThreeNinesFiveFive'),('splice','EightBulkFixedPeriodWidth')]:
 for src in sorted((old/group).rglob('*')):
  if src.is_file():
   assert not src.is_symlink(),str(src)
   copy_exact(src,root/'accepted'/('original03_'+group)/src.relative_to(old/group))
 module='P196.NeutralNineCap.'+stem
 source=root/'accepted'/('original03_'+group)/'payload/sources/P196/NeutralNineCap'/f'{stem}.lean'
 obj=root/'accepted'/('original03_'+group)/'payload/lib/P196/NeutralNineCap'/f'{stem}.olean'
 assert digest(source.read_bytes())==accepted[module]['source_sha256']
 assert digest(obj.read_bytes())==accepted[module]['object_sha256']
 new_pairs.append({'module':module,'source_sha256':digest(source.read_bytes()),'object_sha256':digest(obj.read_bytes())})
receipt={'schema':'p196.working34.local-data-copy.v1','status':'PASS_EXACT_CURRENT53_SOURCES_AND_ORIGINAL03_TWO_ACCEPTED_PAIRS','sources':bindings,'accepted_additions':new_pairs,'source_count':len(bindings),'endpoint_print_count':cat['printed_endpoint_count'],'proof_invocations':0,'accepted_proof_rebuilds':0,'original_receipt_reconstruction':False}
data=json.dumps(receipt,indent=2)+'\n'
path=root/'LOCAL_DATA_BINDINGS.json'
if path.exists():assert path.read_text()==data
else:path.write_text(data)
path.chmod(0o444)
print(json.dumps({'source_count':len(bindings),'prints':cat['printed_endpoint_count'],'accepted_additions':new_pairs,'receipt_sha256':digest(data.encode()),'receipt_bytes':len(data.encode()),'disk_free':shutil.disk_usage(root).free}))
