from pathlib import Path
import hashlib,json
root=Path('/workspace/scratch/4b38b451f007/nonfull_b_thirteenth_controls_canonical_residue_v4_complete')
prefix='research/checkpoints/serotine13-nonfull-b-20261224/thirteenth_controls_canonical_residue_preparation_v4_complete'
(root/'README.md').write_text('''# Complete selective12/50 verification packet

This child repairs only the packet manifest from a7a947a0d0d0b704cf88d4387cb128a4aac98228. The original held source/controller review remains valid for its mathematical content. The first unactivated release failed a Python source preflight because three original nested pins.json files were omitted by a basename exclusion. That failure is preserved verbatim under ci/original_release_preflight_failure. No new Lean process ran.

The corrected held archive includes all114 hash-bound prepared inputs plus its root pins.json and MANIFEST.json:116 members. The only changed pin field is prepared_files, with exactly three added original historical pin identities. All111 previous prepared files, twelve candidate sources, fifty full-type public audits, runtime, helpers, and runner are byte-identical to the preceding held packet. A fresh extraction of this exact archive passed the actual source preflight with no external gate fallback and zero native processes.

All readable mathematical sources, original failure evidence, accepted Signature object, and independent proof/controller reviews remain in the parent ancestry. This archive is a complete independently materializable copy. Native scope remains twelve fresh modules and fifty public endpoints. The accepted Signature object is reused; its successful compilation, official replay, and full-type audit are never repeated. No P196 resolution or general branch exclusion is asserted.
''')
paths=[root/'README.md',root/'gate/pins.json']
paths += [root/'gate'/p for p in ['prior_restoration_failure/pins.json','prior_native_failure/pins.json','latest_partial_failure/pins.json']]
for base in [root/'ci',root/'preparation']:
 for f in sorted(base.rglob('*')):
  if not f.is_file() or '__pycache__' in f.parts:continue
  rel=f.relative_to(root).as_posix()
  if rel.startswith(('ci/materialized_packet/','ci/archive_preflight_work/','ci/archive_preflight/frozen_packet/','ci/source_reviews/')):continue
  if rel in ['ci/publication_input.json','ci/publication_readback.json']:continue
  paths.append(f)
rows=[]
for f in sorted(set(paths)):
 rel=f.relative_to(root).as_posix();d=f.read_bytes();binary=f.suffix in ['.gz','.zip','.olean']
 row={'path':prefix+'/'+rel,'relative_path':rel,'local':str(f),'bytes':len(d),'sha256':hashlib.sha256(d).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest(),'encoding':'base64' if binary else 'utf-8'}
 if not binary:row['content']=d.decode()
 rows.append(row)
v={'repository':'taco-jpg/p196-algorithm','parent_sha':'a7a947a0d0d0b704cf88d4387cb128a4aac98228','base_tree_sha':'ff78845d1e00cdb455997490961d299312c8571b','prefix':prefix,'message':'research: bind three omitted original pins and verify complete selective archive','files':rows}
(root/'ci/publication_input.json').write_text(json.dumps(v,ensure_ascii=False,separators=(',',':'))+'\n')
print(json.dumps({'files':len(rows),'input_characters':len((root/'ci/publication_input.json').read_text()),'root_review_files':[r['relative_path'] for r in rows if r['relative_path'].startswith('ci/root_')]}))
