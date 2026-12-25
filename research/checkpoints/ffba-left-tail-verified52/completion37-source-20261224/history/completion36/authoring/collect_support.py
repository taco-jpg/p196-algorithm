from pathlib import Path
import hashlib,json
base=Path('/workspace/scratch/ffba608bf883');out=base/'provenance/completion36_assembly/draft'
groups=[
('provenance/completion35_phase8_nil_repair','lineage/actual35_repairs/phase8'),
('p196-runtime/root35/repair35_edges','lineage/actual35_repairs/edges/author'),
('p196-runtime/cap35/edges_static_review_c58ec224','lineage/actual35_repairs/edges/independent_review'),
('p196-runtime/cap35/opening_constructor_repair','lineage/actual35_repairs/opening/author'),
('p196-runtime/root35/opening35_repair_root_review','lineage/actual35_repairs/opening/independent_review'),
('p196-runtime/cap35/late_join_18ae_review','author_packets/late18_reviewed'),
('p196-runtime/cap35/b10_fourth_bounds_review_461b','author_packets/b10_fourth_reviewed'),
('p196-runtime/opening_phase4_d755_independent_review','author_packets/opening_phase4_reviewed'),
('provenance/phase6_thirteen_twelve_fourth_pullback_reviewed','author_packets/phase6_fourth_reviewed'),
('provenance/phase7_eleven_next_lower_tail_review','author_packets/eleven_lower_reviewed'),
('p196-runtime/cap35/eleven_twelve_exclusion_review_5ba90','author_packets/eleven_twelve_exclusion_reviewed'),
('p196-runtime/cap35/b12_unique_front_review_2bd23','author_packets/unique_b12_reviewed'),
('p196-runtime/root35/original35_receipts','lineage/original35/receipts')]
rows=[]
for src,dst in groups:
 root=base/src
 for p in sorted(root.rglob('*')):
  if not p.is_file() or '__pycache__' in p.parts:continue
  assert p.suffix not in ('.pyc','.olean','.o','.zip'),str(p)
  raw=p.read_bytes();raw.decode('utf-8')
  rel=p.relative_to(root).as_posix();q=out/dst/rel;q.parent.mkdir(parents=True,exist_ok=True)
  if q.exists():assert q.read_bytes()==raw,str(q)
  else:q.write_bytes(raw)
  rows.append({'origin_local_path':str(p),'path':dst+'/'+rel,'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)})
j=lambda a:json.dumps(a,ensure_ascii=False,indent=2)+'\n'
(out/'support_packet_bindings.json').write_text(j({'execution_context':'LOCAL_PYTHON_TEXT_COPY_AND_HASH_ONLY','files':rows,'remote_calls':0,'proof_calls':0,'accepted_object_reads':0}))
print(j({'copied_text_files':len(rows),'all_copy_readbacks_exact':True,'support_binding_sha256':hashlib.sha256((out/'support_packet_bindings.json').read_bytes()).hexdigest()}))
