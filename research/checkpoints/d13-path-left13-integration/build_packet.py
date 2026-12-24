#!/usr/bin/env python3
"""Freeze the completed source/evidence publication; no compiler or solver call."""
from pathlib import Path
import hashlib,json,shutil

ROOT=Path(__file__).resolve().parents[4]
INTEGRATION=ROOT/'spatial_left/path_left13/integration'
OUT=Path(__file__).resolve().parent/'packet'
PREFIX='research/checkpoints/d13-path-left13-integration'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())

def main():
    cfg=read(INTEGRATION/'config.json')
    for p,h in cfg['source_pins'].items():assert sha(p)==h
    handoff=read(INTEGRATION/'HANDOFF.json')
    assert handoff['cursor_sha256']=='73d8aa81509e0d1d5331ac24c8cd5e5431bdae537cf623d2c91318a710b02fa4'
    assert handoff['first_actual1000_comparison_passed'] is True
    assert sha(cfg['parent'])==cfg['parent_sha256']
    selected={Path(p) for p in cfg['source_pins']}
    for name in ['config.json','GENERATED.json','model_manifest.json','APPROVAL.json','HANDOFF.json','README.md']:
        selected.add(INTEGRATION/name)
    selected.update(ROOT/('spatial_left/source_reviews/'+n)for n in
        ['PATH_PROPAGATION_CORE_REVIEW.json','PATH_CONTROLLER_REVIEW.json'])
    for name in ['mapping.json','pins.json','mapping_audit.json','independent_mapping_review.json']:
        selected.add(ROOT/'spatial_left/even_row_diagnostic'/name)
    for name in ['manifest.json','README.md','verify_foundation.py']:
        selected.add(ROOT/'spatial_left/path_left13/lean_foundation'/name)
    for rel in ['controls/preparation','controls/engineering_0001','controls/dfs_0001',
                'migration_headed_run0006','runs/run0001']:
        for p in (INTEGRATION/rel).iterdir():
            if p.is_file() and p.stat().st_size<50000 and p.suffix in ['.json','.stdout','.stderr']:
                selected.add(p)
    selected.add(ROOT/'spatial_left/headed_left13/PUBLICATION.json')
    selected.add(ROOT/'spatial_left/even_row_diagnostic/publication_receipt.json')
    assert not OUT.exists();OUT.mkdir(parents=True)
    records=[]
    for p in sorted(selected):
        relative=p.relative_to(ROOT);target=OUT/'payload'/relative
        target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,target)
        assert p.read_bytes()==target.read_bytes()
        records.append({'original':str(p),'path':str(target.relative_to(OUT)),
                        'bytes':p.stat().st_size,'sha256':sha(p),
                        'git_blob_sha1':hashlib.sha1(b'blob '+str(p.stat().st_size).encode()+b'\0'+p.read_bytes()).hexdigest()})
    foundations=read(ROOT/'spatial_left/path_left13/lean_foundation/manifest.json')
    summary={'status':'FROZEN_SOURCE_EVIDENCE_CHECKPOINT','source_era_commit':'f0226331937874c910faa84d6bf48c4f426e94a3',
      'publication_prefix':PREFIX,'scope':'LEFT13 cut0 all228 physical edges; independent temporal rows retained',
      'source_files':records,'source_file_count':len(records),'total_bytes':sum(r['bytes']for r in records),
      'source_pins':cfg['source_pins'],'controller_sha256':sha(INTEGRATION/'path_control.py'),
      'tested_native_binary_sha256':sha(INTEGRATION/'path_engine'),
      'reused_native_filter_publication':'https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8023850063',
      'reused_original_ID_adapter_publication':'https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8023728597',
      'reused_headed_base_publication':'https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8024735752',
      'existing_Lean_publications':['https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8022827589',
                                  'https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8022969272'],
      'existing_Lean_pairs':{name:{'source_sha256':x['source_sha256'],'object_sha256':x['object_sha256']}for name,x in foundations['modules'].items()},
      'configuration_sha256':sha(INTEGRATION/'config.json'),'model_manifest_sha256':sha(INTEGRATION/'model_manifest.json'),
      'migration_parent':cfg['parent'],'migration_parent_sha256':cfg['parent_sha256'],
      'migration_result_sha256':handoff['migration_resume_sha256'],'migration_new_search_attempts':0,
      'historical_actual1000_handoff':handoff,'production_decisions_added':1000,'reference_duplicate_coverage_added':0,
      'engineering_clone_coverage_added':0,'Prefix17307_active':False,'new_Lean_compiler':False,
      'new_control_or_search_during_publication':False,'current_ACTIVE_included':False,
      'current_ongoing_search_owner':'/root','later_cursors_must_not_be_replaced_by_this_historical_handoff':True,
      'not_standalone_relocated_runtime':True,'new_mathematical_exclusion_or_cap_claimed':False,'P196_resolved':False}
    (OUT/'manifest.json').write_text(json.dumps(summary,indent=2)+'\n')
    (OUT/'SHA256SUMS').write_text(''.join(x['sha256']+'  '+x['path']+'\n'for x in records)+sha(OUT/'manifest.json')+'  manifest.json\n')
    source=Path(__file__);shutil.copyfile(source,OUT/'build_packet.py')
    print(json.dumps({'packet':str(OUT),'files':len(records),'bytes':summary['total_bytes'],'manifest_sha256':sha(OUT/'manifest.json')}))

if __name__=='__main__':main()
