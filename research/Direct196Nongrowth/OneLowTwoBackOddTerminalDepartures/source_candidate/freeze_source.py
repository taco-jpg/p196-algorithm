#!/usr/bin/env python3
"""Freeze exact source/data artifacts without native execution or ref changes."""
import argparse,json
from pathlib import Path
from data_parser import pin

def freeze(root):
    files={}
    for path in sorted(root.rglob('*')):
      if not path.is_file() or '__pycache__' in path.parts:
        continue
      if path.name in ['SOURCE_PACKET.json','PUBLICATION.json']:
        continue
      name=str(path.relative_to(root));raw=path.read_bytes()
      files[name]={**pin(raw),'content':raw.decode('utf-8')}
    endpoints=json.loads(files['ENDPOINTS.json']['content'])
    checks=json.loads(files['AUTHOR_CHECKS.json']['content'])
    reproduction=json.loads(files['REPRODUCTION.json']['content'])
    provenance=json.loads(files['PROVENANCE.json']['content'])
    assert checks['status']=='PASS_SOURCE_DATA_ONLY_NATIVE_PENDING'
    assert reproduction['status']=='PASS_EXACT_DATA_REPRODUCTION'
    assert endpoints['imports']==provenance['literal_imports']
    assert checks['argument_counts']==[15,16,20,29]
    assert [e['argument_count'] for e in endpoints['endpoints']]==[15,16,20,29]
    for name,expected in reproduction['all_input_pins'].items():
      assert {k:files[name][k] for k in expected}==expected
    packet={'schema':'p196-odd-terminal-departures-source-packet-v1',
      'status':'SOURCE_ONLY_INDEPENDENT_REVIEW_AND_NATIVE_PENDING',
      'module':endpoints['module'],'source':endpoints['source'],'audit':endpoints['audit'],
      'full_endpoint_count':4,'argument_counts':[15,16,20,29],
      'author_checks':{'checks':checks['check_count'],'findings':checks['finding_count'],
        'report':{k:files['AUTHOR_CHECKS.json'][k] for k in ['bytes','sha256','git_blob']}},
      'file_count':len(files),'files':files,
      'execution':{'new_native':0,'old_native':0,'provider_original_reads':0,
        'binary_reads':0,'ref_changes':0}}
    raw=json.dumps(packet,ensure_ascii=False,indent=2)+'\n'
    (root/'SOURCE_PACKET.json').write_text(raw)
    print(json.dumps({'packet':pin(raw),'files':len(files),'source':endpoints['source'],
      'audit':endpoints['audit'],'author':packet['author_checks']},ensure_ascii=False))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('root',nargs='?',default='.')
    freeze(Path(ap.parse_args().root))
