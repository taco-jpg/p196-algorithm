#!/usr/bin/env python3
import argparse,json
from pathlib import Path
from data_parser import pin

def freeze(root):
    files={}
    for p in sorted(root.rglob('*')):
      if not p.is_file() or '__pycache__' in p.parts or p.name in ['SOURCE_PACKET.json','PUBLICATION.json']:continue
      raw=p.read_bytes();files[str(p.relative_to(root))]={**pin(raw),'content':raw.decode()}
    r=json.loads(files['AUTHOR_CHECKS.json']['content']);rep=json.loads(files['REPRODUCTION.json']['content'])
    for n,expected in rep['all_input_pins'].items():assert {k:files[n][k] for k in expected}==expected
    packet={'schema':'p196-odd-one-ten-observed-r1-source-packet-v1',
      'status':'SOURCE_DELTA_ONLY_INDEPENDENT_REVIEW_NATIVE_PENDING','module':r['module'],
      'source':r['source'],'audit':r['audit'],'full_endpoint_count':4,'argument_counts':[15,24,19,29],
      'author':{'checks':r['check_count'],'findings':r['finding_count'],'report':pin(files['AUTHOR_CHECKS.json']['content'])},
      'file_count':len(files),'files':files,'execution':{'native':0,'provider_original_reads':0,'ref_changes':0}}
    raw=json.dumps(packet,ensure_ascii=False,indent=2)+'\n';(root/'SOURCE_PACKET.json').write_text(raw)
    print(json.dumps({'packet':pin(raw),'files':len(files),'source':r['source'],'audit':r['audit'],'author':packet['author']}))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('root',nargs='?',default='.')
    freeze(Path(ap.parse_args().root))
