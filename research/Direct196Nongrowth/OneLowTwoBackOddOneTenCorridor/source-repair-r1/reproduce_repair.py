#!/usr/bin/env python3
import argparse,json,subprocess,sys,tempfile
from pathlib import Path
from data_parser import pin

def reproduce(root):
    root=root.resolve()
    files={str(p.relative_to(root)):p.read_bytes() for p in sorted(root.rglob('*'))
      if p.is_file() and '__pycache__' not in p.parts and p.name not in
      ['SOURCE_PACKET.json','REPRODUCTION.json','PUBLICATION.json']}
    with tempfile.TemporaryDirectory(prefix='odd-one-ten-r1-data-',dir=root.parent) as t:
      target=Path(t)
      for n,raw in files.items():
        q=target/n;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(raw)
      for script in ['build_repair.py','check_repair.py']:
        subprocess.run([sys.executable,str(target/script),str(target)],check=True,
          stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
      for n,raw in files.items():assert (target/n).read_bytes()==raw,n
    result={'schema':'p196-odd-one-ten-r1-reproduction-v1','status':'PASS_EXACT_PYTHON_DATA_REPRODUCTION',
      'input_count':len(files),'all_input_pins':{n:pin(raw) for n,raw in files.items()},
      'source':pin(files['OneLowTwoBackOddOneTenCorridor.lean.txt']),
      'audit':pin(files['ImportedAudit.lean.txt']),'author':pin(files['AUTHOR_CHECKS.json']),
      'execution':{'python_rebuild':1,'python_author_check':1,'native':0,'provider_original_reads':0,'ref_changes':0}}
    (root/'REPRODUCTION.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'inputs':len(files),'source':result['source']}))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('root',nargs='?',default='.')
    reproduce(Path(ap.parse_args().root))
