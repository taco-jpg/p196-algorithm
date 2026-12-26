#!/usr/bin/env python3
"""Reconstruct source, full literal audits and author checks using text/data only."""
import argparse,json,subprocess,sys,tempfile
from pathlib import Path
from data_parser import pin

GENERATED=['Physical.lean.inc','CopiedHelpers.lean.inc','COPIED_HELPERS.json','Selected.lean.inc',
 'OneLowTwoBackOddTerminalDepartures.lean.txt','ImportedAudit.lean.txt',
 'ENDPOINTS.json','CONSTRUCTION.json','AUTHOR_CHECKS.json']

def reproduce(root):
    root=root.resolve()
    paths=[p for p in sorted(root.rglob('*')) if p.is_file() and '__pycache__' not in p.parts
      and p.name not in ['SOURCE_PACKET.json','REPRODUCTION.json','PUBLICATION.json']]
    original={str(p.relative_to(root)):p.read_bytes() for p in paths}
    with tempfile.TemporaryDirectory(prefix='odd-terminal-departures-data-replay-',dir=root.parent) as tmp:
      target=Path(tmp)
      for name,body in original.items():
        dest=target/name;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(body)
      for script in ['build_source.py','check_source.py']:
        subprocess.run([sys.executable,str(target/script),str(target)],check=True,
          stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
      for name in GENERATED:
        if (target/name).read_bytes()!=original[name]:
          raise AssertionError('Reproduction mismatch '+name)
      for name,body in original.items():
        if (target/name).read_bytes()!=body:
          raise AssertionError('Unexpected data change '+name)
    report={'schema':'p196-odd-terminal-departures-corridor-reproduction-v1',
      'status':'PASS_EXACT_DATA_REPRODUCTION',
      'source':pin(original['OneLowTwoBackOddTerminalDepartures.lean.txt']),
      'audit':pin(original['ImportedAudit.lean.txt']),
      'author_report':pin(original['AUTHOR_CHECKS.json']),
      'input_file_count':len(original),'generated_files':{n:pin(original[n]) for n in GENERATED},
      'all_input_pins':{n:pin(b) for n,b in original.items()},
      'execution':{'actual_python_data_builds':1,'actual_python_author_reviews':1,
        'native_processes':0,'provider_original_reads':0,'binary_reads':0,'ref_changes':0}}
    (root/'REPRODUCTION.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'files':len(original),
      'source':report['source'],'audit':report['audit']}))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('root',nargs='?',default='.')
    reproduce(Path(ap.parse_args().root))
