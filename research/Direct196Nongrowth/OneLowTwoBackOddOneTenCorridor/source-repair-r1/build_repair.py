#!/usr/bin/env python3
"""Apply the one observed proof-body normalization, as text/data only."""
import argparse,json
from pathlib import Path
from data_parser import pin,decls

MODULE='P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor'
TARGET='actual_low_one_zero_one_back_zero_one_zero_covered'
OLD='  · change (T p+carry T p)/10=T p/10\n    rw [hTLow]\n'
NEW='  · change (T p+carry T p)/10=T p/10\n    rw [hTLow,Nat.add_zero]\n'

def build(root):
    read=lambda n:(root/n).read_text()
    save=lambda n,v:(root/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
    original=read('history/OriginalSource.lean.txt')
    parsed=decls(original);body=parsed[TARGET]['text']
    assert body.count(OLD)==1 and original.count(OLD)==1
    updated=original.replace(OLD,NEW,1)
    assert updated.replace(NEW,OLD,1)==original
    (root/'OneLowTwoBackOddOneTenCorridor.lean.txt').write_text(updated)
    endpoints=json.loads(read('history/OriginalEndpoints.json'))
    endpoints['source']=pin(updated)
    save('ENDPOINTS.json',endpoints)
    repair={'schema':'p196-odd-one-ten-corridor-observed-r1-delta-v1',
      'module':MODULE,'target':TARGET,'old_source':pin(original),'current_source':pin(updated),
      'old_span':OLD,'new_span':NEW,'occurrences':1,
      'delta_bytes':pin(updated)['bytes']-pin(original)['bytes'],
      'full_public_types_unchanged':True,'full_audit_unchanged':pin(read('ImportedAudit.lean.txt')),
      'observed_failure':{'source_owner':'f22f88475fc3791651e3d83034880b5a985e092e',
        'activation_blob':'d9f900f4b20afc6d0664c7ef4590275c100e8acf',
        'result':pin(read('failure/RESULT.json')),'compile_receipt':pin(read('failure/compile.json')),
        'compile_log':pin(read('failure/compile.log')),
        'location':'511:2','unclosed_goal':'(T p + 0) / 10 = T p / 10',
        'native_stages':1,'accepted_modules':0,'replay_attempted':False,'audit_attempted':False},
      'execution':{'repair_native':0,'provider_original_reads':0,'ref_changes':0}}
    save('REPAIR.json',repair)
    print(json.dumps({'source':pin(updated),'audit':pin(read('ImportedAudit.lean.txt')),
      'delta_bytes':repair['delta_bytes']}))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('root',nargs='?',default='.')
    build(Path(ap.parse_args().root))
