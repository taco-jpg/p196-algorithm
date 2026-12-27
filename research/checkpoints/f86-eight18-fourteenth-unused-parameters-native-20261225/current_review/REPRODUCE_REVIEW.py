from pathlib import Path
import json,sys
from INDEPENDENT_DATA_CHECKER import verify
base=Path(__file__).resolve().parent
r=verify(Path(sys.argv[1]),base/'inputs')
b=(json.dumps(r,indent=2,ensure_ascii=False)+'\n').encode()
Path(sys.argv[2]).write_bytes(b)
assert b==(base/'INDEPENDENT_DATA_CHECKS.json').read_bytes(), 'Complete report mismatch'
assert not r['failed']
print(json.dumps({'status':r['status'],'check_count':r['check_count'],'whole_report_equal':True}))
