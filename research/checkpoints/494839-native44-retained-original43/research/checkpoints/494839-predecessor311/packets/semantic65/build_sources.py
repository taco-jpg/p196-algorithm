from pathlib import Path
import hashlib,json

ROOT=Path('/workspace/scratch/494839441414')
HERE=Path(__file__).resolve().parent
OLD=ROOT/'semantic_pending/phase65_thirteen_four_fourth/source/P196/W20ScalarT240/Terminal65ThirteenFourFourthActual.lean'
DRAFT=ROOT/'semantic_pending/phase65_thirteen_next_excluded/actual_body.lean.txt'
def pin(b):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
s=OLD.read_text();assert pin(s.encode())['git_blob']=='306f1777a4869ad15db9e18aaefceca8cd403385'
helpers=s[s.index('private theorem actual_edge'):s.index('structure ActualProfile')]
draft=DRAFT.read_text()
transport=draft[:draft.index('theorem caps_phase65_thirteen_eight_excluded')]
transport=transport.replace('(h : z∈[8,9,10])','(h : z∈[8,9])').replace('rcases h with rfl | rfl | rfl <;> simp at hnew','rcases h with rfl | rfl <;> simp at hnew')
transport=transport.replace('private structure Transport','structure ActualTrace').replace('Transport rows','ActualTrace rows')
header='''import P196.W20ScalarT240.Terminal65ThirteenNextAlgebra
import P196.W20ScalarT240.Terminal65ThirdActual
import P196.W20ScalarT240.Terminal69ThirdActual

namespace W20ScalarT240.Terminal65ThirteenNext
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

'''
out=HERE/'source/P196/W20ScalarT240';out.mkdir(parents=True,exist_ok=True)
sources={'Terminal65ThirteenNextAlgebra.lean':(HERE/'pure.lean.txt').read_text(),
 'Terminal65ThirteenNextActual.lean':header+helpers+transport+(HERE/'actual_public.lean.txt').read_text()}
result=[]
for name,text in sources.items():
    path=out/name
    if path.exists():assert path.read_text()==text
    else:path.write_text(text)
    result.append({'path':str(path),**pin(path.read_bytes())})
link=ROOT/'semantic_pending/phase65_thirteen_next'
if link.is_symlink():assert link.resolve()==HERE
elif link.exists():raise RuntimeError('Existing path retained: '+str(link))
else:link.symlink_to(HERE,target_is_directory=True)
print(json.dumps(result))
