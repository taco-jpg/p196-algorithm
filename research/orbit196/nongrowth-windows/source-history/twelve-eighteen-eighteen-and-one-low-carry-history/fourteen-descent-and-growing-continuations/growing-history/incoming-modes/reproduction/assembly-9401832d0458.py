from pathlib import Path
import hashlib,json,re
B=Path(__file__).resolve().parent
N='Actual196FourteenSourceEighteenOneGrowingModes'
header='''import P196.Actual196FourteenSourceEighteenOneGrowingContinuation

/-!
Classify both actual incoming modes of the remaining two-one terminal rows.
The nongrowing alternatives keep the same next canonical row and its growing
predecessor. The terminal-nine boundary and every complete column map remain.
No historical inverse census or accepted proof is rebuilt by this source.
-/
namespace Actual196FourteenSourceEighteenOneGrowingModes

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenRestriction
open Actual196FourteenSourceNineReturnSlice
open Actual196FourteenSourceEighteenOneGrowing
open Actual196FourteenSourceEighteenOneGrowingContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

'''
old=(B.parent/'native-eighteen/sources/P196/Actual196FourteenSourceEighteenOneNongrowing.lean').read_bytes()
blob=hashlib.sha1(b'blob '+str(len(old)).encode()+b'\0'+old).hexdigest();assert blob=='2d834bf813cbad17f23c2956366af5fed82485e2'
s=old.decode();start=s.index('private theorem nongrowing_four_view');end=s.index('private theorem actual_nongrowing_four_relation',start)
copy='-- Exact private structural copy from source '+blob+'.\n'+s[start:end]
body=''.join((B/f).read_text() for f in ['scalars.lean.txt','module-body.lean.txt','module-extension.lean.txt'] if (B/f).exists())
names=re.findall(r'^theorem\s+([A-Za-z0-9_]+)',body,re.M)
text=header+copy+body+'\n'+''.join('#print axioms '+name+'\n' for name in names)+'\nend '+N+'\n'
(B/'sources/P196'/(N+'.lean')).write_text(text)
(B/'reports/current-endpoints.json').write_text(json.dumps([N+'.'+name for name in names],indent=2)+'\n')
print(json.dumps({'source_bytes':len(text.encode()),'public_endpoints':len(names)}))
