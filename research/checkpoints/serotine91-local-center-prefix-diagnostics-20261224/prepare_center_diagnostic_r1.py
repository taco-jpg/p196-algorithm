from pathlib import Path
import hashlib,json,zipfile
ROOT=Path(__file__).resolve().parent
WORK=ROOT/'center_diagnostic_r1'
WORK.mkdir(exist_ok=True)
def sha(b):return hashlib.sha256(b).hexdigest()
expected={'lean':'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57',
 'olean':'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4',
 'trace':'9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea'}
receipts=[]
with zipfile.ZipFile(ROOT/'original_accepted_a6.zip') as z:
 for ext,pin in expected.items():
  member='lean/P196/Foundations/LychrelDigitSums.'+ext
  raw=z.read(member);assert sha(raw)==pin
  dest=WORK/member.removeprefix('lean/');dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(raw)
  receipts.append({'member':member,'bytes':len(raw),'sha256':pin,'new_compilations':0,'new_replays':0})
inputs=json.loads((ROOT.parent/'after_first_four/final/HELPER_INPUTS.json').read_text())
helpers=(ROOT.parent/'after_four_center_gap_r1/HELPERS.lean.txt').read_text()
src='''import P196.Foundations.LychrelDigitSums
namespace P196.LocalDiagnostics.AfterFourCenterCore
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

'''+inputs['defs']['outDef']+'\n'+inputs['defs']['eDef']+'\n'+helpers+'''
#print axioms even_width_outgoing_impossible
#print axioms even_e_center_value
#print axioms odd_width_after_four_impossible
end P196.LocalDiagnostics.AfterFourCenterCore
'''
dest=WORK/'P196/LocalDiagnostics/AfterFourCenterCore.lean';dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(src)
meta={'status':'ISOLATED_CORE_DIAGNOSTIC_ONLY_NOT_FULL_TARGET_ACCEPTANCE',
 'source_sha256':sha(src.encode()),'exact_helpers_sha256':sha(helpers.encode()),
 'copied_definitions':['AfterFourOutgoingProfile','AfterFourEProfile'],
 'dependencies':receipts,'old_compilations':0,'old_replays':0,
 'full_target_module':'P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFourCenterGap',
 'full_target_native_status':'PENDING'}
(ROOT/'CENTER_DIAGNOSTIC_R1_PREPARATION.json').write_text(json.dumps(meta,indent=2)+'\n')
print(json.dumps(meta,indent=2))
