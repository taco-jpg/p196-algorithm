#!/usr/bin/env python3
"""Emit NEW Lean statements, using existing finite case partitions."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent
old = root.parent / 'fourth_support' / 'lean_env' / 'P196' / 'NeutralNineCap'
out = root / 'lean_env' / 'P196' / 'NeutralNineCap'
out.mkdir(parents=True, exist_ok=True)
data = '''import P196.NeutralNineCap.TransparentFourthRanks
namespace NeutralNineCap.TransparentFourthScc
open NeutralNineCap.TransparentThirdCertificate NeutralNineCap.TransparentThirdLocal
open NeutralNineCap.TransparentFourthLocal NeutralNineCap.TransparentFourthRanks
set_option Elab.async false
set_option maxHeartbeats 4000000

def fourthSupport (a x w : Nat) : Bool :=
  keep1 a x && outScore a x w == 5 && inScore a x w == 5

/-- A component potential, justified by the original-equation finite checks. -/
def cycleRank (a x w : Nat) : Nat :=
  match a, x with
  | 4, 9 => match w with
    | 0 => 8
    | 9 => 4
    | 10 => 4
    | 12 => 1
    | 13 => 0
    | 14 => 4
    | 15 => 5
    | 17 => 4
    | _ => 9
  | 10, 8 => match w with
    | 1 => 4
    | 2 => 6
    | 6 => 2
    | 7 => 3
    | 8 => 0
    | 9 => 4
    | 10 => 4
    | 11 => 7
    | 15 => 4
    | 16 => 4
    | _ => 9
  | _, _ => 9

/-- Seven extra exclusions relative to the existing two-sided support. -/
def recurrent (a x w : Nat) : Bool :=
  if a == 4 && x == 9 then !(w == 0 || w == 12 || w == 15)
  else if a == 10 && x == 8 then !(w == 2 || w == 6 || w == 7 || w == 11)
  else true

/-- Original fourth-coordinate equations, retaining old support at both ends. -/
def sccCheck (a x w R T : Nat) : Bool :=
  let r := fourthR w R
  let s := fourthS a x w R T
  let b := pairB a x r
  let y := pairY a x r
  let d := pairD a x r s
  let z := pairZ a x r s
  let u := fourthU a x w R T
  if fourthSupport a x w && fourthSupport d z u && b+(y+s)/10≤9 && u≤18 then
    cycleRank a x w ≤ cycleRank d z u &&
      (cycleRank a x w != cycleRank d z u || recurrent a x w)
  else true
end NeutralNineCap.TransparentFourthScc
'''
(out / 'TransparentFourthSccData.lean').write_text(data)
for a in [3,4,5,6,7,10,11,12,13,14,15,16]:
    s = (old / f'TransparentFourthRank{a}.lean').read_text()
    s = s.replace('import P196.NeutralNineCap.TransparentFourthRanks',
                  'import P196.NeutralNineCap.TransparentFourthSccData')
    s = s.replace('namespace NeutralNineCap.TransparentFourthRanks',
                  'namespace NeutralNineCap.TransparentFourthScc')
    s = s.replace('end NeutralNineCap.TransparentFourthRanks',
                  'end NeutralNineCap.TransparentFourthScc')
    s = s.replace('fourthCheck', 'sccCheck')
    s = s.replace(f'theorem check{a}', f'theorem sccCheck{a}')
    s = s.replace(f'#print axioms check{a}', f'#print axioms sccCheck{a}')
    (out / f'TransparentFourthSccRank{a}.lean').write_text(s)
manifest = {}
for p in sorted(out.glob('*.lean')):
    b = p.read_bytes()
    manifest[str(p.relative_to(root))] = {'sha256': hashlib.sha256(b).hexdigest(),
                                        'bytes': len(b),
                                        'status': 'SOURCE_ONLY_UNCOMPILED'}
(root / 'DATA_CHECKS_DRAFT_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps(manifest,indent=2))
