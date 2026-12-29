# Run after the heavy trace partition generator; exact theorem-preserving speedup.
from pathlib import Path
import re
mods=Path('t14g6_stack3_modules.txt').read_text().splitlines()
if 'ColumnBoundaryStackFast' not in mods:
 idx=next(i for i,m in enumerate(mods) if m.startswith('Class3Stack4'))
 mods.insert(idx,'ColumnBoundaryStackFast')
 Path('t14g6_stack3_modules.txt').write_text('\n'.join(mods)+'\n')
for m in mods:
 if m.startswith('Class3Stack4') and 'Edge' in m:
  p=Path(m+'.lean')
  s=p.read_text()
  if 'import ColumnBoundaryStackFast' in s:continue
  s='import ColumnBoundaryStackFast\n'+s
  s=s.replace('open Fusion196.ColumnBoundaryStackCertificate\n','open Fusion196.ColumnBoundaryStackCertificate\nopen Fusion196.ColumnBoundaryStackFast\n')
  s=re.sub(r'(theorem edge\d+ : [^\n]+:=) by decide \+kernel',r'\1 by\n  rw [←fast_forward_eq]\n  decide +kernel',s)
  p.write_text(s)
if 'ColumnBoundaryStackFastTrace' not in mods:
 idx=mods.index('ColumnBoundaryStackFast')+1
 mods.insert(idx,'ColumnBoundaryStackFastTrace')
 Path('t14g6_stack3_modules.txt').write_text('\n'.join(mods)+'\n')
for m in mods:
 if (m.startswith('Class3Stack4Group') or m.startswith('Class3Stack5Group')) and not Path(m+'.olean').exists():
  p=Path(m+'.lean');s=p.read_text()
  if 'import ColumnBoundaryStackFastTrace' in s or 'def certs : List AnchorCert := [' not in s or 'theorem one :' in s or 'theorem check : certs.all' not in s:continue
  k=int(m[len('Class3Stack')])
  s='import ColumnBoundaryStackFastTrace\n'+s
  s=s.replace('open Fusion196.ColumnBoundaryStackCertificate\n','open Fusion196.ColumnBoundaryStackCertificate\nopen Fusion196.ColumnBoundaryStackFastTrace\n')
  s=s.replace(':= by decide +kernel\n#print axioms check',f':= by\n  have he : checkAnchor g sig3 (fun j=>extendDomain (table{k-1} j)) table{k} = fastAnchor g sig3 table{k-1} table{k} := funext (fun c=>(fast_anchor_eq g sig3 table{k-1} table{k} c).symm)\n  rw [he]\n  decide +kernel\n#print axioms check')
  p.write_text(s)
