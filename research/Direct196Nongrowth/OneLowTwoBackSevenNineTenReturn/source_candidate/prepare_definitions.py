from pathlib import Path
import re,json,textwrap
P=Path(__file__).resolve().parent

def type_of(s,n):
 m=re.search(r'(?m)^theorem '+re.escape(n)+r'\b',s);assert m
 return s[m.end():s.index(':= by',m.end())].rstrip()
def result(t):
 depth=0
 for i,ch in enumerate(t):
  if ch in '([{':depth+=1
  if ch in ')]}':depth-=1
  if ch==':' and depth==0:return t[i+1:].strip()
 raise AssertionError('missing result')
s=(P/'context/ThirteenFollowing.lean.txt').read_text();typ=type_of(s,'physical_low_zero_one_one_back_one_zero_zero');body=result(typ)
head,rows=body.split('  (u i=9',1);rows='  (u i=9'+rows
leaves=rows.strip().split(' ∨\n');assert len(leaves)==5
lets='let T := nextColumns u L\nlet R := nextColumns T L\nlet Q := nextColumns R L\n'
def render_body(raw):
 lines=raw.splitlines();return '\n'.join([lines[0]]+[line[4:] if line.startswith('    ') else line for line in lines[1:]])
def definition(name,params,raw):return 'def '+name+' '+params+' : Prop :=\n'+textwrap.indent(raw,'  ')+'\n'
parts=[definition('SevenFourNextRows','(u : Nat → Nat) (L i : Nat)',render_body(body)),
 definition('SevenFourNinePoint','(u : Nat → Nat) (L i : Nat)',lets+leaves[0].strip()),
 definition('SevenFourStrictTenPoint','(u : Nat → Nat) (L i : Nat)',lets+leaves[1].strip())]
s=(P/'context/CompleteR1.lean.txt').read_text();ctype=type_of(s,'physical_eight_seventeen_zero_one_one_selected');cbody=result(ctype)
parts+=[definition('SevenKnownNineContinuation','(e u : Nat → Nat) (E L i selected : Nat)',render_body(cbody))]
(P/'SupplierDefinitions.lean.inc').write_text('\n'.join(parts)+'\n')
(P/'SUPPLIER_TYPES.json').write_text(json.dumps({'point17':typ,'complete29':ctype,'point_rows':leaves},ensure_ascii=False,indent=2)+'\n')
