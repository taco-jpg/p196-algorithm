from pathlib import Path
import re,json
r=Path(__file__).resolve().parent
module='FutureNineGlobalCuts'
s=(r/(module+'.lean')).read_text()
f=Path('/workspace/scratch/uniform-future-nine-frame-0001/FutureNineFrame.lean').read_text()
d=f[f.index('def Frame '):f.index('\ntheorem frame_next_support')].strip()
body=d.split(': Prop :=',1)[1].strip()
names=re.findall(r'^theorem (\w+)',s,re.M)
a='import '+module+'\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.FutureNineFrame P196.Research.FutureNineFirstExit P196.Research.FutureNineGlobalCuts\nset_option autoImplicit false\nset_option Elab.async false\n\n'
records=[]
for name in names:
 st=s.index('theorem '+name)+len('theorem '+name);en=s.index(' := by',st);header=s[st:en]
 args=[]
 for g in re.findall(r'\(([A-Za-z_][A-Za-z0-9_ ]*)\s*:',header):args+=g.split()
 exp=header.replace('Frame q L i','('+body+')')
 assert not re.search(r'\bFrame\b',exp)
 a+='example'+header+' := '+name+' '+' '.join(args)+'\n\n'
 a+='example'+exp+' := '+name+' '+' '.join(args)+'\n\n'
 a+='#print axioms '+name+'\n\n'
 records.append({'name':name,'compact':header,'expanded':exp,'arguments':args})
(r/(module+'Audit.lean')).write_text(a)
(r/'LITERAL_TYPE_EXPANSION.json').write_text(json.dumps({'definition':d,'theorems':records},indent=2)+'\n')
print(json.dumps({'publics':names,'audit_bytes':len(a.encode())}))
