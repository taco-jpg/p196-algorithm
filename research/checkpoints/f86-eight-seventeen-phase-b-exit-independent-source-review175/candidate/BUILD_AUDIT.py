from pathlib import Path
import re,json,hashlib
p=Path('/workspace/scratch/root468-phase-b-exit175');s=(p/'source/EightSeventeenExitPorts.lean').read_text()
name='same_eight_seventeen_non_nine_exit_ports';h=s.split('theorem '+name,1)[1].split(':= by',1)[0]
core=Path('/workspace/scratch/audit-one-ten-eight-seventeen-phase-first-native-0001/source/OneTenEightSeventeenNinePhase.lean').read_text()
bound=core.split('def NineBoundary',1)[1].split(':=',1)[1].split('\ndef TripleNine',1)[0].strip()
h=h.replace('NineBoundary P U W L i','('+bound+')')
rows=s.split('def ExitRows',1)[1].split(':=',1)[1].split('\nprivate theorem',1)[0].strip()
start=h.index('ExitRows ');pos=start+len('ExitRows ');args=[]
for _ in range(7):
 while h[pos].isspace():pos+=1
 assert h[pos]=='(';begin=pos;depth=0
 while pos<len(h):
  c=h[pos];depth+=c=='(';depth-=c==')';pos+=1
  if depth==0:break
 args.append(h[begin:pos])
vals=dict(zip('utrqabc',args));lit=re.sub(r'\b[u t r q a b c]\b'.replace(' ',''),lambda m:vals[m[0]],rows)
h=h[:start]+'('+lit+')'+h[pos:]
head='import EightSeventeenExitPorts\n\nnamespace P196.Research.EightSeventeenExitPortsAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.OneTenEightSeventeenNinePhase\nopen P196.Research.EightSeventeenExitPorts\nset_option autoImplicit false\nset_option Elab.async false\n'
arguments=['P','U','W','L','i','hP','hU','hT','hR','hLW','hGrowP','hPU','hP0','hcU','hcT','hcR','hBoundary','hPhaseB','notNine']
a=head+'\ntheorem literal_'+name+h+':= by\n  simpa only [ExitRows,NineBoundary] using\n    '+name+' '+' '.join(arguments)+'\n\n#print axioms literal_'+name+'\nend P196.Research.EightSeventeenExitPortsAudit\n'
(p/'source/EightSeventeenExitPortsAudit.lean').write_text(a)
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s+a)
record={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','public_arguments':arguments,'arity':len(arguments),'parent':'OneTenEightSeventeenNinePhase','checked_parent':'658c5ed38a2aa14bd4d703bc43658132ef50ea82','checked_parent_readback':'7b3063b05baa2ab669edc2dd799863aeb4681131','results':['Non-nine phase-B next U is10,11,12,14.','Same P next is U next minus8 with back/next-low0, or U next plus1 with both1.','All T/R/Q correlations and free reflected bits retained.','Next interior room follows from SAME P head10 and P next not10.'],'native_runs':0,'finite_search_runs':0,'premises_discharged_by_full_attachment':['NineBoundary at SAME exit j','P_j8/17 branch','U_j+1 not9'],'global_closure':False,'P196':'UNDECIDED','generation_history':['One apply_patch anchor failed before mutation; exact row helper initialization and subsequent append succeeded.']}
(p/'SOURCE_SCOPE.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'audit_bytes':len(a.encode()),'arity':len(arguments),'native_runs':0}))
