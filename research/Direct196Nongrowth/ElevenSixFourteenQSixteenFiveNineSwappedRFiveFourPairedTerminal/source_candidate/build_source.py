from pathlib import Path
import argparse,json,re,hashlib
R=Path('/workspace/scratch/ab208c869d0b')
parser=argparse.ArgumentParser();parser.add_argument('--directory',type=Path,default=R/'research_cache/actual_paired_terminal');D=parser.parse_args().directory
D.mkdir(parents=True,exist_ok=True);inp=D/'inputs';inp.mkdir(exist_ok=True)
oldmodule='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedExit';module='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedTerminal'
oldname='actual196_q_sixteen_five_nine_swapped_r_five_four_paired_exit';name='actual196_q_sixteen_five_nine_swapped_r_five_four_paired_terminal'
parent=R/'research_cache/actual_mirrored_paired_exit_r1'
sources={'parent_source.lean.txt':parent/(oldmodule.split('.')[-1]+'.lean.txt'),'parent_audit.lean.txt':parent/'ImportedAudit.lean.txt','parent_delta.json':parent/'CONCLUSION_DELTA.json','parent_endpoints.json':parent/'ENDPOINTS.json','paired_terminal.lean.txt':R/'research_cache/paired_terminal_restore/paired.lean.txt','mirrored_seventeen_rows.lean.txt':R/'research_cache/mirrored_seventeen_restoration/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredSeventeenNineIncoming.lean'}
for n,p in sources.items():
 if not (inp/n).exists():(inp/n).write_bytes(p.read_bytes())
def P(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def W(n,v):
 b=v.encode() if isinstance(v,str) else v;(D/n).write_bytes(b);return P(b)
def J(v):return json.dumps(v,indent=2,ensure_ascii=False)+'\n'
ps=(inp/'parent_source.lean.txt').read_text();pa=(inp/'parent_audit.lean.txt').read_text();delta=json.loads((inp/'parent_delta.json').read_text());pm=json.loads((inp/'parent_endpoints.json').read_text())
terminal=(inp/'paired_terminal.lean.txt').read_text();rows=(inp/'mirrored_seventeen_rows.lean.txt').read_text();checks=[]
def C(n,t):
 assert t,n;checks.append(dict(name=n,passed=True))
C('parent source pin',P(ps.encode())==pm['source']);C('parent audit pin',P(pa.encode())==pm['audit']);C('accepted terminal source',P(terminal.encode())['git_blob']=='f432cb46eed8e5dff4bf1ede35763e75be386806')
pos=ps.index('theorem '+oldname);proofpos=ps.index(' := by\n',pos);oldhead=ps[pos:proofpos]
oldtail='∃ pairCount, MirroredPairedStop (columnSum e E) u E L k selected pairCount';newtail=oldtail+' ∧ PairedTerminalProfile u L (k+2*pairCount+1) selected'
C('one final existential',oldhead.count(oldtail)==1);head=oldhead.replace('theorem '+oldname,'theorem '+name,1).replace(oldtail,newtail)
C('entire source type inverse exact',head.replace('theorem '+name,'theorem '+oldname,1).replace(newtail,oldtail)==oldhead)
proof=ps[proofpos:ps.index('\n#print axioms',proofpos)].replace('ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredInlet.actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_inlet',oldmodule.split('.')[-1]+'.'+oldname,1)
a=proof.index('  have hZero :');b=proof.index('  refine ⟨hparent.1,?_⟩',a);proof=proof[:a]+proof[b:];a=proof.index('  have hStrict : k<selected := hOldSelected selected hSelectedExit')
proof=proof[:a]+'''  obtain ⟨hStrict,pairCount,hStop⟩ := hOldSelected selected hSelectedExit
  have hSelected : MirroredSelectedExit u L k selected := hSelectedExit
  have hOriginal : MirroredSelectedExit u L k selected ∧
      ∃ pairedCount, MirroredPairedStop (columnSum e E) u E L k selected pairedCount :=
    ⟨hSelected,pairCount,hStop⟩
  have hClassified := paired_first_non_nine_terminal_profiles
    (columnSum e E) u E L k k selected hu hcU hcT hcR hOriginal
  exact ⟨hStrict,pairCount,hStop,hClassified.2 pairCount hStop⟩
'''
opens=ps[ps.index('open DecimalDigits'):ps.index('\n\nprivate theorem')]
header='import '+oldmodule+'\nimport P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedTerminal\n\n/-! The SAME actual196 paired stop receives the accepted terminal profile.\nAll original thirteen premises and every earlier conclusion remain. -/\nnamespace '+module+'\n'+opens+'\nopen P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedTerminal\n\n'
source=header+head+proof+'\n#print axioms '+name+'\n\nend '+module+'\n'
def body(s,n):
 a=s.index('def '+n);b=s.index('\n\n',a);return s[a:b].split(':=',1)[1].strip()
mapping=dict(x='(u terminalStop)',t='(terminalT terminalStop)',r='(terminalR terminalStop)',q='(terminalQ terminalStop)',eta='(carry u (L-(terminalStop+1)))',theta='(carry terminalT (L-(terminalStop+1)))',phi='(carry terminalR (L-(terminalStop+1)))',ul='(carry u (terminalStop+1))',tl='(carry terminalT (terminalStop+1))',rl='(carry terminalR (terminalStop+1))')
def substitute(s):return re.sub(r'\b[A-Za-z][A-Za-z0-9_]*\b',lambda m:mapping.get(m[0],m[0]),s)
allrows=substitute(body(rows,'MirroredSeventeenRows'));strictrows=substitute(body(terminal,'MirroredStrictTerminalRows'));selectedrows=substitute(body(terminal,'MirroredSelectedTerminalRows'))
profile='let terminalStop := k+2*pairCount+1;\nlet terminalT := nextColumns u L;\nlet terminalR := nextColumns terminalT L;\nlet terminalQ := nextColumns terminalR L;\n12≤u terminalStop ∧ u terminalStop≤14 ∧\n('+allrows+') ∧\n((terminalStop<selected ∧ ('+strictrows+')) ∨\n (terminalStop=selected ∧ ('+selectedrows+')))'
oldexpanded=delta['expanded_new_result'];oldextra='→ k<selected ∧ (∃ pairCount, '+oldexpanded+')';newextra='→ k<selected ∧ (∃ pairCount, ('+oldexpanded+') ∧ ('+profile+'))'
C('one audit final extension',pa.count(oldextra)==1);audit=pa.replace(oldmodule,module).replace(oldname,name).replace(oldextra,newextra)
C('entire literal audit inverse exact',audit.replace(newextra,oldextra).replace(module,oldmodule).replace(name,oldname)==pa)
for n in ['MirroredPairedStop','MirroredPairRecord','PairedTerminalProfile','MirroredStrictTerminalRows','MirroredSelectedTerminalRows','MirroredSeventeenRows']:C('expanded '+n,n not in audit)
C('exact twelve-argument accepted call','(columnSum e E) u E L k k selected hu hcU hcT hcR hOriginal' in proof);C('same pairCount returned','⟨hStrict,pairCount,hStop,hClassified.2 pairCount hStop⟩' in proof);C('no new private theorem','private theorem' not in source);C('no bypass',not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',source+'\n'+audit))
sp=W(module.split('.')[-1]+'.lean.txt',source);ap=W('ImportedAudit.lean.txt',audit);example=audit[audit.index('example\n'):audit.index('\n#print axioms')].strip()+'\n';arguments=['t','d','L','hd','hL','hp','hcU','hcT','hcR','hcQ','hcS','hcZ','hpal']
meta=dict(schema='p196-actual13-paired-terminal-complete-contract-v1',module=module,source=sp,audit=ap,imports=[oldmodule,'P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedTerminal'],full_endpoint_count=1,endpoints=[dict(name=name,fully_qualified_name=module+'.'+name,argument_count=13,argument_names=arguments,source_type=head.split('theorem '+name,1)[1].strip(),audit_example=example,full_expanded_type=example)],status='SOURCE_ONLY_PENDING_REVIEW_AND_ORIGINAL')
W('ENDPOINTS.json',J(meta));W('CONCLUSION_DELTA.json',J(dict(schema='p196-actual13-paired-terminal-delta-v1',source_head_inverse_exact=True,full_audit_inverse_exact=True,new_premises=0,old_conclusions_dropped=0,selected_witness_rechosen=False,paired_count_rechosen=False,parent_source=P(ps.encode()),parent_audit=P(pa.encode()),accepted_terminal_source=P(terminal.encode()),expanded_new_profile=profile,old_tail=oldtail,new_tail=newtail)))
W('PROOF.md','# Actual196 paired terminal profiles\n\nAll original thirteen premises and every prior clause remain. The SAME paired stop receives the accepted correlated profile: strict U12/T4/R9/Q9, U13/T6/R14/Q9, U14/T9/R9/Q9, or selected-equality U13/T7/R15/Q10, U13/T7/R15/Q11, U14/T8/R17/Q14. Every inward and outgoing carry remains. No terminal case is excluded here; P196 remains unresolved.\n')
W('AUTHOR_REVIEW.json',J(dict(schema='p196-actual13-paired-terminal-author-data-v1',status='PASS_SOURCE_DATA_PENDING_NATIVE',checks=checks,check_count=len(checks),source=sp,audit=ap,full_endpoints=1,arguments=13,new_native=0,old_native=0)));W('build_source.py',Path(__file__).read_bytes())
packet=dict(schema='p196-complete-source-packet-v1',status='SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_NATIVE',module=module,source_path=module.split('.')[-1]+'.lean.txt',audit_path='ImportedAudit.lean.txt',source=sp,audit=ap,full_endpoint_count=1,endpoint_argument_counts=[13],files={})
for p in sorted(D.rglob('*')):
 if p.is_file() and p.name not in ['SOURCE_PACKET.json','SOURCE_PACKET_PIN.json','REPRODUCTION.json']:
  b=p.read_bytes();packet['files'][p.relative_to(D).as_posix()]=dict(**P(b),content=b.decode())
pp=W('SOURCE_PACKET.json',J(packet));W('SOURCE_PACKET_PIN.json',J(pp));print(J(dict(module=module,source=sp,audit=ap,packet=pp,author_checks=len(checks),full_endpoints=1,arguments=13)))
