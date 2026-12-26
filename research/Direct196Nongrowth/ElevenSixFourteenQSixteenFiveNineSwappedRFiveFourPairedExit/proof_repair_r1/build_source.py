from pathlib import Path
import json,re,hashlib
R=Path('/workspace/scratch/ab208c869d0b');D=R/'research_cache/actual_mirrored_paired_exit_r1';D.mkdir(exist_ok=True)
parent=R/'research_cache/remaining12_delimiter_r1';oldmodule='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredInlet';module='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedExit';oldname='actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_inlet';name='actual196_q_sixteen_five_nine_swapped_r_five_four_paired_exit'
ps=(parent/(oldmodule.split('.')[-1]+'.lean.txt')).read_text();pa=(parent/'ImportedAudit.lean.txt').read_text();pos=ps.index('theorem '+oldname);proofpos=ps.index(' := by\n',pos);oldhead=ps[pos:proofpos];assert oldhead.count('→ k<selected')==1 and pa.count('→ k<selected')==1
simple='→ k<selected ∧ ∃ pairCount, MirroredPairedStop (columnSum e E) u E L k selected pairCount'
head=oldhead.replace('theorem '+oldname,'theorem '+name,1).replace('→ k<selected',simple)
opens=ps[ps.index('open DecimalDigits'):ps.index('\n\nprivate theorem')]
coupled=R/'research_cache/actual_remaining_native/12/attempt2/work/P196/Direct196Nongrowth/ElevenSixFourteenCoupledPrefix.lean';cs=coupled.read_text();a=cs.index('private theorem ng_emission');b=cs.index('\ntheorem three_nongrowths_force_prefix',a);ng=cs[a:b].strip()
header='import '+oldmodule+'\nimport P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit\n\n/-! Attach the existing paired first-exit theorem to the SAME actual196 inlet.\nAll original13 premises and every previous conclusion are retained. The last\nselected-exit guarantee gains the full paired stop and its complete history. -/\nnamespace '+module+'\n'+opens+'\nopen P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit\n\n'
source=header+ng+'\n\n'+(D/'CarryHelper.lean.inc').read_text()+'\n'+head+(D/'Proof.lean.inc').read_text()+'\n#print axioms '+name+'\n\nend '+module+'\n'
pairedpath=R/'research_cache/fourteen_physical_core_native/attempt1/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredPairedFirstExit.lean';paired=pairedpath.read_text();defs={}
for nm in ['MirroredThirdRow','MirroredNinePoint','MirroredPairFrame','MirroredPairProfile','MirroredPairRecord','MirroredPairedStop']:
    start=paired.index('def '+nm);end=paired.index('\n\n',start);block=paired[start:end];defs[nm]=block.split(':=',1)[1].strip()
def subst(body,mp):
    s=re.sub(r'\b[A-Za-z][A-Za-z0-9_]*\b',lambda m:mp.get(m[0],m[0]),body)
    return re.sub(r'(\blet [A-Za-z][A-Za-z0-9_]* :=[^\n;]+)(\n)',r'\1;\2',s)
def frame(at):return subst(defs['MirroredPairFrame'],dict(e='(columnSum e E)',u='u',E='E',L='L',k='('+at+')'))
def point(at):return subst(defs['MirroredNinePoint'],dict(u='u',L='L',j='('+at+')',T='pairedPointT',R='pairedPointR',Q='pairedPointQ'))
def profile(at):return subst(defs['MirroredPairProfile'],dict(e='(columnSum e E)',u='u',E='E',L='L',k='('+at+')',p='pairedLeft',q='pairedRight',T='pairedProfileT',R='pairedProfileR',Q='pairedProfileQ'))
def record(at):return '('+frame(at)+') ∧ ('+at+')+2<E ∧ ('+at+')+2<selected ∧ ('+profile(at)+')'
third='nextColumns (nextColumns (nextColumns u L) L) L pairedStop'
expanded='let pairedPrevious := k+2*pairCount;\n                    let pairedStop := pairedPrevious+1;\n                    ('+frame('pairedPrevious')+') ∧\n                    pairedStop≤selected ∧ pairedStop+1<E ∧ u pairedStop≠9 ∧\n                    (∀ pairedIndex, pairedIndex<pairCount → ('+record('k+2*pairedIndex')+')) ∧\n                    (∀ pairedColumn, k<pairedColumn → pairedColumn<pairedStop → ('+point('pairedColumn')+')) ∧\n                    ((pairedStop<selected ∧ '+third+'=9) ∨\n                      (pairedStop=selected ∧ ('+third+'=10 ∨ '+third+'=11 ∨ '+third+'=14)))'
extra='→ k<selected ∧ (∃ pairCount, '+expanded+')'
audit=pa.replace(oldmodule,module).replace(oldname,name).replace('→ k<selected',extra)
assert head.replace('theorem '+name,'theorem '+oldname,1).replace(simple,'→ k<selected')==oldhead
assert audit.replace(extra,'→ k<selected').replace(module,oldmodule).replace(name,oldname)==pa
assert 'MirroredPairedStop' not in audit and 'MirroredPairRecord' not in audit and 'MirroredPairProfile' not in audit
def P(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def put(n,s):b=s.encode() if isinstance(s,str) else s;(D/n).write_bytes(b);return P(b)
sp=put(module.split('.')[-1]+'.lean.txt',source);ap=put('ImportedAudit.lean.txt',audit)
source_type=head.split('theorem '+name,1)[1].strip();example=audit[audit.index('example\n'):audit.index('\n#print axioms')].strip()+'\n';arguments=['t','d','L','hd','hL','hp','hcU','hcT','hcR','hcQ','hcS','hcZ','hpal']
meta=dict(schema='p196-complete-actual13-paired-attachment-v1',module=module,source=sp,audit=ap,imports=[oldmodule,'P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit'],full_endpoint_count=1,endpoints=[dict(name=name,fully_qualified_name=module+'.'+name,argument_count=13,argument_names=arguments,source_type=source_type,audit_example=example,full_expanded_type=example)],status='SOURCE_ONLY_PENDING_REVIEW_AND_ORIGINAL')
put('ENDPOINTS.json',json.dumps(meta,indent=2,ensure_ascii=False)+'\n')
delta=dict(schema='p196-actual13-last-guarantee-strengthening-v1',status='SOURCE_ONLY',old_source=P(ps.encode()),old_audit=P(pa.encode()),source_head_inverse_exact=True,full_audit_inverse_exact=True,argument_names=arguments,old_guarantee='k<selected',new_guarantee='k<selected and full same-selected MirroredPairedStop',new_premises=0,old_conclusions_dropped=0,selected_witness_rechosen=False,helper_literal_origin=dict(path=str(coupled),whole_source=P(cs.encode()),copied_ng_emission=P(ng.encode())),paired_supplier=dict(path=str(pairedpath),whole_source=P(paired.encode())),expanded_new_result=expanded,proof_scope='Original selected witness remains; paired theorem supplies a later finite paired stop, retaining every earlier full pair/nine record and equality case. Original prefix1,7 supplies T carry2; actual history and all13 hypotheses stay fixed.')
put('CONCLUSION_DELTA.json',json.dumps(delta,indent=2,ensure_ascii=False)+'\n');put('PROOF.md','# Actual196 mirrored paired exit\n\nThe exact old actual13 statement is strengthened only at its final universal selected-exit guarantee. Every same-history witness and old clause remains. Original prefix1,7 gives T carry2=1, the actual inlet yields the accepted paired frame, and the existing finite paired theorem gives the full stop. The selected index is unchanged. P196 remains unresolved.\n')
put('build_source.py',Path(__file__).read_bytes())
packet=dict(schema='p196-complete-source-packet-v1',status='SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_NATIVE',module=module,source_path=module.split('.')[-1]+'.lean.txt',audit_path='ImportedAudit.lean.txt',source=sp,audit=ap,full_endpoint_count=1,endpoint_argument_counts=[13],files={})
for p in sorted(D.iterdir()):
    if p.is_file() and p.name not in ['SOURCE_PACKET.json','SOURCE_PACKET_PIN.json']:
        b=p.read_bytes();packet['files'][p.name]=dict(**P(b),content=b.decode())
pin=put('SOURCE_PACKET.json',json.dumps(packet,indent=2,ensure_ascii=False)+'\n');put('SOURCE_PACKET_PIN.json',json.dumps(pin,indent=2)+'\n');print(json.dumps(dict(module=module,source=sp,audit=ap,packet=pin,full_endpoints=1,arguments=13)))
