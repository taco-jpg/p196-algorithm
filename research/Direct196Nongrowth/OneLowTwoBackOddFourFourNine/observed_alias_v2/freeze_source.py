from pathlib import Path
import json,re,hashlib
R=Path('/workspace/scratch/ab208c869d0b');D=R/'research_cache/odd_four_four_nine_v2';S=(D/'OneLowTwoBackOddFourFourNine.lean').read_text();M='P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine'
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def W(n,x):(D/n).write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
parent=json.loads((R/'research_cache/one_low_two_back_odd_departure/ENDPOINTS.json').read_text())[-1]
names=['actual_low_zero_zero_zero_back_one_one_one','selected_odd_four_four_nine'];args=[['u','L','i','hu','hi','hU0','hT0','hR0','hULow','hUBack','hTLow','hTBack','hRLow','hRBack','hUpper'],parent['argument_names']]
progress=re.search(r'def OddFourFourNineProgress\b.*? : Prop :=\n(.*?)(?=\n\n)',S,re.S).group(1)
old=parent['full_type'];sp=old.index(' :\n    let j');parent_full_goal=old[sp+3:].strip()
audit='import '+M+'\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen '+M+'\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n';eps=[]
for name,aa in zip(names,args):
 typ=re.search(r'theorem '+name+r'\b(.*?) := by',S,re.S).group(1)
 if name==names[0]:full=typ
 else:
  x=typ.index(' :\n  (let j');full=typ[:x]+' :\n  ('+parent_full_goal+') ∧\n  (u (i+1)=4 → ('+progress+'))'
 assert not re.search(r'\b(?:OddFourFourNineProgress|FourFollowing|FourNextRows|FourNextStrictRows|FourNextExitRows)\b',full)
 ep=dict(name=name,fully_qualified_name=M+'.'+name,arguments=len(aa),argument_names=aa,source_type=typ,full_type=full);eps.append(ep)
 audit+='\nexample'+full+' := by\n  exact '+name+' '+' '.join(aa)+'\n\n#print axioms '+name+'\n'
(D/'ImportedAudit.lean').write_text(audit);W('ENDPOINTS.json',eps)
assert len(re.findall(r'^theorem ',S,re.M))==2 and not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',S)
proof='''# Odd U4/U4 controlled advance

Status: source-only, uncompiled.

The actual low000/back111 point with U≤11 forces U=9: U-back1 gives U≥9; U≥10 would make the next row T≤3, contradicting T-back1. Hence all three inner carries equal1, U=T=R=Q=9, and all three outgoing low carries equal0. No Q cover is assumed by this point.

The selected wrapper preserves the entire existing OddDeparture conclusion. Its selected-room premise is explicitly selected<E, supplied by FirstDeparture's context. Conditional U(i+1)=4 makes that column Q=9, hence it precedes the SAME selected exit. Its actual next low000/back111 point lies at k=i+2≤selected<E. The matched E1/10 predecessor bounds U(k)≤11, so the point applies. Q(k)=9 makes k strictly precede that exit and decreases selected-k. The same growing E equations give E(k)=8+9*back and matched low/back.

This is one controlled step. It does not establish a permanent all-nine corridor, unconditional entry, or the P196 conjecture.
'''
(D/'PROOF.md').write_text(proof)
files={}
for n in ['OneLowTwoBackOddFourFourNine.lean','ImportedAudit.lean','ENDPOINTS.json','PROVENANCE.json','PROOF.md']:
 b=(D/n).read_bytes();files[n]=dict(content=b.decode(),**pin(b))
packet=dict(schema='p196-odd-four-four-nine-source-packet-v1',status='SOURCE_ONLY_UNCOMPILED',module=M,source=pin(S.encode()),audit=pin(audit.encode()),public_endpoints=2,full_argument_counts=[15,29],parent_source='ebbb2314495a53296b8bade9416fe895653bec9b',parent_admission='24e0e5f760e152428abeb7f2dfa8765869ac8b93',files=files,native_processes=0,independent_review_pending=True)
W('SOURCE_PACKET.json',packet);print(json.dumps(dict(source=packet['source'],audit=packet['audit'],packet=pin((D/'SOURCE_PACKET.json').read_bytes()),arguments=[15,29])))
