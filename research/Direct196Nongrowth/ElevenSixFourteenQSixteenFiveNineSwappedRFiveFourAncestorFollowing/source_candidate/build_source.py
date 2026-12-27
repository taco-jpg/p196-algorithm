from pathlib import Path
import argparse,json,re,hashlib
R=Path('/workspace/scratch/ab208c869d0b')
p=argparse.ArgumentParser();p.add_argument('--directory',type=Path,default=R/'research_cache/actual_first_ancestor_following');D=p.parse_args().directory;D.mkdir(parents=True,exist_ok=True)
I=D/'inputs';I.mkdir(exist_ok=True)
PARENT=R/'research_cache/actual_paired_stop_three_room';SUP=R/'research_cache/root_ancestor_following'
oldmodule='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedRoomThree'
module='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourAncestorFollowing'
oldname='actual196_q_sixteen_five_nine_swapped_r_five_four_paired_room_three'
name='actual196_q_sixteen_five_nine_swapped_r_five_four_ancestor_following'
def pin(b):
 if isinstance(b,str):b=b.encode()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def save(n,x):
 b=x.encode() if isinstance(x,str) else x;(D/n).write_bytes(b);return pin(b)
def J(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
inputs={'parent_source.lean.txt':PARENT/(oldmodule.split('.')[-1]+'.lean.txt'),'parent_audit.lean.txt':PARENT/'ImportedAudit.lean.txt','parent_construction.json':PARENT/'CONSTRUCTION.json','parent_endpoints.json':PARENT/'ENDPOINTS.json','accepted_inputs.json':SUP/'ACCEPTED_INPUTS.json','next_source.lean.txt':SUP/'MirroredNext.lean.txt','advance_source.lean.txt':SUP/'MirroredNineAdvance.lean.txt'}
for n,f in inputs.items():
 if not (I/n).exists():(I/n).write_bytes(f.read_bytes())
ps=(I/'parent_source.lean.txt').read_text();pa=(I/'parent_audit.lean.txt').read_text();pc=json.loads((I/'parent_construction.json').read_text());pm=json.loads((I/'parent_endpoints.json').read_text());accepted=json.loads((I/'accepted_inputs.json').read_text());nxt=(I/'next_source.lean.txt').read_text();adv=(I/'advance_source.lean.txt').read_text()
checks=[]
def C(n,x):
 assert x,n;checks.append(dict(name=n,passed=True))
C('entire current parent source pin',pin(ps)==pm['source']);C('entire current parent audit pin',pin(pa)==pm['audit'])
C('accepted next source exact',pin(nxt)==accepted['next_acceptance']['source'])
nine=next(x for x in accepted['nine_acceptance']['accepted'] if x['group']=='five_four_mirrored_nine_advance1')
C('accepted advance source exact',pin(adv)==nine['source'])
def result(s):return s.split(' :\n',1)[1].rsplit(' := by\n',1)[0].strip()
first=result(accepted['next_examples'][0]);second=result(nine['full_types'][0])
profile='let p := k+1\np<selected →\n('+first+') ∧\n(u p=9 → ('+second+')) ∧\n(u p=12 → selected≤p+2 ∧ (e p=4 → selected=p+1))'
definition='def FirstMirroredAncestorProfile (a e u : Nat → Nat) (A E L k selected : Nat) : Prop :=\n  '+profile+'\n\n'
pos=ps.index('theorem '+oldname);proofpos=ps.index(' := by\n',pos);oldhead=ps[pos:proofpos]
oldtail=pc['new_tail'];extra='FirstMirroredAncestorProfile (columnSum a A) (columnSum e E) u A E L k selected';newtail=oldtail+' ∧ '+extra
C('one original existential extension',oldhead.count(oldtail)==1)
head=oldhead.replace('theorem '+oldname,'theorem '+name,1).replace(oldtail,newtail)
C('whole public header inverse',head.replace('theorem '+name,'theorem '+oldname,1).replace(newtail,oldtail)==oldhead)
proof=ps[proofpos:ps.index('\n#print axioms',proofpos)]
previouscall='ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedTerminal.actual196_q_sixteen_five_nine_swapped_r_five_four_paired_terminal'
C('one previous parent application',proof.count(previouscall)==1);proof=proof.replace(previouscall,oldmodule.split('.')[-1]+'.'+oldname,1)
C('literal prefix proof removed only because parent now supplies room',proof.count(pc['proof_prefix_insertion'])==1);proof=proof.replace(pc['proof_prefix_insertion'],'',1)
newproof='''  obtain ⟨hStrict,pairCount,hStop,hTerminal,hRoom⟩ := hOldSelected selected hSelectedExit
  refine ⟨hStrict,pairCount,hStop,hTerminal,hRoom,?_⟩
  dsimp only [FirstMirroredAncestorProfile]
  intro hBefore
  have haAdm : Admissible A (columnSum a A) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-2)) a A ha
  have heAdm : Admissible E (columnSum e E) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he
  have hFirstRoom : (k+1)+2<E := by omega
  have hARoom : (k+1)+1<A := by omega
  have hSelectedCopy := hSelectedExit
  obtain ⟨_hSelectedLower,_hSelectedUpper,_hExit,_hPrevQ,_hQLow,_hQBack,
    _hSLow,_hSBack,_hZLow,_hZBack,hNine⟩ := hSelectedCopy
  have hQFirst : Q (k+1)=9 := hNine (k+1) (Nat.le_succ k) hBefore
  have hInletCopy := hInlet
  obtain ⟨_hUNine,_hTNine,_hRNine,_hQNine,hUB,hTB,hRB,hUL,hTL,hRL,
    hEValue,_hEL,hEB,hELNext,hAValue,hALNext,_hABit,_hACarry,_hAFormer,_hAFormerBit⟩ := hInletCopy
  have hFirst := physical_mirrored_incoming_next_profile
    (columnSum a A) (columnSum e E) u A E L k haAdm heAdm hu hEA hLE
    hag heg hae heu hcU hcT hcR (by omega)
    hEValue hEB hELNext hAValue hALNext hUL hUB hTL hTB hRL hRB hQFirst
  have hFirstCopy := hFirst
  obtain ⟨_hQFirst,hRows,_hELower,_hEUpper,_hFirstABit,_hFirstGamma,_hOldAliases,hCases⟩ := hFirstCopy
  refine ⟨hFirst,?_,?_⟩
  · intro hUNine
    have hAncestors :
        columnSum e E (k+1)=10 ∧
        columnSum a A (k+1)=7+9*carry (columnSum a A) (A-(k+1)) ∧
        carry (columnSum a A) ((k+1)+1)=carry (columnSum a A) (A-(k+1)) ∧
        carry (columnSum e E) (E-(k+1))=1 ∧ carry (columnSum e E) ((k+1)+1)=1 := by
      rcases hCases with h9 | h12a | h12b | h13 | h14
      · exact h9.2
      · have hBad := h12a.1; omega
      · have hBad := h12b.1; omega
      · have hBad := h13.1; omega
      · have hBad := h14.1; omega
    have hNineRows :
        T (k+1)=9 ∧ R (k+1)=9 ∧
        carry u (L-((k+1)+1))=1 ∧ carry T (L-((k+1)+1))=0 ∧
        carry R (L-((k+1)+1))=1 ∧ carry u ((k+1)+1)=0 ∧
        carry T ((k+1)+1)=1 ∧ carry R ((k+1)+1)=0 := by
      rcases hRows with h9 | h12 | h13 | h14
      · exact h9.2
      · have hBad := h12.1; omega
      · have hBad := h13.1; omega
      · have hBad := h14.1; omega
    obtain ⟨hE10,hA7,hANext,hEBOne,hENext⟩ := hAncestors
    obtain ⟨_hT9,_hR9,hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext⟩ := hNineRows
    exact physical_mirrored_nine_advance
      (columnSum a A) (columnSum e E) u A E L (k+1) haAdm heAdm hu hEA hLE
      hag heg hae heu hcU hcT hcR hARoom hE10 hEBOne hENext hA7 hANext
      hULNext hUBNext hTLNext hTBNext hRLNext hRBNext
  · intro hUTwelve
    have hAliases :
        (columnSum e E (k+1)=4 ∧ carry (columnSum e E) (E-(k+1))=0) ∨
        (columnSum e E (k+1)=13 ∧ carry (columnSum e E) (E-(k+1))=1) := by
      rcases hCases with h9 | h12a | h12b | h13 | h14
      · have hBad := h9.1; omega
      · exact Or.inl ⟨h12a.2.1,h12a.2.2.2.2.1⟩
      · exact Or.inr ⟨h12b.2.1,h12b.2.2.2.2.2.2.2.2.1⟩
      · have hBad := h13.1; omega
      · have hBad := h14.1; omega
    have hPrevious : columnSum e E ((k+1)-1)=8 := by
      simpa only [Nat.add_sub_cancel] using hEValue
    have hPreviousBack : carry (columnSum e E) (E-((k+1)-1))=0 := by
      simpa only [Nat.add_sub_cancel] using hEB
    exact physical_mirrored_twelve_exit_bound
      (columnSum e E) u E L (k+1) selected heAdm hu hLE heg heu hcU hcT hcR
      (Nat.succ_le_succ (Nat.zero_le k)) hFirstRoom hPrevious hELNext hPreviousBack
      hAliases hUTwelve hUL hUB hTL hTB hRL hRB hBefore
      (fun r hr hBeforeSelected => hNine r (by omega) hBeforeSelected)
'''
C('one final parent proof',proof.count(pc['new_final_proof'])==1);proof=proof.replace(pc['new_final_proof'],newproof,1)
opens=ps[ps.index('open DecimalDigits'):ps.index('theorem '+oldname)]
header='import '+oldmodule+'\nimport P196.Direct196Nongrowth.ElevenFiveFourMirroredNext\nimport P196.Direct196Nongrowth.ElevenFiveFourMirroredNineAdvance\n\n/- The actual thirteen-premise branch supplies the SAME ancestor rows and room. -/\nnamespace '+module+'\n'+opens+'open P196.Direct196Nongrowth.ElevenFiveFourMirroredNext\nopen P196.Direct196Nongrowth.ElevenFiveFourMirroredNineAdvance\n\n'
source=header+definition+head+proof+'\n#print axioms '+name+'\n\nend '+module+'\n'
expanded=re.sub(r'\b(a|e)\b',lambda m:'(columnSum '+m[0]+' '+('A' if m[0]=='a' else 'E')+')',profile)
oldext=pc['new_full_audit_extension'];C('old full extension is parenthesized existential',oldext.endswith(')'))
newext=oldext[:-1]+' ∧ ('+expanded+'))'
C('one complete audit extension',pa.count(oldext)==1);audit=pa.replace(oldmodule,module).replace(oldname,name).replace(oldext,newext)
C('whole audit inverse exact',audit.replace(newext,oldext).replace(module,oldmodule).replace(name,oldname)==pa)
C('expanded added predicate','FirstMirroredAncestorProfile' not in audit)
C('expanded old supplier profile','MirroredInletFourRows' not in audit)
C('same selected and pairCount returned','⟨hStrict,pairCount,hStop,hTerminal,hRoom,?_⟩' in proof)
C('no selected reselection','obtain ⟨hStrict,pairCount,hStop,hTerminal,hRoom⟩ := hOldSelected selected hSelectedExit' in proof)
C('no private theorem','private theorem' not in source)
C('no proof bypass',not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',source+'\n'+audit))
sp=save(module.split('.')[-1]+'.lean.txt',source);ap=save('ImportedAudit.lean.txt',audit)
example=audit[audit.index('example\n'):audit.index('\n#print axioms')].strip()+'\n';arguments=['t','d','L','hd','hL','hp','hcU','hcT','hcR','hcQ','hcS','hcZ','hpal']
meta=dict(schema='p196-actual13-first-ancestor-following-v1',module=module,source=sp,audit=ap,imports=[oldmodule,'P196.Direct196Nongrowth.ElevenFiveFourMirroredNext','P196.Direct196Nongrowth.ElevenFiveFourMirroredNineAdvance'],full_endpoint_count=1,endpoints=[dict(name=name,fully_qualified_name=module+'.'+name,argument_count=13,argument_names=arguments,source_type=head.split('theorem '+name,1)[1].strip(),audit_example=example,full_expanded_type=example)],status='SOURCE_ONLY_PENDING_REVIEW_AND_ORIGINAL')
save('ENDPOINTS.json',J(meta));save('CONCLUSION_DELTA.json',J(dict(oldmodule=oldmodule,module=module,parent_source=pin(ps),parent_audit=pin(pa),old_tail=oldtail,new_tail=newtail,old_full_audit_extension=oldext,new_full_audit_extension=newext,added_profile=profile,expanded_profile=expanded,source_header_inverse_exact=True,audit_inverse_exact=True,new_domain_premises=0,selected_rechosen=False,pairCount_rechosen=False)))
save('PROOF.md','# Actual first mirrored ancestor following\n\nThe complete thirteen-premise parent, terminal classification and stronger room are retained for the same witness. If the first incoming column k+1 precedes the same selected exit, accepted MirroredNext gives every correlated A/E/U case. The U9 branch invokes accepted MirroredNineAdvance at k+1, retaining both E8/A1 and exceptional E17/A9 alternatives. The U12 branch invokes accepted TwelveExitBound with room derived from the same paired stop, forcing selected at most k+3; E(k+1)=4 forces selected=k+2. No terminal-equality case or later paired-stop branch is excluded. No uniform ancestor return is asserted.\n')
save('AUTHOR_REVIEW.json',J(dict(schema='p196-actual13-first-ancestor-author-review-v1',status='PASS_SOURCE_DATA_PENDING_NATIVE',checks=checks,check_count=len(checks),full_endpoints=1,argument_counts=[13],source=sp,audit=ap,new_native=0,old_native=0)))
save('build_source.py',Path(__file__).read_bytes())
packet=dict(schema='p196-complete-source-packet-v1',status='SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW_AND_NATIVE',module=module,source_path=module.split('.')[-1]+'.lean.txt',audit_path='ImportedAudit.lean.txt',source=sp,audit=ap,full_endpoint_count=1,endpoint_argument_counts=[13],files={})
for f in sorted(D.rglob('*')):
 if f.is_file() and f.name not in ['SOURCE_PACKET.json','SOURCE_PACKET_PIN.json','REPRODUCTION.json']:
  b=f.read_bytes();packet['files'][f.relative_to(D).as_posix()]=dict(**pin(b),content=b.decode())
pp=save('SOURCE_PACKET.json',J(packet));save('SOURCE_PACKET_PIN.json',J(pp));print(J(dict(module=module,source=sp,audit=ap,packet=pp,author_checks=len(checks),new_native=0)))
