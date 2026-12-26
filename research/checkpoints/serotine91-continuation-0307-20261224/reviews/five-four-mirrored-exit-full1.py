#!/usr/bin/env python3
"""Independent source/API/full-type review. No Lean or controller execution."""
from pathlib import Path
import hashlib,json,re

B=Path('/workspace/scratch/ab208c869d0b/research_cache')
HERE=B/'verification_route/u5_q4_mirrored_exit_review'
checks=[]
def pin(raw):
    b=raw.encode() if isinstance(raw,str) else raw
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def ck(name,value,evidence=None):
    assert value,name
    row={'name':name,'passed':True}
    if evidence is not None:row['evidence']=evidence
    checks.append(row)
def header(s,name,kind='theorem'):
    start=s.index(kind+' '+name)
    return s[start:s.index(' := by',start)]
def split_type(s):
    level=0
    for i,c in enumerate(s):
        if c in '([{':level+=1
        elif c in ')]}':level-=1
        elif c==':' and level==0:return s[:i].rstrip(),s[i+1:].strip()
    raise AssertionError('No top-level type colon')
def split_top(s,symbol):
    level=0;start=0;out=[]
    for i,c in enumerate(s):
        if c in '([{':level+=1
        elif c in ')]}':level-=1
        elif c==symbol and level==0:out.append(s[start:i].strip());start=i+1
        assert level>=0
    assert level==0
    return out+[s[start:].strip()]
def definition(s,name):
    start=s.index('def '+name)
    end=re.search(r'^\s*(?:def |private theorem |theorem |#print|end )',s[start+4:],re.M)
    return s[start:start+4+end.start()].rstrip()+'\n'

raw=(B/'five_four_mirrored_exit/SOURCE_PACKET.json').read_text();packet=json.loads(raw)
f={n:v['content'] for n,v in packet['files'].items()}
ck('Immutable complete packet identity',pin(raw)=={'bytes':249691,'sha256':'48a258b51ef27509ae06283fa77b6de84d0c1738095624a655e1c6c84e333c16','git_blob':'01fb5230c64071d1f708695d5654e5dfa8dcd3fd'})
ck('Twenty complete text bodies',len(f)==20)
for name,body in f.items():
    for k,v in pin(body).items():ck('File '+name+' '+k,packet['files'][name][k]==v)
ck('Exactly one public full endpoint',packet['full_endpoint_count']==1)
ck('Source-only packet claims no new native',packet['new_native_runs']==0)

MODULE='P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourMirroredExit'
PARENT='P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing'
MIRROR='P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep'
NEW='same_rows_five_four_nine_has_mirrored_exit'
OLD='same_rows_five_following_four_or_nine'
EXIT='mirrored_nine_run_has_first_exit'
s=f['ElevenSixFourteenSwappedRFiveFourMirroredExit.lean.txt'];audit=f['ImportedAudit.lean.txt']
parent=f['context/FiveFourFollowing.r1.lean.txt'];mirror=f['context/MirroredNineTailStep.accepted.lean.txt']
meta=json.loads(f['ENDPOINTS.json']);parent_meta=json.loads(f['context/FiveFourFollowing.ENDPOINTS.json'])
prov=json.loads(f['PROVENANCE.json']);construction=json.loads(f['CONSTRUCTION.json'])
for label,body,expected_bytes,sha in [
 ('New source',s,5572,'c0358e1ef8510df035e9b635dbdaea577c85650ea7f63488ef283ffb7ad88d1f'),
 ('New full1 audit',audit,9007,'5d5bd9f2320fac5ec5dfb0bb96ee3d28dc08d2f34e5bfa0276517666d9842869'),
 ('Q4 parent R1',parent,23527,'31d8ea7c860e2261379e278481f045069f03a056ccc0aaa65d7a9784b8ac99db'),
 ('Accepted MirroredNineTailStep',mirror,13187,'152072307dd2ae7a9f0f7d0e016051362b1b6837d3e684be66c7dd3d48efd3f2')]:
    ck(label+' byte count',pin(body)['bytes']==expected_bytes)
    ck(label+' full SHA256',pin(body)['sha256']==sha)
ck('Parent equals previously reviewed local R1 source',parent==(B/'five_q_two_four/revisions/r1/ElevenSixFourteenSwappedRFiveFourFollowing.lean.txt').read_text())
ck('Parent metadata equals previously reviewed local metadata',f['context/FiveFourFollowing.ENDPOINTS.json']==(B/'five_q_two_four/revisions/r1/ENDPOINTS.json').read_text())
prior_raw=f['context/FiveFourFollowing.verification_source_r1_review.json'];prior=json.loads(prior_raw)
ck('Raw307+24 review is exact immutable artifact',pin(prior_raw)['git_blob']=='b2b765036ac88492fe911f03c6a81e8450a81391')
ck('Raw prior review equals independently retained local report',prior_raw==(B/'verification_route/u5_q4_source_review/verification_source_r1_review.json').read_text())
ck('Prior review binds exact parent source',prior['source']==pin(parent))
ck('Prior review is307 checks plus24 findings',prior['check_count']==307 and prior['mathematical_finding_count']==24)
ck('Parent authorship is Direct, reviewer is verification_route',prior['source_author']=='direct196_frontier' and prior['reviewer']=='verification_route')
parent_audit=(B/'five_q_two_four/revisions/r1/ImportedAudit.lean.txt').read_text()
ck('Complete parent full1 audit is exact8508 bytes',pin(parent_audit)==prior['audit'])
ck('Parent audit reconstructs from its frozen metadata',parent_meta['audit_header']+'\n'.join(parent_meta['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in parent_meta['endpoints'])==parent_audit)

ledger_raw=f['context/MirroredNineTailStep.original-ledger.json'];ledger=json.loads(ledger_raw)
ck('Original accepted mirror ledger exact full raw identity',pin(ledger_raw)==prov['accepted_mirror_ledger'])
ck('Ledger equals previously held original custody',ledger_raw==(B/'original_mirrored_nine_r1_30595/original_intake_ledger.json').read_text())
ck('Accepted mirror source equals held genuine original source',mirror==(B/'original_mirrored_nine_r1_30595/actual-files/P196/Direct196Nongrowth/Q1127161716MirroredNineTailStep.lean').read_text())
desc=ledger['accepted_import']
ck('Original acceptance status is retained',desc['status']=='READY_ORIGINAL_ACCEPTANCE')
ck('Genuine mirror carrier matches exact provenance',ledger['actual_acceptance']['carrier']==prov['accepted_mirror_carrier']=='778ecd9378b6e498afc18a7f20ad2d760a473aa1')
ck('Genuine mirror run matches exact provenance',str(ledger['actual_acceptance']['workflow_run'])==prov['accepted_mirror_run']=='51849564049')
ck('Accepted original full2 scope retained in ledger',ledger['scope']['per_module_endpoint_counts']==[2] and ledger['scope']['new_native_processes']==3)
ck('Mirror source full bytes match accepted import descriptor',desc['source']['bytes']==len(mirror.encode()) and desc['source']['sha256']==pin(mirror)['sha256'])
ck('Mirror source raw original blob identity matches',ledger['independent_intake']['raw_pins']['actual-files/P196/Direct196Nongrowth/Q1127161716MirroredNineTailStep.lean']['gitblob']==pin(mirror)['git_blob'])
ck('Both exact accepted endpoint types remain available',len(desc['expected_type_examples'])==len(desc['expected_endpoints'])==2)
for i,name in enumerate(['growth_two_nongrowths_mirrored_nine_tail_step',EXIT]):
    h=header(mirror,name)
    original_example=desc['expected_type_examples'][i].split(' := by',1)[0]
    ck('Accepted full type '+name+' equals actual source header',h.replace('theorem '+name,'example',1)==original_example)

api_raw=f['context/API_LOOKUP_PACKET.json'];api=json.loads(api_raw)
ck('Exact author cached API lookup packet is preserved',pin(api_raw)['git_blob']==prov['api_lookup_packet']=='9d9bf396cf9ecd00cac0c78d7f4d5a5b7dea19bb')
ck('API lookup has zero native/ref actions',api['native_runs']==api['ref_mutations']==0)
for name,v in api['files'].items():
    for k,value in pin(v['content']).items():ck('Cached API file '+name+' '+k,v[k]==value)

old_head=header(parent,OLD);new_head=header(s,NEW);exit_head=header(mirror,EXIT)
old_params,old_result=split_type(old_head);new_params,new_result=split_type(new_head)
ck('Complete public parameter block is retained byte-exact',new_params.replace(NEW,OLD,1)==old_params)
ck('Author construction has exact public parent header',construction['parent_public_type']==old_head)
ck('Author construction has exact new public header',construction['new_public_type']==new_head)
exit_params,exit_result=split_type(exit_head)
ck('Full accepted finite-exit result is retained in documentary body',f['ACCEPTED_EXIT_BODY.lean.txt'].strip()==exit_result)
mapping={'q':'Q','i':'k','s':'S','t':'Z','j':'t','k':'p'}
ck('Alpha map is injective',len(set(mapping.values()))==len(mapping))
alpha=re.sub(r'\b(?:q|i|s|t|j|k)\b',lambda m:mapping[m[0]],exit_result)
inverse={v:k for k,v in mapping.items()}
restored=re.sub(r'\b(?:Q|k|S|Z|t|p)\b',lambda m:inverse[m[0]],alpha)
ck('Simultaneous alpha-renaming is exactly reversible',restored==exit_result)
ck('Entire renamed accepted exit body matches frozen309 bytes',f['ALPHA_EXIT_BODY.lean.txt'].strip()==alpha)
ck('Recorded alpha map equals independently applied map',construction['simultaneous_rename']==mapping)
expected_alpha='''let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    ∃ t, k≤t ∧ t<L ∧ (Q t=10 ∨ Q t=11 ∨ Q t=14) ∧
      Q (t-1)=9 ∧ carry Q t=0 ∧ carry Q (L-(t-1))=1 ∧
      carry S t=1 ∧ carry S (L+1-t)=0 ∧
      carry Z t=1 ∧ carry Z (L+1-t)=0 ∧
      (∀ p, k≤p → p<t → Q p=9)'''
ck('Independent accepted-result specification matches alpha body',alpha==expected_alpha)
placed='let S := nextColumns Q L\n      let Z := nextColumns S (L+1)\n      ∃ t, k≤t ∧ t<L ∧ (Q t=10 ∨ Q t=11 ∨ Q t=14) ∧\n        Q (t-1)=9 ∧ carry Q t=0 ∧ carry Q (L-(t-1))=1 ∧\n        carry S t=1 ∧ carry S (L+1-t)=0 ∧\n        carry Z t=1 ∧ carry Z (L+1-t)=0 ∧\n        (∀ p, k≤p → p<t → Q p=9)'
added='''    (let Q := nextColumns (nextColumns (nextColumns u L) L) L
     let j := (i+1)+1
     let m := j+1
     let k := m+1
     Q j=4 → Q m=9 →
     ('''+placed+'))'
ck('Complete additional conditional equals exact specification',f['ADDED_CONCLUSION.lean.txt'].strip()==added.strip())
ck('Full parent conjunction is retained as first whole component',new_result=='('+old_result+') ∧\n'+added)
ck('New public conclusion contains exactly one exit existential',new_result.count('∃ t,')==1)
ck('No stronger center bound appears in new exit conclusion',not re.search(r'\bt\s*[<≤]\s*A',added))
ck('No new center-position premise is added',new_params.replace(NEW,OLD,1)==old_params)
ck('Exit bounds are only the accepted k≤t and t<L',alpha.count('k≤t')==1 and alpha.count('t<L')==1)
out_parts=split_top(alpha.split('∃ t,',1)[1].strip(),'∧')
ck('Full accepted exit result has eleven outer fields',len(out_parts)==11)
expected_fields=['k≤t','t<L','(Q t=10 ∨ Q t=11 ∨ Q t=14)','Q (t-1)=9',
 'carry Q t=0','carry Q (L-(t-1))=1','carry S t=1','carry S (L+1-t)=0',
 'carry Z t=1','carry Z (L+1-t)=0','(∀ p, k≤p → p<t → Q p=9)']
for i,want in enumerate(expected_fields):ck('Selected exit complete field '+str(i),out_parts[i]==want)
ck('Exactly six actual carry fields remain in selected witness',sum(x.startswith('carry ') for x in out_parts)==6)
ck('Prefix predicate is retained with the SAME selected t',out_parts[-1]=='(∀ p, k≤p → p<t → Q p=9)')

proof=s[s.index(' := by',s.index('theorem '+NEW)):s.index('\n#print axioms ',s.index('theorem '+NEW))].rstrip()
ck('Frozen public proof body equals actual source',proof==f['PUBLIC_PROOF.lean.txt'].rstrip())
call_args='a e u A E L i ha he hu hAE hEL hag heg hae heu\n    hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile'
ck('Parent receives every original exact argument','have hParent := '+OLD+'\n    '+call_args in proof)
ck('Entire hParent is returned directly','refine ⟨hParent, ?_⟩' in proof)
ck('The same Q4 guard selects the exact parent next profile','have hNext := hParent.2.2 hFour' in proof)
ck('Exact current-row sequence uses only the same u and L',all(x in proof for x in [
 'let T := nextColumns u L','let R := nextColumns T L','let Q := nextColumns R L',
 'let S := nextColumns Q L','let Z := nextColumns S (L+1)']))
ck('Indices are exactly j=i+2, m=j+1, k=m+1',all(x in proof for x in ['let j := (i+1)+1','let m := j+1','let k := m+1']))
ck('Only Q_j4 and Q_m9 are new conditional hypotheses','intro hFour hNine' in proof)
ck('Parent next profile destructuring retains m<A and FourTailPoint',
 'obtain ⟨hmA,_hmL,_hQFour,_hUL,_hUB,_hTL,_hTB,_hRL,_hRB,hTail,_hRemaining⟩ := hNext' in proof)
ck('Room lemma derives k<L from existing m<A',
 header(s,'next_room','private theorem')=='private theorem next_room (A E L m : Nat)\n    (hAE : E=A+1) (hEL : L=E+1) (hm : m<A) : m+1<L')
ck('Room application supplies same A/E/L/m','have hk : k<L := next_room A E L m hAE hEL hmA' in proof)
ck('Lower k bound is internally derived','exact Nat.succ_le_succ (Nat.zero_le m)' in proof)
ck('Index predecessor helper is exact Nat successor identity',
 header(s,'next_predecessor','private theorem')=='private theorem next_predecessor (m : Nat) : (m+1)-1=m')
ck('Definitional k predecessor equality is exact','have hIndex : k-1=m := next_predecessor m' in proof)

tail=definition(parent,'FourTailPoint').split(' : Prop :=\n',1)[1]
tail_parts=split_top(tail[tail.index('    (q i='):].strip(),'∧')
ck('FourTailPoint has exact seven-field outer shape',len(tail_parts)==7)
ck('Parent generic S next carry is the third field',tail_parts[2]=='carry s (i+1)=1')
ck('Final parent tail field is the Q=9 implication',tail_parts[-1].startswith('(q i=9 →'))
nine_parts=split_top(tail_parts[-1][1:-1].split('→',1)[1].strip(),'∧')
ck('Q9 tail implication has nine exact fields',len(nine_parts)==9)
expected_nine=['carry q (L-(i+1))=1','carry q (L-i)=1','carry q (i+1)=0','s i=14',
 'carry s (L+1-(i+1))=0','carry t (L+1-(i+1))=0','t i=9','r i=9','carry t (i+1)=1']
for i,want in enumerate(expected_nine):ck('Exact parent Q9 tail field '+str(i),nine_parts[i]==want)
ck('Actual Q9 implication is applied to the same Q_m value',
 'obtain ⟨_hQNextBack,hQBack,hQL,_hSAt,hSB,hZB,_hZAt,_hWAt,hZL⟩ :=\n    hNinePoint hNine' in proof)
six_inputs=[('Q low','change carry Q k=0 at hQL'),('Q previous reflected','change carry Q (L-m)=1 at hQBack'),
 ('S low','change carry S k=1 at hSL'),('S reflected','change carry S (L+1-k)=0 at hSB'),
 ('Z low','change carry Z k=1 at hZL'),('Z reflected','change carry Z (L+1-k)=0 at hZB')]
for label,text in six_inputs:ck('Exact accepted entry '+label+' cut',text in proof)
ck('Predecessor value is transported with exact k-1=m','simpa only [hIndex] using hNine' in proof)
ck('Q predecessor reflected cut is transported with exact k-1=m','simpa only [hIndex] using hQBack' in proof)
for line in ['change carry T L=0 at hT0','change carry R L=0 at hR0','change carry Q L=1 at hQg',
 'change carry S (L+1)=0 at hS0','change carry Z (L+1)=0 at hZ0',
 'change ∀ p, p<L+1 → nextColumns Z (L+1) p≤9 at hSmall']:
    ck('Exact clock/size alias '+line,line in proof)
for name,row,clock,admiss in [('U','u','hU0','hu'),('T','T','hT0','adT'),('R','R','hR0','adR')]:
    ck('Same '+name+' nongrowth width',f'have w{name} : nextWidth {row} L=L := by simp [nextWidth,{clock}]' in proof)
    ck('Same '+name+' next admissibility',f'simpa only [w{name}] using NormalizationBridge.admissible_next {row} L {admiss}' in proof)
ck('All clocks normalized before derived widths',proof.index('change carry Z (L+1)=0')<proof.index('have wU'))
accepted_call='''exact Q1127161716MirroredNineTailStep.mirrored_nine_run_has_first_exit
    Q L k adQ hk0 hk hQg hS0 hZ0 hPrevious hQL hPreviousBack
    hSL hSB hZL hZB
    (fun p hp => hSmall p (Nat.lt_trans hp (Nat.lt_succ_self L)))'''
ck('Complete accepted API application matches all argument positions',accepted_call in proof)
ck('Accepted finite exit is returned directly without selecting a new witness',proof.rstrip().endswith(accepted_call))
ck('Finite-exit theorem is called exactly once',proof.count('Q1127161716MirroredNineTailStep.mirrored_nine_run_has_first_exit')==1)
ck('New proof never invokes the pointwise endpoint separately','growth_two_nongrowths_mirrored_nine_tail_step' not in proof)
ck('Global W-small is restricted to exact accepted j<L domain',
 '(fun p hp => hSmall p (Nat.lt_trans hp (Nat.lt_succ_self L)))' in proof)

old_example=parent_meta['type_examples'][0].split(' := by',1)[0]
old_exparams,old_exresult=split_type(old_example)
args='a e u A E L i ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile'
example=old_exparams+' :\n    ('+old_exresult+') ∧\n'+added+' := by\n  exact '+MODULE+'.'+NEW+' '+args+'\n'
options='set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n'
prefix='import '+MODULE+'\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\n'+options+'\n'
axiom='#print axioms '+MODULE+'.'+NEW+'\n'
ck('Independent complete expanded audit reconstruction is exact9007 bytes',prefix+example+'\n'+axiom==audit)
ck('Entire original expanded public premise block remains exact',example.startswith(old_exparams+' :\n'))
ck('Entire old expanded parent result remains first component','    ('+old_exresult+') ∧\n'+added in example)
ck('Metadata includes exact complete new example',meta['type_examples']==[example])
ck('Metadata exact audit prefix',meta['audit_header']==prefix)
ck('Native batched renderer reproduces exact full1',meta['audit_header']+'\n'.join(meta['type_examples'])+'\n'+axiom==audit)
ck('Canonical full1 renderer reproduces exact full1',meta['audit_header']+example.rstrip()+'\n\n'+axiom==audit)
for label,body in [('source',s),('audit',audit)]:
    ck('Metadata '+label+' exact byte/hash pins',all(meta[label][k]==v for k,v in pin(body).items()))
ck('Both endpoint lists bind exact new theorem',meta['endpoints']==[MODULE+'.'+NEW])
ck('Construction full old expanded type is exact',construction['parent_expanded_type']==old_example)
ck('Construction full new expanded type is exact',construction['new_expanded_type']==example.split(' := by',1)[0])
output_def=definition(parent,'FiveFourOutputProfile').split(' : Prop :=\n',1)[1].rstrip()
ck('All seven supplied parent rows remain literal in expanded audit',output_def in audit)
rows=split_top(output_def[output_def.index('  (('):].split(') ∧\n  (u m=5',1)[0].strip()[1:] , '∨')
ck('Exactly seven original parent alternatives retained',len(rows)==7)
for i,row in enumerate(rows):ck('Parent complete Q4 row '+str(i)+' retained',row in audit)
ck('Entire E/A incoming alias suffix remains exact',
 'e m=u m+5 ∧ carry e m=0 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1 ∧\n  carry a m=1 ∧ a m=u m+9*carry a (A-m) ∧\n  carry a (m+1)=carry a (A-m) ∧ carry a (A-m)≤1' in audit)
for name in ['FiveFollowingProfile','FiveNineReturnProfile','FiveFourNextProfile','FourTailPoint','FiveFourOutputProfile','NineRunState','OrdinaryNinePorts','OrdinaryNineStepProfile']:
    ck('Expanded new type contains no opaque '+name,not re.search(r'\b'+name+r'\b',example))
ck('Exact two source imports',re.findall(r'^import (\S+)$',s,re.M)==[PARENT,MIRROR])
ck('Metadata imports equal actual source',meta['imports']==[PARENT,MIRROR])
ck('Audit imports only new module',re.findall(r'^import (\S+)$',audit,re.M)==[MODULE])
ck('One public theorem',len(re.findall(r'^theorem ',s,re.M))==1)
ck('Two private natural-index helpers',len(re.findall(r'^private theorem ',s,re.M))==2)
ck('No new opaque profile definition',not re.search(r'^def ',s,re.M))
ck('Exactly one full expanded example',len(re.findall(r'^example\b',audit,re.M))==1)
for label,body in [('source',s),('audit',audit)]:
    ck(label+' exactly one correct public axiom directive',re.findall(r'^#print axioms (\S+)$',body,re.M)==[MODULE+'.'+NEW])
    ck(label+' standard fixed options',re.findall(r'^set_option (.+)$',body,re.M)==options.strip().replace('set_option ','').splitlines())
    ck(label+' no proof bypass',not re.search(r'\b(sorry|admit|unsafe|native_decide|run_tac|elab)\b|^\s*axiom\s|#eval\b|#reduce\b',body,re.M))
    ck(label+' no linter weakening','linter.' not in body)
ck('No enumeration or new scalar case search',not re.search(r'\b(interval_cases|fin_cases|decide|by_cases)\b',s))
ck('Provenance explicitly declares no native/ref/assignment execution',all(prov[k]==0 for k in ['new_native_runs','old_native_runs','ref_mutations','assignment_searches']))
ck('Parent pre-native status is not promoted by this consumer',prov['parent_native_acceptance'] is False)

findings=[
 {'id':'scope','result':'PASS','text':'Direct authored this new consumer. The independent review reuses the exact prior Q4 R1 review307+24, plus the already accepted MirroredNineTailStep original ledger. No old native replay or source acceptance is inferred from an object existing locally.'},
 {'id':'whole_parent','result':'PASS','text':'Every public parameter, current row, growth/nongrowth clock, W-small premise, hBefore, and FiveFollowingProfile remains byte-exact. The entire original conclusion is the first component of the new conjunction, returned as hParent.'},
 {'id':'all_rows','result':'PASS','text':'The complete seven-row Q4 following profile survives, with all actual reflected cuts and E/A aliases. The added theorem is conditional on the same Q_j=4 and Q_m=9; other parent rows are not excluded or modified.'},
 {'id':'entry_index','result':'PASS','text':'The indices are exactly j=(i+1)+1, m=j+1, k=m+1. Existing m<A plus E=A+1 and L=E+1 imply k<L. The proof adds no m<A/2 or t<A/2 premise.'},
 {'id':'predecessor','result':'PASS','text':'The natural identity (m+1)-1=m gives the exact predecessor Q_(k-1)=9 and reflected cut Q at L-(k-1). This preserves the accepted API previous-column indexing; it does not substitute L-k.'},
 {'id':'six_cuts','result':'PASS','text':'From the same FourTailPoint Q9 branch, the accepted entry cuts are Q_low(k)=0, Q_back(L-(k-1))=1, S_low(k)=1, S_back(L+1-k)=0, Z_low(k)=1, Z_back(L+1-k)=0. All six are supplied in the accepted API order.'},
 {'id':'s_low','result':'PASS','text':'S_low(k)=1 is the unconditional third field of FourTailPoint at m. The other five entry cuts come from its Q_m=9 conditional. No cut is borrowed from a different branch or row.'},
 {'id':'admissibility','result':'PASS','text':'The three nongrowth clocks give width L for U→T→R→Q. The actual Q admissibility is derived through three existing admissible_next applications, using the same original u.'},
 {'id':'clocks','result':'PASS','text':'Q growth plus S/Z nongrowth are normalized to the exact local aliases before the call. Widths remain L for Q and L+1 for S/Z; no nested nextColumns state is replaced with an unrelated one.'},
 {'id':'global_small','result':'PASS','text':'The accepted finite-exit API requires W_p≤9 for p<L. The original W-small premise covers p<L+1, so the explicit Nat.lt_trans restriction supplies the required domain without a new premise.'},
 {'id':'accepted_type','result':'PASS','text':'Both genuine original Mirror full2 type examples match the source headers. The finite-exit result is copied completely and transformed only by a simultaneous injective alpha-renaming with exact inverse.'},
 {'id':'same_exit','result':'PASS','text':'The final exact call returns the accepted existential directly. The same selected t satisfies k≤t<L, Q_t∈{10,11,14}, predecessor Q_(t-1)=9, every one of the six carry fields, and the full interval prefix certificate.'},
 {'id':'firstness','result':'PASS','text':'The interval statement ∀p, k≤p→p<t→Q_p=9 is retained with the same t. Since the terminal value is10,11,or14, this is precisely the accepted first non-nine exit from starting position k; no new witness selection occurs.'},
 {'id':'no_center_bound','result':'PASS','text':'The added exit result asserts t<L only. It contains no t<A/2, t≤A/2, or corresponding extra assumption. Existing center statements inside the complete retained parent are historical parent facts, not an added bound on t.'},
 {'id':'expanded_audit','result':'PASS','text':'The entire already expanded parent premise block and conclusion are reused literally. The complete accepted exit body is explicit. Independent construction matches all9007 audit bytes with no opaque parent predicate left in the example.'},
 {'id':'renderers','result':'PASS','text':'Both batched and canonical full1 audit renderers are byte-exact. The new source and audit each print only the new public endpoint axioms; no expected checker result is fabricated.'},
 {'id':'proof_scope','result':'PASS','text':'The consumer introduces only two elementary index lemmas and one public theorem. It contains no scalar search, inverse enumeration, complete-word realization, new predecessor assumption, admitted proof, native decision escape, or linter relaxation.'},
 {'id':'limitations','result':'PASS','text':'Review is static source/API/full-type validation only. The running Q4 diagnostic remains Root-owned, and this new consumer has not been compiled here. Root remains sole original provider-artifact collector; no archive download or original native work was repeated.'}
]
report={'schema':'serotine91-five-four-mirrored-exit-independent-source-review-v1',
 'status':'PASS_FULL_PARENT_ACCEPTED_MIRROR_API_SAME_FIRST_EXIT_FULL1_NO_NATIVE',
 'reviewer':'verification_route','source_author':'direct196_frontier','module':MODULE,'endpoint':MODULE+'.'+NEW,
 'packet':pin(raw),'source':pin(s),'audit':pin(audit),'metadata':pin(f['ENDPOINTS.json']),
 'parent':{'source':pin(parent),'audit':pin(parent_audit),'prior_review':pin(prior_raw),'checks':307,'findings':24,'canonical_acceptance_reasserted':False},
 'accepted_mirror':{'source':pin(mirror),'ledger':pin(ledger_raw),'carrier':ledger['actual_acceptance']['carrier'],
     'workflow_run':ledger['actual_acceptance']['workflow_run'],'complete_finite_exit_api':exit_head,
     'full_original_type_examples_match':True,'new_intake_or_replay_performed':False},
 'new_public_header':new_head,'complete_expanded_type_example':example,'parent_full_result_pin':pin(old_result),
 'accepted_exit_result':exit_result,'simultaneous_alpha_map':mapping,'new_exit_result':alpha,
 'selected_exit_fields':out_parts,'new_t_half_width_bound':False,
 'check_count':len(checks),'checks':checks,'mathematical_finding_count':len(findings),'findings':findings,
 'compiler_executions':0,'checker_executions':0,'generated_controller_executions':0,'author_builder_executed':False,
 'old_native_rebuilds':0,'original_provider_archive_downloads':0,'ref_mutations':0,'canonical_acceptance_claimed':False,
 'program':pin(Path(__file__).read_bytes())}
HERE.mkdir(parents=True,exist_ok=True);out=HERE/'verification_source_review.json'
out.write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),'report':pin(out.read_bytes()),'program':report['program']}))
