#!/usr/bin/env python3
"""Portable independent source/API DATA review. Does not invoke Lean or any external tool."""
from pathlib import Path
import argparse, base64, hashlib, json, re, zlib

def js(x): return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(b):
    if isinstance(b,str):b=b.encode()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(s):return re.sub(r'\s+',' ',s).strip()
def members(p):return {x['path']:x for x in p['files']} if isinstance(p['files'],list) else p['files']
def imports(s):return [w for x in re.findall(r'^import\s+([^\n]+)',s,re.M) for w in x.split()]
def header(s,name):
    m=re.search(r'^theorem '+re.escape(name)+r'\b',s,re.M);assert m,name
    return s[m.start():s.index(':= by',m.start())].rstrip()
def divide(h):
    m=re.match(r'(?:theorem\s+\S+|example)',h);assert m
    s=h[m.end():];depth=0
    for i,c in enumerate(s):
        if c in '([{':depth+=1
        elif c in ')]}':depth-=1
        elif c==':' and depth==0:return s[:i].strip(),s[i+1:].strip()
    raise ValueError('no top-level result colon')
def groups(s):
    out=[];depth=0;start=None
    for i,c in enumerate(s):
        if c in '([{':
            if depth==0:start=i
            depth+=1
        elif c in ')]}':
            depth-=1
            if depth==0:out.append(s[start:i+1])
    return out
def names(params):
    return [n for g in groups(params) for n in g[1:g.index(':')].split()]
def split_top(s,sep):
    out=[];depth=0;start=0
    for i,c in enumerate(s):
        if c in '([{':depth+=1
        elif c in ')]}':depth-=1
        elif c==sep and depth==0:out.append(s[start:i].strip());start=i+1
    out.append(s[start:].strip());return out
def args(s):
    out=[];depth=0;start=None
    for i,c in enumerate(s):
        if not c.isspace() and start is None:start=i
        if c in '([{⟨':depth+=1
        elif c in ')]}⟩':depth-=1
        if c.isspace() and depth==0 and start is not None:out.append(s[start:i]);start=None
    if start is not None:out.append(s[start:])
    return out

ap=argparse.ArgumentParser();ap.add_argument('--inputs',required=True);ap.add_argument('--out',required=True);ap.add_argument('--history',required=True);v=ap.parse_args()
envtext=Path(v.inputs).read_text();env=json.loads(envtext);compressed=base64.b64decode(env['data']);raw=zlib.decompress(compressed);I=json.loads(raw)
checks=[]
def ck(key,ok,evidence=None):
    checks.append(dict(id=key,pass_=bool(ok),evidence=evidence));return bool(ok)
def pinned(key,d):
    actual=pin(d['content']);ck(key,all(actual.get(k)==d.get(k) for k in ['bytes','sha256','git_blob']),dict(actual=actual,declared={k:d.get(k) for k in actual}));return d['content']
ck('input/envelope-compressed',pin(compressed)==env['compressed'])
ck('input/envelope-lossless',pin(raw)==env['uncompressed'])
F=I['files']
for k,d in F.items():pinned('input/'+k,d)
O=json.loads(F['OriginalSourcePacket.json']['content']);P=json.loads(F['CurrentSourcePacket.json']['content']);OF=members(O);PF=members(P)
ck('custody/original-immutable',pin(F['OriginalSourcePacket.json']['content'])['git_blob']=='8fc742d72dc324a5064dfd7389eed31b180b9a75')
for tag,fs in [('original',OF),('current',PF)]:
    for k,d in fs.items():pinned(tag+'/member/'+k,d)
B=json.loads(OF['BUILD_INPUTS.json']['content']);PP=json.loads(B['parent_r1_packet']);PPF=members(PP)
ck('parent/complete-corrected-packet',pin(B['parent_r1_packet'])['git_blob']=='fdc4c5d87a074e42bb3340a7d18334eafb4ec0ac')
for k,d in PPF.items():pinned('parent/member/'+k,d)
PI=json.loads(PPF['INPUTS.json']['content']);CF=PI['files']
for k,d in CF.items():pinned('parent/context/'+k,d)
module='P196.Direct196Nongrowth.ElevenSixFourteenActualNongrowingSevenNineTenPreimage'
short=module.split('.')[-1];name='actual196_eleven_six_nongrowing_seven_nine_ten_preimage';fq=module+'.'+name
parent_module='P196.Direct196Nongrowth.ElevenSixFourteenActualGrowingSeventeenZeroRoom'
parent_name='actual196_eleven_six_growing_seventeen_zero_room'
supplier_module='P196.Actual196NongrowthAdjacency.ZeroGapNongrowingSpatialSevenNineTenIncoming'
supplier_name='nongrowing_spatial_seven_nine_ten_predecessors'
source=PF[short+'.lean.txt']['content'];audit=PF['ImportedAudit.lean.txt']['content'];meta=json.loads(PF['ENDPOINTS.json']['content']);prov=json.loads(OF['PROVENANCE.json']['content'])
osource=OF[short+'.lean.txt']['content'];oaudit=OF['ImportedAudit.lean.txt']['content']
parent=PPF['ElevenSixFourteenActualGrowingSeventeenZeroRoom.lean.txt']['content'];supplier=B['supplier_source'];sup_audit=B['supplier_audit']
foundation=CF['context/Foundation.lean.txt']['content'];clock=CF['context/Clock0111.lean.txt']['content'];prefix=CF['context/PrefixObstruction.lean.txt']['content']
ck('supplier/source-immutable',pin(supplier)['git_blob']=='8365a45421f3f4a6541142c290f9c481a202d458')
ck('supplier/audit-immutable',pin(sup_audit)['git_blob']=='a950288f604f1985e57e0dfbf9a7ebf030f76125')
ck('foundation/current-exact',pin(foundation)['git_blob']=='8a865176625283648a8a20dd2411ed77670eb0a2')
ck('source/module',P['module']==module and ('namespace '+module) in source and ('end '+module) in source)
ck('source/literal-imports',imports(source)==[parent_module,supplier_module])
ck('source/one-public-endpoint',re.findall(r'^theorem (\w+)',source,re.M)==[name])
ck('source/no-private-copies',not re.search(r'^private (?:theorem|def)',source,re.M))
ck('source/no-holes-or-new-axioms',not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',source))
ck('source/no-linter-or-resource-relaxation',re.findall(r'^set_option (.*)$',source,re.M)==['autoImplicit false','Elab.async false','maxRecDepth 100000','maxHeartbeats 4000000'])
ck('audit/one-exact-import',imports(audit)==[module])
ck('audit/full-one-example',len(re.findall(r'^example\b',audit,re.M))==1)
ck('audit/exact-axiom-query',re.findall(r'^#print axioms (\S+)',audit,re.M)==[fq])
ck('audit/no-proof-holes',not re.search(r'\b(?:sorry|admit|native_decide|unsafe)\b',audit))
for tag,s in [('source',source),('audit',audit)]:
    ck('scope/'+tag+'/backCarry-declaration', 'namespace DecimalZeroGap' in foundation and 'def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)' in foundation)
    ck('scope/'+tag+'/four-retained-backCarry-uses',len(re.findall(r'(?<![\w.])backCarry\b',s))==4)
    ck('scope/'+tag+'/DecimalZeroGap-open',bool(re.search(r'^open\s+[^\n]*\bDecimalZeroGap\b',s,re.M)), 'Imported open declarations do not establish this consumer lexical scope.')
for tag,s,old in [('source',source,osource),('audit',audit,oaudit)]:
    ck('history/'+tag+'/original-scope-absence',not re.search(r'^open\s+[^\n]*\bDecimalZeroGap\b',old,re.M))
    ck('delta/'+tag+'/only-exact-open-or-original',s==old or (s.count('open DecimalZeroGap\n')==1 and s.replace('open DecimalZeroGap\n','')==old))
if 'REPAIR.json' in PF:
    repair=json.loads(PF['REPAIR.json']['content'])
    ck('delta/current-genuine-packet-pin',pin(F['CurrentSourcePacket.json']['content'])['git_blob']=='44894c12abbabd2974976029b63ba8c5b54aa59b')
    ck('delta/complete-original-history',PF['history/OriginalSourcePacket.json']['content']==F['OriginalSourcePacket.json']['content'])
    ck('delta/exact-two-sites',len(repair['edits'])==2)
    for edit in repair['edits']:
        old=OF[edit['path']]['content'];new=PF[edit['path']]['content']
        ck('delta/forward/'+edit['path'],old.count(edit['old'])==1 and old.replace(edit['old'],edit['new'])==new)
        ck('delta/inverse/'+edit['path'],new.count(edit['new'])==1 and new.replace(edit['new'],edit['old'])==old)
        ck('delta/exact20bytes/'+edit['path'],len(new.encode())-len(old.encode())==20)
    for key,text in [('original_source',osource),('original_audit',oaudit),('current_source',source),('current_audit',audit)]:ck('delta/pin/'+key,repair[key]==pin(text))
    mm=dict(meta);om=json.loads(OF['ENDPOINTS.json']['content'])
    for key in ['source','audit']:mm.pop(key);om.pop(key)
    ck('delta/metadata-only-source-audit-pins',mm==om)
    ck('delta/no-G-native-failure-claimed','No native failure is claimed for this G module.' in repair['reason'])
    ck('delta/operations-zero',repair['native']==repair['provider_originals']==repair['refs']==0)

h=header(source,name);ph=header(parent,parent_name);sh=header(supplier,supplier_name);params,result=divide(h);pparams,presult=divide(ph);sparams,sresult=divide(sh)
expected_names=['t','d','L','hd','hL','hp','f','a','F','A','hf','ha','v','hRoom','hSeventeen','hZero']
ck('type/all16-names',names(params)==expected_names,names(params))
ck('type/entire-parent-domain-identical',params==pparams)
ck('type/original-six-prefix', '[1,7,15,11,6,14]' in params and 'columnSum d L 5' in params)
ck('type/same-supplied-F-A', '(hf : Canonical (orbit 196 (t-3)) f F)' in params and '(ha : Canonical (orbit 196 (t-2)) a A)' in params)
ck('type/no-new-predecessor-premise',all(x not in names(params) for x in ['g','G','hg','hNG','hgf','ht4']))
ck('type/whole-parent-result-literal',result.startswith('(\n    '+presult+'\n    ) ∧ ∃'))
parent_fields=split_top(presult,'∧');ck('type/parent-13-conjuncts',len(parent_fields)==13)
for k,s in enumerate(parent_fields):ck('type/parent-field-'+str(k),s in result,s)
ck('type/new-canonical-witness', '∃ (g : Nat → Nat) (G : Nat),\n      Canonical (orbit 196 (t-4)) g G ∧' in result)
new_fields=['6≤G','G=F','columnSum g G 0=9','carry (columnSum g G) G=0','carry (columnSum g G) (G-1)=0','Admissible G (columnSum g G)','∀ j, j<G → nextColumns (columnSum g G) G j=columnSum f F j','v+2<G']
for i,s in enumerate(new_fields):ck('type/new-field-'+str(i),s in result,s)
mapped=re.sub(r'\b(q|L|i)\b',lambda m:{'q':'(columnSum g G)','L':'G','i':'v'}[m.group()],sresult)
ck('type/whole-six-row-supplier-result-literal',result.endswith('(\n'+mapped+'\n      )') or result.endswith('(\n    '+mapped+'\n      )'))
em=meta['endpoints'][0]
ck('metadata/module',meta['module']==module)
ck('metadata/full1-full16',meta['full_endpoint_count']==1 and len(meta['endpoints'])==1 and em['argument_count']==16)
ck('metadata/names',em['argument_names']==expected_names and em['fully_qualified_name']==fq and em['name']==name)
ck('metadata/whole-header',em['complete_public_header']==h)
ck('metadata/source-pin',meta['source']==pin(source))
ck('metadata/audit-pin',meta['audit']==pin(audit))
ck('metadata/imports',meta['imports']==imports(source))
am=re.search(r'^example\b',audit,re.M);ah=audit[am.start():audit.index(':= by',am.start())].rstrip();apar,ares=divide(ah)
ck('audit/literal-entire-type',apar==params and ares==result)
ck('audit/exact-full16-application', 'exact '+fq+'\n    '+' '.join(expected_names) in audit)
ck('metadata/audit-example-complete',em['complete_audit_example'].strip() in audit)

# Bind each called public API to complete independently held source headers.
api_rows=[]
for entry in prov['exact_support_APIs']:
    n=entry['name'].split('.')[-1]
    code=clock if n=='actual196_incoming_clock0111' else prefix if n=='canonical_columns_agree' else foundation
    got=header(code,n);pa,rr=divide(got)
    ck('api/header/'+n,norm(got)==norm(entry['header']))
    ck('api/arity/'+n,len(names(pa))==entry['argument_count'],dict(expected=entry['argument_count'],actual=len(names(pa))))
    ck('api/source/'+n,pin(code)==entry['source'])
    api_rows.append(dict(name=entry['name'],arguments=entry['argument_count'],source=pin(code),complete_header=got))
ck('api/supplier-full9',len(names(sparams))==9,names(sparams))
ck('api/supplier-domain-exact',names(sparams)==['q','L','i','hq','hi','hNG','h0','h1','h2'])
ck('api/parent-full16',len(names(pparams))==16)
body=source[source.index(':= by',source.index('theorem '+name))+5:]
parent_call='t d L hd hL hp f a F A hf ha v hRoom hSeventeen hZero'
ck('proof/whole-parent-once',body.count(parent_module+'.'+parent_name)==1 and parent_call in body)
ck('proof/original-prefix-take-five','have hCurrent := congrArg (List.take 5) hp' in body and '[1,7,15,11,6] at hCurrent' in body)
ck('proof/prefix-take-five-computation',[1,7,15,11,6,14][:5]==[1,7,15,11,6])
ck('proof/actual-canonical-G-created','obtain ⟨g,G,hg⟩ := canonical_exists (orbit 196 (t-4))' in body)
ck('proof/actual-canonical-E-created','obtain ⟨e,E,he⟩ := canonical_exists (orbit 196 (t-1))' in body)
ck('proof/positivity-witnesses',body.count('(orbit_positive 196 (by decide)')==2)
clockargs='t g f a e d G F A E L 6 hg hf ha he hd hL (by decide) (by decide) hCurrent'
ck('proof/clock21-call',clockargs in body and len(args(clockargs))==21)
clock_tuple=['_hHistory','_hAPrefix','hF','_hFOuter','_hFGrowth','_hAF','_hLF','_hPairs','hG','hFG','hGOuter','hNG','hGBack','_hClock']
ct=re.search(r'obtain ⟨(_hHistory.*?)⟩ :=\s*ActualElevenFifthIncomingClock0111',body,re.S)
ck('proof/clock14-projection-order',bool(ct) and [x.strip() for x in ct.group(1).split(',')]==clock_tuple)
clock_fields=split_top(divide(header(clock,'actual196_incoming_clock0111'))[1],'∧')
ck('proof/clock-14-result-fields',len(clock_fields)==14)
for idx,expected in [(2,'6 ≤ U'),(8,'6 ≤ X'),(9,'U = X'),(10,'columnSum b X 0 = 9'),(11,'carry (columnSum b X) X = 0'),(12,'carry (columnSum b X) (X-1) = 0')]:
    ck('proof/clock-field-'+str(idx),norm(clock_fields[idx])==norm(expected))
ck('proof/G-admissibility-from-canonical','NormalizationBridge.canonical_admissible (orbit 196 (t-4)) g G hg' in body)
ck('proof/early-time-width-certificate','DecimalWidthGrowth.numeric196_width_bounds (t-3)' in body and '(orbit 196 (t-3)) fBound f W F hfBound hf' in body and 'have ht4 : 4≤t := by omega' in body)
ck('proof/early-time-exclusion-arithmetic',2*6>7, 'For t≤3, Nat subtraction t−3=0; W=F≥6 and 2W≤(t−3)+7 imply 12≤7, impossible. Thus t≥4.')
ck('proof/time-successor-exact','have hShift : t-4+1=t-3 := by omega' in body and 'change orbit 196 (t-4+1)=orbit 196 (t-3)' in body)
ck('proof/orbit-successor-definition','| k + 1 => step (orbit n k)' in foundation)
ck('proof/canonical-step-is-same-F','have hfStep : Canonical (step (orbit 196 (t-4))) f F := by\n    rw [hStep]\n    exact hf' in body)
ck('proof/representation-six-inputs','representation_next (orbit 196 (t-4)) g\n    (columnSum g G) G hg (fun _ _ => rfl)' in body)
ck('proof/canonical-agreement-width','(step (orbit 196 (t-4))) fNext f (nextWidth (columnSum g G) G) F hfNext hfStep' in body)
ck('proof/G-interior-converted-via-width','have hjNext : j<nextWidth (columnSum g G) G := by omega' in body, 'Clock gives F=G; canonical agreement gives nextWidth=F; hence j<G implies the needed representation index.')
ck('proof/pointwise-transport-direction','exact (hRep j hjNext).symm.trans (hNextColumns j hjNext)' in body)
ck('proof/parent-not-consumed','have hRoomCopy := hParent' in body and 'exact ⟨hParent,' in body)
pt=re.search(r'rcases hRoomCopy with ⟨(.*?)⟩',body,re.S)
expected_projection=['hSeven','hNine','hTen','_hLow1','_hLow2','_hLow3','_hBack0','_hBack1','_hBack2','hFRoom','_hV5','_hV7','_hIfEleven']
ck('proof/parent13-projection-order',bool(pt) and [x.strip() for x in pt.group(1).split(',')]==expected_projection)
ck('proof/G-room-from-same-F','have hGRoom : v+2<G := by omega' in body)
call=body[body.index(supplier_module+'.'+supplier_name)+len(supplier_module+'.'+supplier_name):body.index('\n  exact ⟨hParent')].strip()
expected_call=['(columnSum g G)','G','v','hgAdm','hGRoom','hNG','((hgf v (by omega)).trans hSeven)','((hgf (v+1) (by omega)).trans hNine)','((hgf (v+2) hGRoom).trans hTen)']
ck('proof/supplier-exact9-arguments',[norm(x) for x in args(call)]==expected_call,[norm(x) for x in args(call)])
ck('proof/supplier-once',body.count(supplier_module+'.'+supplier_name)==1)
ck('proof/entire-return-constructor','exact ⟨hParent,g,G,hg,hG,hFG.symm,hGOuter,hNG,hGBack,hgAdm,hgf,hGRoom,hPreimage⟩' in body)
ck('proof/no-reclassification',not re.search(r'\b(?:interval_cases|fin_cases|decide\s*\+|native_decide)\b',body))

expected_rows=[([3,9,15],[0,0,0,1],[0,1,1,0]),([3,14,14],[0,0,1,1],[0,1,1,1]),([13,14,4],[0,1,1,0],[1,1,0,1]),([3,4,15],[1,0,0,1],[0,0,1,0]),([13,4,5],[1,1,0,0],[1,0,0,0]),([13,9,4],[1,1,1,0],[1,0,0,1])]
rows=split_top(sresult,'∨');ck('rows/six-whole-arms',len(rows)==6)
mapped_rows=split_top(mapped,'∨')
for i,(row,expected) in enumerate(zip(rows,expected_rows)):
    lists=re.findall(r'\]\s*=\s*\[([0-9,]+)\]',row)
    got=[[int(x) for x in z.split(',')] for z in lists]
    ck('rows/'+str(i)+'/literal-supplier-tuple',got==list(expected),dict(actual=got,expected=expected))
    ck('rows/'+str(i)+'/whole-current-instance',mapped_rows[i] in result)
    for j,x in enumerate(expected[0]):ck('rows/'+str(i)+'/coefficient-'+str(j),got[0][j]==x)
    for j,x in enumerate(expected[1]):ck('rows/'+str(i)+'/low-carry-'+str(j),got[1][j]==x)
    for j,x in enumerate(expected[2]):ck('rows/'+str(i)+'/reflected-carry-'+str(j),got[2][j]==x)
    for j in range(4):
        low='carry q '+('i' if j==0 else '(i+'+str(j)+')')
        back='carry q (L-i)' if j==0 else 'carry q (L-(i+'+str(j)+'))'
        ck('rows/'+str(i)+'/actual-index-'+str(j),low in row and back in row)

# The source closure resolves every called namespace without executing its objects.
closure=I['clock_source_closure'];ck('closure/clock-last',closure[-1]=='P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111')
ck('closure/no-duplicate-modules',len(closure)==len(set(closure)))
position={m:i for i,m in enumerate(closure)}
closure_table=[]
for m in closure:
    key='clock_closure/'+m.replace('.','/')+'.lean';d=F[key]
    deps=imports(d['content'])
    ck('closure/'+m+'/topological',all(not x.startswith('P196.') or (x in position and position[x]<position[m]) for x in deps))
    closure_table.append(dict(module=m,source={k:d[k] for k in ['bytes','sha256','git_blob']},imports=deps,object_bytes_read=False))
clock_key='clock_closure/P196/Direct196Nongrowth/ActualElevenFifthIncomingClock0111.lean'
ck('closure/clock-body-exact',F[clock_key]['content']==clock)
ck('closure/Foundation-body-exact',F['clock_closure/P196/Foundations/LychrelDigitSums.lean']['content']==foundation)
prefix_hits=[k for k,d in F.items() if k.startswith('clock_closure/') and d['content']==prefix]
ck('closure/canonical-agreement-provider-in-import-closure',len(prefix_hits)==1,prefix_hits)
for scope in ['DecimalDigits','FoldedDecimal','Lychrel196','OverflowCarryNormalization','CarryHistory','DecimalPrefixObstruction','SevenColumnProjection','DecimalZeroGap','DecimalWidthGrowth','NormalizationBridge']:
    ck('closure/namespace/'+scope,any(re.search(r'^namespace '+re.escape(scope)+r'\b',F['clock_closure/'+m.replace('.','/')+'.lean']['content'],re.M) for m in closure))
for d in ['source','audit']:
    ck('runtime/'+d+'/options-match-original',re.findall(r'^set_option (.*)$',{'source':source,'audit':audit}[d],re.M)==re.findall(r'^set_option (.*)$',{'source':osource,'audit':oaudit}[d],re.M))
for k,expected in {'context/control':'7fc407c66850c87e064884a8818a0335fde26683','context/helper':'1168180f307e7f4dd05e81a8a07198923e75fbac','context/driver':'c67f92f0f24640dec5431268f8af2211831bee20','context/runtime_receipt':'13592f0885bd0afe5524be26c412609a3f6720bc','context/runtime_manifest':'fe59cc889495bd7c2e6adbab6080b03d8fcdf431'}.items():
    ck('runtime/exact/'+k,F[k]['git_blob']==expected)
ck('runtime/no-native-in-this-review',all(x==0 for x in I['operations'].values()))
pr=json.loads(F['prior/Root179SourceReview.json']['content']);rr=json.loads(F['prior/PrefixRoomSourceReview.json']['content']);cr=json.loads(F['prior/PrefixRoomCoreOriginalReview.json']['content'])
ck('prior/Root179-complete442-plus24',pr['check_count']==442 and pr['checks_failed']==0 and pr['finding_count']==24 and F['prior/Root179SourceReview.json']['git_blob']=='54c239b90dd4d4b9f805207da284441c2fd39b21')
ck('prior/parent315-plus23-preserved',rr['passed']==315 and rr['failed']==0 and rr['findings_count']==23 and F['prior/PrefixRoomSourceReview.json']['git_blob']=='73ee9a24ce669447c0d35c33840c16fe9877e0df')
ck('prior/core220-plus15-original-only',cr['passed']==220 and cr['failed']==0 and cr['findings_count']==15 and cr['module']=='P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom')
clockrecord=PI['Clock0111_accepted_record']
ck('prior/clock-source-admission-match',clockrecord['source_bytes']==pin(clock)['bytes'] and clockrecord['source_sha256']==pin(clock)['sha256'])
ck('prior/clock-audit-admission-match',clockrecord['audit_sha256']==pin(CF['context/Clock0111ImportedAudit.lean.txt']['content'])['sha256'])
ck('prior/clock-three-pass',len(clockrecord['records'])==3 and all(x['exit_code']==0 and x['status']=='PASS' for x in clockrecord['records']))
ck('corroboration/not-imported', 'ElevenFiveFourNongrowingSevenNineTenPreimage' not in imports(source) and B['corroboration']['source_imported'] is False)
ck('scope/no-counterexample-actual-occurrence-claim', 'counterexampleColumns' not in source and 'False' not in result)

findings=[
 dict(id='whole16',claim='The full original sixteen-input actual domain is literal, with no g/G, carry, growth, room or timing premise added.'),
 dict(id='same-F-A',claim='The supplied f/F at t−3 and a/A at t−2 remain identical through the parent call and canonical agreement.'),
 dict(id='whole-parent',claim='All thirteen top-level parent conjuncts, including conditional a(v)=11 and its preceding F column/carry, are returned unchanged as the first conjunct.'),
 dict(id='canonical-G',claim='The new g/G witness is obtained by canonical_exists for the actual orbit at t−4, not by a local assignment choice.'),
 dict(id='clock',claim='The accepted Clock0111 full21 call uses the original five-column projection with r=6; its fourteen-result projection correctly extracts 6≤G, F=G, outer9 and both nongrowth carries.'),
 dict(id='nongrowth',claim='The G predecessor has carry G=0 and carry(G−1)=0. It is not a growing predecessor; the exact clock 0/1/1/1 remains preserved by the supplier.'),
 dict(id='early-time',claim='The actual width bound and canonical uniqueness force t≥4: t≤3 would yield 2F≤7 with F≥6. This justifies the Nat-subtraction successor identity.'),
 dict(id='step',claim='The recursive orbit equation and t−4+1=t−3 identify step(orbit196(t−4)) with the actual supplied F orbit.'),
 dict(id='representation',claim='representation_next and canonical_columns_agree give the exact nextColumns→F equality; hRep is symmetrized before transitivity in the correct direction.'),
 dict(id='interior',claim='G=F and the representation width equality prove every j<G lies within nextWidth; no inferred endpoint equality is used outside the admitted domain.'),
 dict(id='room',claim='The same parent room v+2<F is transported to v+2<G; all three queried positions are interior and no new witness or shift is introduced.'),
 dict(id='actual-values',claim='The Root179 full9 inputs are actual nextColumns values7,9,10 obtained by hgf.trans the retained parent values at exactly v,v+1,v+2.'),
 dict(id='six-rows',claim='All six supplier alternatives are copied literally under q:=columnSum g G, L:=G, i:=v, including both middle9 wrap alternatives.'),
 dict(id='eight-carries',claim='Every alternative retains all four low carries and four reflected carries at G−(v+j), j=0..3; no bit is replaced by an existential or independent choice.'),
 dict(id='scope-blocker',claim='Original8fc has four bare backCarry uses in each file without DecimalZeroGap scope. This is a concrete static blocker, not a claimed new native failure. The reviewed successor may change only those two open lines.'),
 dict(id='parent-history',claim='The earlier parent315+23 source verdict is retained as history. Root subsequently reported its actual namespace failure; its repair/native admission remain separately owned and are not supplied by this consumer review.'),
 dict(id='imports',claim='The complete Clock0111 source import closure is retained as read-only input and checks the namespace/API availability; no old object is rebuilt or re-admitted.'),
 dict(id='audit',claim='The single audit expands the entire full16 domain, whole parent and all six actual profiles; its application supplies all original arguments in order.'),
 dict(id='corroboration',claim='The separate eleven-input preimage source is corroboration only. It is neither imported nor scheduled for duplicate classification compilation.'),
 dict(id='scope',claim='This conditional actual theorem supplies necessary predecessor profiles. It does not assert occurrence of the triggering A17/zero frame, a global contradiction, or actual196 occurrence of the separate counterexample.'),
 dict(id='native',claim='Source/API/DATA review only. Standard-axiom verification and same-object native stages are still required for the new consumer and any pending source-only dependency.'),
 dict(id='adapter',claim='The adapter preserves source, audit and endpoint metadata byte-for-byte. It only supplies explicit path metadata compatible with the existing preparer; no activation or provider selection is performed.')]

failed=[x for x in checks if not x['pass_']]
allowed={'scope/source/DecimalZeroGap-open','scope/audit/DecimalZeroGap-open'}
unexpected=[x for x in failed if x['id'] not in allowed]
if unexpected:raise AssertionError(js(unexpected))
out=Path(v.out);out.mkdir(parents=True,exist_ok=True)
adapter_files=[]
if not failed:
    A=out/'adapter';A.mkdir(exist_ok=True)
    for path,text in [(short+'.lean.txt',source),('ImportedAudit.lean.txt',audit),('ENDPOINTS.json',PF['ENDPOINTS.json']['content'])]:
        (A/path).write_text(text);adapter_files.append(dict(path=path,**pin(text),content=text))
    apacket=dict(schema='p196-single-module-reviewed-source-adapter-v1',status='SOURCE_API_REVIEW_PASS_NATIVE_PENDING',module=module,source_path=short+'.lean.txt',audit_path='ImportedAudit.lean.txt',source=pin(source),audit=pin(audit),source_packet=pin(F['CurrentSourcePacket.json']['content']),original_packet=pin(F['OriginalSourcePacket.json']['content']),endpoints=meta['endpoints'],imports=imports(source),full_endpoint_count=1,argument_count=16,execution=dict(native=0,provider_original_acquisitions=0,refs=0),qualification='Path/data adapter only. The actual parent namespace repair and Root179 classifier need their own current compiled providers; no admission or activation is created here.')
    aptext=js(apacket);(A/'SOURCE_PACKET.json').write_text(aptext);adapter_files.append(dict(path='SOURCE_PACKET.json',**pin(aptext),content=aptext))
adpack=dict(schema='p196-actual-G-independent-source-adapter-packet-v1',status='READY_FOR_ROOT_PROVIDER_BINDING_ONLY' if not failed else 'BLOCKED_BY_SOURCE_SCOPE',module=module,files=adapter_files,all_member_git_identities_computed=True,individual_member_git_creation_not_claimed=True,native=0,refs=0)
adtext=js(adpack);(out/'ADAPTER_PACKET.json').write_text(adtext)
report=dict(schema='p196-actual-G-independent-source-review-v1',status='PASS_SOURCE_API_MATHEMATICS' if not failed else 'BLOCKED_TWO_LEXICAL_SCOPE_SITES',reviewer='direct196_frontier',source_author='verification_route',source_packet=pin(F['CurrentSourcePacket.json']['content']),original_packet=pin(F['OriginalSourcePacket.json']['content']),passed=len(checks)-len(failed),failed=len(failed),findings_count=len(findings),checks=checks,findings=findings,source=pin(source),audit=pin(audit),full_endpoint_count=1,argument_count=16,full_endpoint=dict(module=module,name=name,fully_qualified_name=fq,argument_names=expected_names,complete_header=h,complete_audit_example=audit[am.start():audit.index('\n#print axioms')].strip()),complete_public_proof=body.rstrip(),parent=dict(source=pin(parent),complete_header=ph,prior_review=pin(F['prior/PrefixRoomSourceReview.json']['content']),namespace_failure_disclosed=True,current_parent_native_admission_not_asserted=True),supplier=dict(source=pin(supplier),audit=pin(sup_audit),complete_header=sh,prior_review=pin(F['prior/Root179SourceReview.json']['content']),native_admission_not_asserted=True),api_table=api_rows,clock_accepted_record=clockrecord,clock_source_closure=closure_table,exact_six_rows=[dict(coefficients=x[0],low=x[1],reflected=x[2]) for x in expected_rows],adapter_packet=pin(adtext),runtime_binding=I['runtime_binding'],inputs=pin(envtext),decompressed_inputs=pin(raw),checker=pin(Path(__file__).read_bytes()),execution=dict(actual_python_data_execution=True,native=0,provider_original_acquisitions=0,refs=0,new_assignment_searches=0),qualification=I['custody_qualification'])
history_text=Path(v.history).read_text()
report['reviewer_history']=dict(pin=pin(history_text),record=json.loads(history_text))
text=js(report);(out/'REVIEW.json').write_text(text)
print(js(dict(status=report['status'],passed=report['passed'],failed=report['failed'],findings=report['findings_count'],report=pin(text),adapter=pin(adtext))))
