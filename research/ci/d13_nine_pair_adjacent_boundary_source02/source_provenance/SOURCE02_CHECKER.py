"""Independent static source/API bindings only. No Lean, solver, decoder, or provider execution."""
from pathlib import Path
import hashlib,json,re,difflib
ROOT=Path(__file__).resolve().parent;I=ROOT/'inputs'
checks=[]
def ck(label,p):
 checks.append({'check':label,'pass':bool(p)})
 if not p:raise AssertionError(label)
def pin(p):
 b=p.read_bytes();return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
h=json.loads((I/'ROOT_HANDOFF.json').read_text())
expected={'NinePairAdjacentBoundary.lean':h['source'],'SOURCE01.lean':h['prior'],'SOURCE02_DELTA.patch':h['delta'],'ORIGINAL_STRICT.log':h['strict_log'],'ACCEPTED_DUAL_CONTEXT358.json':{'blob':'0745409744c167a0fcfce772969f16de939efebd','sha256':'0d3e6a613e51dccff4b610da740079fb15ba6ecb617ef6e8668b8a591c9fedd2','bytes':2258136},'ORIGINAL_CLOSED_HANDOFF.json':{'blob':'43c9d9f114408836679eae7f1ca2ce66243c4f32','sha256':'a4c1080f12ee20ba4f7887fd11bc43b54a158cf5866583da1c9f00113328c3b1','bytes':5585},'ORIGINAL_CLOSED_FULL.json':{'blob':'86c10b6ada9374ac9036f70e943a0b26792311a9','sha256':'e54b342905433ee250a50e6fd638cbdff1aa273578ad5f240f4a9787bd64f863','bytes':21707}}
for n,e in expected.items():
 p=pin(I/n)
 for k in ['blob','sha256','bytes']:ck(n+': '+k,p[k]==e[k])
old=(I/'SOURCE01.lean').read_text();new=(I/'NinePairAdjacentBoundary.lean').read_text();delta=(I/'SOURCE02_DELTA.patch').read_text()
computed=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='SOURCE01.lean',tofile='NinePairAdjacentBoundary.lean'))
ck('exact supplied forward unified delta',computed==delta)
def apply_unified(original,patch,reverse=False):
 src=original.splitlines(True);lines=patch.splitlines(True);out=[];pos=0;i=2;hunks=0
 while i<len(lines):
  m=re.fullmatch(r'@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@\n',lines[i]);assert m,lines[i]
  start=int(m[3] if reverse else m[1])-1;out.extend(src[pos:start]);pos=start;i+=1;hunks+=1
  while i<len(lines) and not lines[i].startswith('@@ '):
   tag=lines[i][0];text=lines[i][1:]
   if reverse:tag={'-':'+','+':'-',' ':' '}[tag]
   if tag in ' -':assert src[pos]==text;pos+=1
   if tag in ' +':out.append(text)
   i+=1
 out.extend(src[pos:]);return ''.join(out),hunks
forward,hunks=apply_unified(old,delta);inverse,ihunks=apply_unified(new,delta,True)
ck('complete forward exact source02',forward==new);ck('complete inverse exact source01',inverse==old);ck('three unified hunks',hunks==ihunks==3)
names=re.findall(r'^theorem (\w+)\b',new,re.M)
ck('exact two public endpoints',names==['first228_even_boundary_formula','first228_no_normalized_adjacent_ports'])
for n in names:
 def header(s):
  a=s.index('theorem '+n+'\n');b=s.index(':= by',a);return s[a:b]
 ck(n+': complete public statement exact',header(old)==header(new))
start=old.index('/-- Five normalized actual observations')
ck('complete first theorem and prefix exact',old[:start]==new[:start])
ck('imports exact',re.findall(r'^import .+$',old,re.M)==re.findall(r'^import .+$',new,re.M))
ck('options exact',re.findall(r'^set_option .+$',old,re.M)==re.findall(r'^set_option .+$',new,re.M))
prints=re.findall(r'^#print axioms (.+)$',new,re.M)
ck('inline audit bytes exact',re.findall(r'^#print axioms .+$',old,re.M)==re.findall(r'^#print axioms .+$',new,re.M))
ck('plain audit selectors exact',prints==[x.strip() for x in (I/'AUDIT.txt').read_text().splitlines() if x.strip()])
ck('no new proof bypass',re.search(r'\b(sorry|admit|native_decide|axiom|by_contra)\b',new) is None)
for text in [
 'change Fields.column E t k=9 at a0','change Fields.inlet E t (k+1)=0 at l0','change Fields.high E t (k+1)=1 at h0','change Fields.inlet E (t+1) (k+1)=0 at l1','change Fields.high E (t+1) (k+1)=0 at h1',
 'change 18-Fields.column E t k=9 at a0','change 1-Fields.inlet E t (k+1)=0 at l0','change 1-Fields.high E t (k+1)=1 at h0','change 1-Fields.inlet E (t+1) (k+1)=0 at l1','change 1-Fields.high E (t+1) (k+1)=0 at h1',
 'rw [a0,l0] at lowNow','rw [a0,h0] at highNow','rw [l1] at lowNext','rw [h1] at highNext',
 'rw [rawNine,upperLow] at lowNow','rw [rawNine,upperHigh] at highNow','rw [upperNextLow] at lowNext','rw [upperNextHigh] at highNext']:
 ck('exact normalized repair '+text,new.count(text)==1 and text not in old)
ck('both boundary result hypotheses explicitly typed on E',new.count('have output : Fields.column E (t+1) (origin t)=')==2)
log=(I/'ORIGINAL_STRICT.log').read_text()
diagnostics=[{'line':int(a),'column':int(b),'message':c.strip()} for a,b,c in re.findall(r'\.lean:(\d+):(\d+): error:([^\n]+)',log)]
ck('all17 saved diagnostics retained',len(diagnostics)==17)
ck('all diagnostics are omega failures',all(x['message']=='omega could not prove the goal:' for x in diagnostics))
ck('exact measured diagnostic lines',[x['line'] for x in diagnostics]==[95,96,97,102,102,102,107,108,109,117,118,119,120,121,133,133,133])
ck('failed original audit explicitly contains sorryAx','sorryAx' in log)
ctx=json.loads((I/'ACCEPTED_DUAL_CONTEXT358.json').read_text())
ck('basis exact358 modules896 files',len(ctx['modules'])==358 and len(ctx['files'])==896)
supplier_modules={
 'Physical.lean':'P196.SpatialFourRigidity.PeriodFree.Physical',
 'First228Fields.lean':'P196.UniformSixRelaxationProbe.First228Fields',
 'FirstCellTransition.lean':'P196.UniformSixRelaxationProbe.FirstCellTransition',
 'FiniteNormalizedFieldReadouts.lean':'P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts',
 'NinePairPropagation.lean':'P196.UniformSixRelaxationProbe.NinePairPropagation',
 'NinePairBoundary.lean':'P196.UniformSixRelaxationProbe.NinePairBoundary',
 'NinePairDualPropagation.lean':'P196.UniformSixRelaxationProbe.NinePairDualPropagation',
 'NinePairDualBoundary.lean':'P196.UniformSixRelaxationProbe.NinePairDualBoundary'}
suppliers={}
for n,m in supplier_modules.items():
 r=ctx['modules'][m];p=pin(I/n);f=ctx['files'][r['source']]
 ck(m+': accepted source SHA',p['sha256']==f['sha256']);ck(m+': accepted source bytes',p['bytes']==f['bytes'])
 blob=r.get('source_blob',r.get('provenance',{}).get('source_blob'))
 if blob:ck(m+': accepted source blob',p['blob']==blob)
 suppliers[m]=p
for imp in re.findall(r'^import (.+)$',new,re.M):ck('direct import accepted '+imp,imp in ctx['modules'])
ck('target absent from accepted context','P196.UniformSixRelaxationProbe.NinePairAdjacentBoundary' not in ctx['modules'])
ph=(I/'Physical.lean').read_text()
for exact in [
 'Fields.inlet E t (c+1)=(Fields.column E t c+Fields.inlet E t c)/10',
 'Fields.high E t c=(Fields.column E t c+Fields.high E t (c+1))/10',
 '(Fields.column E t c+Fields.inlet E t c)%10+',
 '(Fields.column E t (c-growth t)+Fields.high E t (c-growth t+1))%10',
 '(ho : origin t+1≤c) (hn : origin (t+1)≤c)']:
 ck('accepted Physical equation '+exact,exact in ph)
normal=(I/'FiniteNormalizedFieldReadouts.lean').read_text()
ck('coefficient normalization exact','if rotation%2=0 then q else 18-q' in normal)
ck('carry normalization exact','if rotation%2=0 then b else 1-b' in normal)
for f,expected_bits in [('NinePairPropagation.lean',[1,1,0,1]),('NinePairDualPropagation.lean',[0,0,1,0])]:
 s=(I/f).read_text();a=s.index('structure Seed');b=s.index('\n\n',a)
 bits=[int(x) for x in re.findall(r'(?:low_now|low_next|high_now|high_next) : [^\n]+=([01])',s[a:b])]
 ck(f+': exact actual four carries',bits==expected_bits)
for f,seed in [('NinePairBoundary.lean','NinePairPropagation'),('NinePairDualBoundary.lean','NinePairDualPropagation')]:
 s=(I/f).read_text();a=s.index('theorem first228_no_seed');b=s.index(':=',a);hdr=s[a:b]
 ck(f+': even-time and strict interior contract','(heven : t%2=0)' in hdr and '(ho : origin t+1≤k)' in hdr and '(hk : k<(Q 0).length)' in hdr)
 ck(f+': actual edge seed conclusion','¬ '+seed+'.Seed (edge228 Q) t k' in hdr)
evidence={'schema':'p196.adjacent-source02-independent-source-api-evidence.v1','status':'PASS_SOURCE_API_NATIVE_PENDING','checks':checks,'check_count':len(checks),'source':pin(I/'NinePairAdjacentBoundary.lean'),'prior':pin(I/'SOURCE01.lean'),'delta':pin(I/'SOURCE02_DELTA.patch'),'unified_hunks':hunks,'audit':pin(I/'AUDIT.txt'),'diagnostics':diagnostics,'strict_log':pin(I/'ORIGINAL_STRICT.log'),'accepted_context':pin(I/'ACCEPTED_DUAL_CONTEXT358.json'),'suppliers':suppliers,'compiler_calls':0,'solver_calls':0,'numerical_enumeration_calls':0,'original_provider_calls':0,'carrier_calls':0,'decoder_calls':0,'ref_calls':0}
(ROOT/'EVIDENCE.json').write_text(json.dumps(evidence,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'status':evidence['status'],'source':evidence['source'],'diagnostics':len(diagnostics),'unified_hunks':hunks,'accepted_suppliers':len(suppliers),'audit':evidence['audit']}))
