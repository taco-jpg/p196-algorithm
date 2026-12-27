"""Independent source/metadata review only: no Lean, solver, decoder, or original IO."""
from pathlib import Path
import hashlib, json, re
BASE=Path('/workspace/scratch/d13-frontier-first228-odd-boundary/source01')
OUT=Path('/workspace/scratch/d13-packet-first228-odd-boundary-peer')
CTX=Path('/workspace/scratch/d13-frontier-nine-pair-adjacent-native/native/CONTEXT358.json')
checks=[]
def pin(b):
 return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def ck(name,ok,detail=None):
 checks.append({'check':name,'pass':bool(ok),'detail':detail})
 if not ok: raise AssertionError(name)
def compact(s): return re.sub(r'\s+','',s)
manifest=json.loads((BASE/'MANIFEST.json').read_text())
handoff=json.loads((BASE/'HANDOFF.json').read_text())
registry=json.loads((BASE/'PUBLICATION_REGISTRY.json').read_text())
readback=json.loads((BASE/'ARCHIVE_READBACK.json').read_text())
source=(BASE/'First228OddBoundary.lean').read_text()
audit=(BASE/'AUDIT.txt').read_text()
cb=CTX.read_bytes(); context=json.loads(cb)
expected={'blob':'7e72094be53e4a0aa02d9f86135d51f6a0ef41b0','sha256':'89a305b72868efceb87ad919e3c1308748725803e16c44a8e6a04349747cca7a','bytes':6168}
ck('exact source identity',pin(source.encode())==expected==manifest['source']==handoff['source'])
ck('exact handoff Git identity',pin((BASE/'HANDOFF.json').read_bytes())['blob']=='ff1918c2a38fdec2a8ef1f0e7f7e8b229641fc37')
ck('manifest binding',pin((BASE/'MANIFEST.json').read_bytes())==handoff['manifest'])
ck('audit binding',pin(audit.encode())==manifest['audit']==handoff['audit'])
ck('exact accepted context without union',pin(cb)==manifest['accepted_context']==handoff['accepted_context'])
ck('actual358/896 counts',context['module_count']==len(context['modules'])==358 and context['file_count']==len(context['files'])==896)
ck('fifteen registered source artifacts',len(registry['artifacts'])==15)
for name,p in registry['artifacts'].items(): ck('exact local artifact: '+name,pin((BASE/name).read_bytes())==p,p)
ck('sixteen source-archive aliases',len(readback['path_readback']['paths'])==16 and {r['path'].split('d13-first228-odd-boundary-source01/',1)[1] for r in readback['path_readback']['paths']}==set(registry['artifacts'])|{'PUBLICATION_REGISTRY.json'})
for key in ['source','audit','endpoints','accepted_context']: ck('handoff/manifest '+key,handoff[key]==manifest[key])
imports=re.findall(r'^import (\S+)\s*$',source,re.M)
ck('exact three accepted direct imports',imports==manifest['imports']==['P196.UniformSixRelaxationProbe.First228Fields','P196.SpatialFourRigidity.PeriodFree.Physical','P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts'])
closure=set()
def visit(name):
 if name in closure: return
 ck('accepted dependency present: '+name,name in context['modules'])
 rec=context['modules'][name]
 ck('dependency source/object public hashes: '+name,rec['source'] in context['files'] and rec['object'] in context['files'] and rec['source_sha256']==context['files'][rec['source']]['sha256'] and rec['object_sha256']==context['files'][rec['object']]['sha256'])
 closure.add(name)
 for imp in rec['imports']:
  if imp.startswith('P196.'): visit(imp)
for imp in imports: visit(imp)
ck('independent exact143 closure',len(closure)==143 and sorted(closure)==manifest['reachable_accepted_modules'])
ck('no pending analytical dependency',not any('Query22' in x or 'NinePairAdjacentBoundary' in x or 'First228OddBoundary' in x for x in closure))
suppliers={}
for module,r in manifest['suppliers'].items():
 raw=(BASE/r['file']).read_bytes(); p=pin(raw); suppliers[module]=raw.decode(); rec=context['modules'][module]
 ck('exact supplier bytes: '+module,p=={k:r[k] for k in ['blob','sha256','bytes']})
 ck('exact supplier accepted record: '+module,r['accepted_record']==rec)
 ck('supplier source context binding: '+module,p['sha256']==rec['source_sha256'] and p['bytes']==context['files'][rec['source']]['bytes'])
ck('unavailable source set retained',set(manifest['unrecovered_raw_suppliers'])=={'P196.UniformTwoCap.Geometry','P196.UniformTwoCap.Physical'})
for module,r in manifest['unrecovered_raw_suppliers'].items():
 rec=context['modules'][module]
 ck('unavailable raw source qualification: '+module,r['source_blob'] is None and r['accepted_record']==rec and r['source_sha256']==rec['source_sha256'] and r['source_bytes']==context['files'][rec['source']]['bytes'] and 'not recovered' in r['qualification'] and 'No original' in r['qualification'])

namespace='UniformSixRelaxationProbe.First228OddBoundary'
public=['first228_odd_column_step','first228_normalized_odd_column_step']
ck('two exact public declarations',re.findall(r'^theorem (\w+)',source,re.M)==public)
ck('two exact private helpers',re.findall(r'^private theorem (\w+)',source,re.M)==['complemented_remainder','normalized_odd_step'])
ck('namespace alignment','namespace '+namespace in source and source.rstrip().endswith('end '+namespace))
ck('external audit commands',audit==''.join('#print axioms '+namespace+'.'+x+'\n' for x in public))
ck('inline audit commands','\n'.join(re.findall(r'^#print axioms .*$',source,re.M))+'\n'==audit)
ck('manifest endpoints',manifest['endpoints']==[namespace+'.'+x for x in public])
ck('explicit options',re.findall(r'^set_option .+$',source,re.M)==['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 10000','set_option maxHeartbeats 4000000'])
clean=re.sub(r'/\-.*?\-/','',source,flags=re.S)
ck('no admissions or executable bypass',not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|by_contra)\b',clean))
ck('no replacement physical definitions',not re.search(r'^(?:def|abbrev|structure|instance)\s+',source,re.M))
for name in public:
 hdr=source.split('theorem '+name,1)[1].split(':= by',1)[0]
 ck('complete inclusive guards: '+name,all(x in hdr for x in ['(Q : Nat → List Nat)','(hQ : First228 Q)','(hodd : t%2=1)','(hsource : origin t≤k)','(htarget : origin (t+1)≤k)','(hk : k<(Q 0).length)']))
 ck('same fields without strict margin: '+name,'Fields.column (edge228 Q) (t+1) k' in hdr and 'Fields.high (edge228 Q) t (k+1)' in hdr and 'origin t+1≤k' not in hdr and 'origin (t+1)+1≤k' not in hdr)

actual=source.split('theorem first228_odd_column_step',1)[1].split('/-- Fixed-rotation',1)[0]
normal=source.split('theorem first228_normalized_odd_column_step',1)[1]
tr=suppliers['P196.N76PhysicalBridge.Transitions']
ph=suppliers['P196.SpatialFourRigidity.PeriodFree.Physical']
nf=suppliers['P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts']
dual=suppliers['P196.UniformSixRelaxationProbe.NinePairDualBoundary']
boundary=suppliers['P196.UniformSixRelaxationProbe.NinePairBoundary']
growth=suppliers['P196.N76CycleLift.Normalization']
data=suppliers['P196.N76AssemblyMod11.Data']
ck('absolute odd parity gives growth0','def growth (t : Nat) : Nat := 1 - t % 2' in data and 'have hg : growth t=0 := by unfold growth; omega' in actual)
ck('accepted origin formula supports monotonicity','unfold origin displacement' in actual and compact('have hd : t*10/76/20=t/152 := by omega') in compact(boundary) and 'simp only [origin,displacement,hd]' in boundary)
ck('origin equality retains next-origin guard','by_cases boundary : k=origin t' in actual and 'have same : origin (t+1)=origin t := by omega' in actual)
ck('genuine checked edge, no physical complementation','all_time_original Q hQ t' in actual and 'normalizeCoefficient' not in actual and 'normalizeInlet' not in actual)
ck('actual growth uses actual junction bound',compact('N76CycleLift.actual_growth t (Q (t%228)) (mwedgeOK_sound checked).1.boundJ') in compact(actual) and '(hJ : ∀ v ∈ junction (pieces t) Q, v ≤ 18)' in growth)
ck('pJL equation matches accepted alignment callsite',compact('change origin t+20*(E t).pJL=20+origin t at shift') in compact(actual) and compact('change origin t+20*(E t).pJL=20+origin t at hs') in compact(dual))
ck('equal outer widths reuse accepted geometry','change (pieces (t+1)).U.length=(pieces t).U.length' in actual and 'rw [outer_length,outer_length]' in actual and 'rw [outer_length,outer_length]' in dual)
ck('both time bounds and width laws',all(x in actual for x in ['Fields.Laws E M (t+2)','have ht0 : t<t+2','have ht1 : t+1<t+2','laws.width t ht0','laws.width (t+1) ht1']))
ck('both junctions proved nonempty','0<(E t).J.length' in actual and '0<(E t).J2.length' in actual and 'change 0<(E (t+1)).J.length' in actual)
ck('accepted digit API permits index zero',compact('(i : Nat) (hi : i < E.J.length) (hi2 : i < E.J2.length) (hgi : mwGam 10 E.B E.U E.J E.V E.C ≤ i)') in compact(tr))
ck('exact index-zero digit call',compact('checked_nextJ_digit checked trim sameOuterWidth 0 sourceNonempty targetNonempty (by omega)') in compact(actual))
ck('no growth-one first-cell formula used','checked_first_cell' not in actual and 'raw_first_cell' not in actual)
alignment='change (E t).J2.getD (origin t-origin (t+1)) 0=(E t).J2.getD 0 0'
ck('target J2 transport exact accepted callsite',compact(alignment) in compact(actual) and compact(alignment) in compact(dual))
ck('physical high at origin+1 maps to local1','have highIndex : origin t+1-origin t=1 := by omega' in actual and '(coeff E i + highCarry E (i + 1)) % 10' in tr)
ck('final rewrite supplies both index identities',compact('simpa only [actualGrowth,Nat.sub_self,lowDigit,highDigit, Fields.column,Fields.inlet,Fields.high,highIndex,Nat.zero_add] using digit') in compact(actual))
ck('interior exact API and two guards','(ho : origin t+1≤c) (hn : origin (t+1)≤c)' in ph and 'Physical.column_step E laws t k ht0 hk interior htarget' in actual)
ck('interior only removes zero growth','simpa only [hg,Nat.sub_zero] using step' in actual)
ck('normalization definitions are bounded scalar complements',compact('def normalizeCoefficient (rotation q : Nat) : Nat := if rotation%2=0 then q else 18-q') in compact(nf) and compact('def normalizeInlet (rotation b : Nat) : Nat := if rotation%2=0 then b else 1-b') in compact(nf))
ck('complement total19 uses both bounds','(ha : a≤18) (hb : b≤1)' in source and 'have balance : ((18-a)+(1-b))+(a+b)=19 := by omega' in source)
ck('complement both decimal bands retained','by_cases small : a+b<10' in source and 'Nat.mod_eq_of_lt small' in source and 'have second : (a+b)%10+10=a+b := by omega' in source)
ck('both scalar residues normalized','rw [complemented_remainder a l ha hl,complemented_remainder a h ha hh]' in source)
ck('each raw remainder explicitly bounded','have lowRem : (a+l)%10<10' in source and 'have highRem : (a+h)%10<10' in source)
ck('public normalization obtains all actual scalar bounds',all(x in normal for x in ['Physical.column_bound (edge228 Q) laws t k','Physical.inlet_bound (edge228 Q) laws t k','Physical.high_bound (edge228 Q) laws t (k+1)']))
ck('actual step reused once',normal.count('first228_odd_column_step Q hQ t k hodd hsource htarget hk')==1)
ck('source-only qualification retained','SOURCE_ONLY' in manifest['status'] and 'uncompiled' in manifest['proof_argument'][-1] and handoff['independent_peer'] is None)
ck('author operations zero',all(v==0 for v in manifest['operations'].values()))

evidence={'schema':'p196.first228-odd-boundary.packet-source-peer-evidence.v1',
 'status':'STATIC_METADATA_AND_SOURCE_CHECKS_PASS_NATIVE_PENDING','reviewer':'/root/packet_core',
 'source':expected,'author_handoff':pin((BASE/'HANDOFF.json').read_bytes()),
 'author_archive':readback['commit'],'author_tree':readback['tree'],'accepted_context':pin(cb),
 'independent_closure':sorted(closure),'checks':checks,'check_count':len(checks),'all_pass':all(r['pass'] for r in checks),
 'author_evidence_reexecuted':False,
 'qualifications':['Static source/API inspection only; no Lean invocation or native acceptance claim.',
 'Complete raw UniformTwoCap.Geometry and UniformTwoCap.Physical remain unavailable. Their exact accepted records and accepted boundary callsites are retained; no original archives were reopened.',
 'Exact accepted context metadata reused unchanged. No carrier or decoded object bytes were read by this review.'],
 'operations':{'compiler':0,'replay':0,'solver':0,'enumeration':0,'original_provider':0,'carrier':0,'decode':0,'ref':0}}
OUT.mkdir(parents=True,exist_ok=True)
(OUT/'EVIDENCE.json').write_text(json.dumps(evidence,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'all_pass':evidence['all_pass'],'evidence':pin((OUT/'EVIDENCE.json').read_bytes()),'checker':pin(Path(__file__).read_bytes())}))

