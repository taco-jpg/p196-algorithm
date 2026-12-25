#!/usr/bin/env python3
"""Static Q8 repair review before promotion; never invokes Lean or the repair generator."""
from pathlib import Path
import difflib,hashlib,json,re,types
P=Path(__file__).resolve().parent
S=P.parent.parent
B=S.parent
checks=[]
def sha(x):return hashlib.sha256(x).hexdigest()
def read(p):return json.loads(p.read_text())
def pin(p):return {'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())}
def check(n,v):
 assert v,n
 checks.append({'name':n,'status':'PASS'})
def header(s,n):
 i=s.index('theorem '+n);return s[i:s.index(' := by\n',i)]
def compact(s):return re.sub(r'\s+','',s)
cp=P/'EightEighteenFifthOutput.candidate.lean.txt'
op=P/'EightEighteenFifthOutput.original.lean.txt'
ap=P/'EightEighteenFifthOutput.expected-audit.original.lean.txt'
c,o,a=[p.read_text() for p in (cp,op,ap)]
binding=read(P/'candidate-binding.json')
target='P196.Prefix10176.EightEighteenFifthOutput'
ep=target+'.physical_eight_eighteen_fifth_output'
check('frozen_original_candidate_and_audit',pin(op)=={'bytes':13606,'sha256':'ff34be5b2c1cdfc1bd5cf7b9507b2b6e97fc635f110b0782f2b4ab866d098726'}
 and pin(cp)=={'bytes':16183,'sha256':'d28f4b5a3a0dd1c23cfca8d04737005c48ac83fc710b28db5d99dec49995f98e'}
 and pin(ap)=={'bytes':3428,'sha256':'0020cdfb97f8da21946ee7a48cf9a4e92a491ecda12a0940c6fb5fb536f3508b'})
check('canonical_files_preserved_during_review',(S/'EightEighteenFifthOutput.lean.txt').read_bytes()==op.read_bytes()
 and (S/'EightEighteenFifthOutput.expected-audit.lean.txt').read_bytes()==ap.read_bytes())
check('candidate_metadata_exact',binding['candidate_source_sha256']==sha(c.encode()) and binding['candidate_source_bytes']==len(c.encode())
 and binding['original_source_sha256']==sha(o.encode()) and binding['full_audit_sha256']==sha(a.encode()))
check('saved_patch_exact',(P/'proof-body-repair.patch').read_text()==''.join(difflib.unified_diff(o.splitlines(True),c.splitlines(True),fromfile=op.name,tofile=cp.name)))
public=header(c,'physical_eight_eighteen_fifth_output')
check('public_header_verbatim',public==header(o,'physical_eight_eighteen_fifth_output') and sha(public.encode())==binding['public_header_sha256']=='110f20ccf3657f16e0b298ca6a6342bad11287bf19002ac6cf310c01447a1b53')
check('original_private_scalar_headers_verbatim',all(header(c,n)==header(o,n) for n in ('nongrowth_output_bounds','eight_fifth_scalar')))
for k in ('import','set_option','namespace','open','end'):
 check(k+'_unchanged',re.findall(r'^'+k+r' .+$',c,re.M)==re.findall(r'^'+k+r' .+$',o,re.M))
check('single_public_endpoint_private_additions_only',re.findall(r'^theorem\s+(\w+)',c,re.M)==['physical_eight_eighteen_fifth_output']
 and set(re.findall(r'^private theorem\s+(\w+)',c,re.M))-set(re.findall(r'^private theorem\s+(\w+)',o,re.M))=={'nongrowth_output_finite','eight_fifth_finite','output_family_bounds'})
helper=read(Path('/tmp/r89-fourth-gate-review-inputs.json'))['small_inputs']['research/checkpoints/serotine69-twozero-20261224/lean_source.py']['content']
check('pinned_lexical_helper',sha(helper.encode())=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
rules=types.ModuleType('pinned_rules_only');exec(compile(helper,'<pinned-rules>','exec'),rules.__dict__)
clean,ac=rules.strip(c),rules.strip(a)
check('original_lexical_admission',rules.imports(c)==['P196.Prefix10176.FifthChain7114'] and not list(rules.banned_matches(clean))
 and not list(rules.meta_matches(clean)) and not re.search(r'^[ \t]*(?:macro|macro_rules|syntax|declare_syntax_cat)\b',clean,re.M)
 and not re.search(r'set_option\s+(?:autoImplicit\s+true|warningAsError\s+false|Elab\.async\s+true)',clean))
ph=re.search(r'^theorem\s+physical_eight_eighteen_fifth_output\b([\s\S]*?)\s*:=\s*by\b',clean,re.M).group(1)
ah=re.search(r'^example\b([\s\S]*?)\s*:=\s*by\b',ac,re.M).group(1)
check('complete_original_audit_type',compact(ph)==compact(ah) and rules.imports(a)==[target])
names=['C','D','E','F','Q','W','hW','haC','hCD','hDE','hEF','hFQ','hzC','hzD','hgE','hzF','hCp','hDp','hEp','hFp','hQp','hQ3']
check('all22_audit_arguments',re.findall(r'\((\w+)\s*:=\s*(\w+)\)',ac)==[(n,n) for n in names])
app=r':=\s*(?:@\s*|by\s+exact\s+@?)('+re.escape(target)+r'\.[A-Za-z_][A-Za-z_0-9]*)\b'
check('exact_axiom_queries_and_endpoint_application',re.findall(app,ac)==[ep] and re.findall(r'^\s*#print axioms\s+(\S+)',clean,re.M)==['physical_eight_eighteen_fifth_output']
 and re.findall(r'^\s*#print axioms\s+(\S+)',ac,re.M)==[ep])
f,sc=header(c,'eight_fifth_finite'),header(c,'eight_fifth_scalar')
check('finite_certificate_complete_conclusion',compact(f[f.index('U ≤ 13'):])==compact(sc[sc.index('U ≤ 13'):]))
check('finite_domains38_and64','∀ u : Fin 19, ∀ d : Fin 2,' in c and '∀ x : Fin 4, ∀ aa bb cc dd : Fin 2,' in c and binding['new_private_finite_domain_sizes']==[19*2,4*2**4])
check('two_kernel_certificate_bodies',len(re.findall(r'^  decide \+kernel\s*$',c,re.M))==2)
fp=B/'accepted-51678482564/work/sources/P196/Prefix10176/FourthChain7114.lean'
gp=B/'accepted-51682554079/work/sources/P196/Prefix10176/FifthChain7114.lean'
check('actual_accepted_dependency_statement_pins',sha(fp.read_bytes())=='fe6dc12cd0a417b8aac31143f0e7b43e47cf3ec5e3c219875e55d2a9eca8330b'
 and sha(gp.read_bytes())=='810f22743d26a5bebdd4c1f666a4f33631a09696c387233663a59f1f3760be89')
fail=read(P/'ORIGINAL_FAILURE.json');sp=B/'eight-eighteen-attempt01/01-EightEighteenFifthOutput/compile.json';st=read(sp);err=sp.with_name('compile.stderr.log')
check('actual_original_oom_receipt',st['status']=='FAILED' and st['returncode']==fail['returncode']==1 and st['seconds']==fail['compile_seconds']==152.232522361
 and st['limits']==fail['limits'] and pin(err)=={'bytes':30,'sha256':'cf6e327209e0b84b54d21e7f94dee3b0dbcb5dc178deaef11d95b6585d4c47e5'}
 and err.read_text()=='INTERNAL PANIC: out of memory\n' and fail['failure_source_location'] is None)
check('fixed_stage_limits',st['limits']['address_space_bytes']==8*1024**3 and st['limits']['stack_bytes']==64*1024**2 and st['limits']['threads']==1
 and st['limits']['cpu_seconds']==st['limits']['wall_seconds']==1200)
manual=[
 {'area':'Finite wrappers','status':'PASS_STATIC','finding':'Fin19/Fin2 uses U<=18 and d<=1. The X-10 witness covers10..13; four Fin2 witnesses retain the a/b/c/d bounds. Let expansion and ordered reverse rewrites recover Y,Z,e,U,V before the original two quotient premises are applied.'},
 {'area':'Scalar contract','status':'PASS_STATIC','finding':'Both original private signatures are unchanged. The64-cell conclusion preserves all five families and all four V exclusions. Extra _hXQuot/_he hypotheses remain in the wrapper signature.'},
 {'area':'Accepted projections','status':'PASS_STATIC','finding':'Fourth Q3 is the fifth conjunct. Retained row projections use the second through fifth conjuncts, Dcut the sixth, and Fcut the seventh. Fifth Q3 is the second conjunct and each range its remaining conjunction. The actual pinned accepted declarations match these paths.'},
 {'area':'Physical cuts','status':'PASS_STATIC','finding':'C/D/E inlets remainW-5 and outputsW-4; F/Q inlets remainW-4 and outputsW-3. Growing emission retains E4 low carry and E3 high carry. Width facts replace only previous arithmetic side proofs.'},
 {'area':'Reduced families','status':'PASS_STATIC','finding':'Each reduction projects the first X fact and fifth V fact. The isolated scalar helper receives the original F/Q inlet bounds. The final Q-high-zero equality composition is unchanged.'},
 {'area':'Strict syntax and lint inspection','status':'PASS_STATIC_NO_CONCRETE_FINDING','finding':'Fin constructors, let/rewrite wrappers, projection types, numeral rw endings, and new variable uses were inspected. Unused retained hypotheses are underscore-prefixed. Actual Lean elaboration and warnings remain pending.'}]
report={'status':'PASS_STATIC_Q8_OOM_REPAIR_REVIEW','automatic_checks_passed':len(checks),'automatic_checks':checks,'manual_static_assessments':manual,'findings':[],
 'candidate':pin(cp),'original':pin(op),'full_audit':pin(ap),'public_header_sha256':sha(public.encode()),'review_phase':'Before promotion; source-only candidate.',
 'reviewed_dependencies':{'FourthChain7114':pin(fp),'FifthChain7114':pin(gp)},
 'observed_failure':{'record':pin(sp),'seconds':st['seconds'],'limits':st['limits'],'stderr':pin(err),'source_location':None,'cause_identified':False},
 'repair_generator_executions':0,'finite_enumeration_executions':0,'native_invocations':0,'old_proof_replays':0,'archive_loads':0,'source_edits':0,'gate_edits':0,'workflow_ref_changes':0,'external_writes':0,
 'repair_acceptance_claim':False,'limitations':['Static review does not establish elaboration, kernel acceptance, warning cleanliness, or memory sufficiency.',
 'The original OOM has no source location; no specific root cause or successful memory repair is asserted.',
 'Canonical source remainsff34 and full22audit remains0020 at review time. Parent separately authorized promotion after this review.',
 'The completed first8/first10 control gate is unchanged.']}
(P/'independent-repair-review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'automatic_checks_passed':len(checks),'manual_assessments':len(manual),'findings':[],
 'review_sha256':sha((P/'independent-repair-review.json').read_bytes()),'native_invocations':0,'source_edits':0}))
