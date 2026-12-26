from pathlib import Path
import hashlib,json,re
P=Path('/workspace/scratch/494839441414/semantic_five_row_timeout_repair')
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(n,x):
    t=json.dumps(x,ensure_ascii=False,indent=2)+'\n';(P/n).write_text(t);return pin(t)
declarations=re.compile(r'(?m)^(?:(?:private|protected|noncomputable) )?(?:def|theorem|abbrev|structure|inductive) ([A-Za-z_][A-Za-z_0-9]*)\b')
def extract(path,module,name):
    text=(P/path).read_text();starts=list(declarations.finditer(text));m=next(x for x in starts if x.group(1)==name)
    start=m.start();tail=text[m.end():]
    n=re.search(r'(?m)^(?:(?:(?:private|protected|noncomputable) )?(?:def|theorem|abbrev|structure|inductive) |elab |#print|end |namespace |/--)',tail)
    end=m.end()+n.start() if n else len(text)
    while end>start and text[end-1].isspace():end-=1
    end+=1;full=text[start:end]
    if ':= by' in full:delimiter=':= by'
    elif name=='norm':delimiter='\n  |'
    elif re.match(r'structure |inductive ',full):delimiter='where'
    else:delimiter=':='
    assert delimiter in full,(path,name)
    a,b=full.split(delimiter,1);a=a.rstrip()
    assert name!='norm' or a=='def norm : List Nat → Nat → List Nat × Nat'
    return {'name':name,'module':module,'source_file':path,'source':pin(text),'start_byte':len(text[:start].encode()),'end_byte':len(text[:end].encode()),'full':full,'type':a,'body':b,'delimiter':delimiter,'full_pin':pin(full),'type_pin':pin(a),'body_pin':pin(b)}
sp='source/P196/W20ScalarT240/ClockZeroFiveRowBoundaryCompatibility.lean.txt';s=(P/sp).read_text();old=(P/'history/ClockZeroFiveRowBoundaryCompatibility.lean.txt').read_text()
own=[extract(sp,'P196.W20ScalarT240.ClockZeroFiveRowBoundaryCompatibility',m.group(1)) for m in declarations.finditer(s)]
specs=[('ClockZeroFiveRowCellFiniteDefs','P196.W20ScalarT240.ClockZeroFiveRowCellFiniteDefs',['Boundary','cellB','CaseClosed','closed_impossible']),('JointPhysical','P196.W20ScalarT240.JointPhysical',['lowCarry','highCarry','lowDigit','highDigit','edge_original_cell']),('Terminal20ThreeFiveFourteenLowCoreSupport','P196.W20ScalarT240.Terminal20ThreeFiveFourteenLowCoreSupport',['high_carry_step','caps_edge']),('MovingNineTail','P196.W20ScalarT240.MovingNineTail',['moving_cell']),('StationaryNineTail','P196.W20ScalarT240.StationaryNineTail',['stationary_cell']),('Tail','P196.W20ScalarT240.Tail',['norm_carry_le_one','scalarCarry_le_one']),('OriginalRow','P196.N228OddRowSupport.OriginalRow',['OriginalCell']),('Basic','P196.N228OddCellJoin.Basic',['normalization_mem_iff','sum_mem_iff']),('Spec','P196.W20ScalarT240.Spec',['clock','advance','norm','edgeB','capsB'])]
called=[extract('reference/'+file+'.lean.txt',module,name) for file,module,names in specs for name in names]
macro_path='reference/ClockZeroThreeRowBoundaryCompatibility.lean.txt';mt=(P/macro_path).read_text();ma=mt.index('elab "retainedThreeRowCell% ');mb=mt.index('\n/--',ma);mf=mt[ma:mb].rstrip()+'\n';mh,mbody=mf.split('=> do',1)
macro={'name':'retainedThreeRowCell%','module':'P196.W20ScalarT240.ClockZeroThreeRowBoundaryCompatibility','source_file':macro_path,'source':pin(mt),'start_byte':len(mt[:ma].encode()),'end_byte':len(mt[:ma].encode())+len(mf.encode()),'full':mf,'type':mh.rstrip(),'body':mbody,'delimiter':'=> do','full_pin':pin(mf),'type_pin':pin(mh.rstrip()),'body_pin':pin(mbody)}
called.append(macro)
checks=[]
for r in own+called:
    raw=(P/r['source_file']).read_bytes()
    for label,value in [('source_pin',pin(raw)==r['source']),('complete_interval',raw[r['start_byte']:r['end_byte']].decode()==r['full'])]+[(key+'_pin',pin(r[key])==r[key+'_pin']) for key in ['full','type','body']]:
        checks.append({'id':r['module']+'.'+r['name']+'.'+label,'pass':value});assert value
public=[]
for name in ['edge_cellB','caps_cellB','caps_closed_impossible']:
    before=extract('history/ClockZeroFiveRowBoundaryCompatibility.lean.txt','P196.W20ScalarT240.ClockZeroFiveRowBoundaryCompatibility',name)
    after=next(r for r in own if r['name']==name)
    assert before['type']==after['type']
    public.append({'name':name,'before_type':before['type'],'after_type':after['type'],'before_pin':before['type_pin'],'after_pin':after['type_pin'],'exact':True})
for name in ['boundaryAt','high_lt_two','clock_one_output','aligned_final_column','caps_cellB','caps_closed_impossible']:
    before=extract('history/ClockZeroFiveRowBoundaryCompatibility.lean.txt','P196.W20ScalarT240.ClockZeroFiveRowBoundaryCompatibility',name)
    after=next(r for r in own if r['name']==name)
    assert before['full']==after['full'];checks.append({'id':name+'.complete_original_declaration_unchanged','pass':True})
assert len(own)==12 and len(called)==24
api=save('COMPLETE_API.json',{'schema':'p196-five-row-proof-only-repair-complete-api-v1','physical_module':'P196.W20ScalarT240.ClockZeroFiveRowBoundaryCompatibility','namespace':'W20ScalarT240.ClockZeroFiveRowBoundaryCompatibility','own':own,'called':called,'public_types':public,'source_status':'NOT_INVOKED','retained_private_access':'The unchanged imported retainedThreeRowCell macro checks environment presence and exposes only exact .0 moving_cell/stationary_cell declarations.'})
comparison=save('AUTHOR_COMPARISON.json',{'schema':'p196-five-row-proof-only-repair-author-comparison-v1','source':pin(s),'checks':checks,'check_count':len(checks),'public_types':public,'imports':re.findall(r'^import .*$',s,re.M),'options':re.findall(r'^set_option .*$',s,re.M),'prints':re.findall(r'^#print axioms .*$',s,re.M),'whole_source_inverse':pin((P/'WHOLE_SOURCE_INVERSE.json').read_bytes()),'source_proof_only':True,'query_calls':0,'Lean_invocations':0})
argument=save('ARGUMENT.json',{'schema':'p196-five-row-timeout-repair-argument-v1','diagnostic':pin((P/'diagnostics/STDOUT.txt').read_bytes()),'concrete_failure':'The original stdout reports deterministic4M whnf exhaustion at line154:29 in hpred and at the containing edge_cellB proof line85:36; subsequent edge_cellB lookup failures and sorryAx audit text are retained as original diagnostic facts.','root_cause_scope':'The old local omega goals see the accumulated physical row equations, high/low normalization expressions and extracted original-cell relations. This repair removes every omega invocation from edge_cellB, checking only small Nat contexts in private helpers.','proof_changes':['The five private helpers isolate advance/index/clock arithmetic, source/target lengths and bounds, and final scalar Boolean assembly.','Same-row high_carry_step instances receive explicit list-length inequalities before the original-cell relations are introduced.','The final cellB proof is a scalar-only lemma instantiated with exactly the same actual rows, coefficients and all five next carries.'],'preserved':['All3 original public statements byte-for-byte, including every edge/clock/interior hypothesis.','boundaryAt and the3 prior private helpers unchanged.','caps_cellB/caps_closed_impossible complete declarations unchanged.','Both imports,3 prints,4M heartbeat and10000 recursion limits unchanged.'],'qualifications':['This is an uninvoked successor source; no compilation or resource success is claimed.','The recovered original diagnostic has no final process return-code record; none is fabricated.','No accepted dependency was recompiled/replayed, and no new mathematical model/query was evaluated.'],'native_calls':0})
manifest=save('MANIFEST.json',{'schema':'p196-five-row-timeout-repair-manifest-v1','status':'PROOF_ONLY_REPAIR_FROZEN_PENDING_INDEPENDENT_REVIEW_AND_NATIVE','source':pin(s),'old_source':pin(old),'api':api,'comparison':comparison,'argument':argument,'repair':pin((P/'WHOLE_SOURCE_INVERSE.json').read_bytes()),'diagnostic':pin((P/'diagnostics/STDOUT.txt').read_bytes()),'declarations':12,'called_apis':24,'public_prints':3,'public_types_unchanged':3,'native_calls':0})
files=[{'path':str(p.relative_to(P)),**pin(p.read_bytes())} for p in sorted(P.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']]
idx=save('INDEX.json',{'schema':'p196-five-row-timeout-repair-index-v1','files':files})
handoff=save('HANDOFF.json',{'source':pin(s),'api':api,'manifest':manifest,'index':idx,'comparison':comparison,'inverse':pin((P/'WHOLE_SOURCE_INVERSE.json').read_bytes()),'diagnostic':pin((P/'diagnostics/STDOUT.txt').read_bytes()),'status':'SOURCE_ONLY_REPAIR_NOT_INVOKED','public_statements_and_limits_unchanged':True,'no_dependency_replay':True})
print(json.dumps({'api':api,'comparison':comparison,'manifest':manifest,'index':idx,'handoff':handoff,'checks':len(checks),'own':len(own),'called':len(called)},indent=2))
