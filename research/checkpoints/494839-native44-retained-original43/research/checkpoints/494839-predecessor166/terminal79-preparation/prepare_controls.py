from pathlib import Path
import json,hashlib,shutil,ast
R=Path(__file__).resolve().parent
BASE=R.parent/'root_third_terminal65_preparation/driver'
D=R/'driver';D.mkdir(exist_ok=True)
OUT=R.parent/'semantic_terminal79_execution'
def pin(v):
    b=v.encode() if isinstance(v,str) else v
    return dict(git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),bytes=len(b),sha256=hashlib.sha256(b).hexdigest())
def save(n,v):
    p=R/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n');return pin(p.read_bytes())
def swap(s,b,a,ops,count=1):
    assert s.count(b)==count,(b[:80],s.count(b),count)
    ops.append(dict(before=b,after=a,occurrences=count));return s.replace(b,a)
def inverse(s,ops):
    for op in reversed(ops):
        assert s.count(op['after'])==op['occurrences'],op['after'][:60]
        s=s.replace(op['after'],op['before'])
    return s
query=pin((R/'phase65_to79.js').read_bytes());portpin=pin((R/'SPEC_PORT_ROWS.json').read_bytes());ports=json.loads((R/'SPEC_PORT_ROWS.json').read_text())
source_limits=dict(max_states=28959,max_transition_attempts=57916,max_elapsed_ms=10000)
host_limits=dict(wall_seconds=60,rss_bytes=2147483648,node_old_space_mib=1536,result_bytes=134217728,sample_seconds=0.05)
boundary=dict(schema='p196-terminal65-four-prefix-through79-boundary-v1',status='FROZEN_MATHEMATICAL_SCOPE_QUERY_NOT_INVOKED',program=query,function='decideTerminal65FourPrefixesThrough79',inputs=[dict(argument='leftRows',path=str(R/'SPEC_PORT_ROWS.json'),pin=portpin,json_field='leftRows')],field_origin=dict(leftRows=dict(source=ports['source'],exact_rows=ports['leftRows'],method='Exact literal extraction only; no normalization or transition executed.')),algorithm_limits=source_limits,host_limits=host_limits,scope=dict(initial_prefixes='[5,x,y,z] for all x,y,z in 0..18',initial_count=6859,source_phases=list(range(65,79)),retained_phases=list(range(65,80)),depths={str(s):4-(s-65)//4 for s in range(65,80)},moving_sources=[68,72,76],guard='Unconditional HeadDomains at every retained row',terminal79='Free after its necessary head guard; no outgoing79 edge, scalar endpoint, or return edge',full_accepted_edge_checker='ExceptionalPrefix.partialEdgeB with the exact same-row raw target and both inward bits'),same_actual_contract='capsB width rows=true, b=0 or80 or160, width>=4. Actual omitted-suffix carries are supplied by the unchanged LateForward theorem; positive finite paths need not be actual cap realizations.',complete_api=pin((R/'COMPLETE_API.json').read_bytes()),conditional_Lean_sources=json.loads((R/'LEAN_SOURCE_INDEX.json').read_text()),prior_reuse=dict(visited20_join=pin((R/'PRIOR_VISITED_TERMINALS.json').read_bytes()),qualification='Cross-check only. Neither the20 visited prefixes nor86 prior witnesses restrict the complete6859 universe.',prior53_to65_program='de8ccfdc2965336659fb2691a1fc85534325f779',old_queries_called=0),required_before_query=['independent complete mathematical/source/API review','independent worker/monitor/control review','exact ready and review-pin-only binding under existing parent authorization'],executed_queries=0,Lean_invocations=0)
bp=save('BOUNDARY.json',boundary)
worker0=(BASE/'run_terminal_once.cjs').read_text();monitor0=(BASE/'monitor_once.py').read_text();bindings0=json.loads((BASE/'DRIVER_BINDINGS.json').read_text())
(D/'history').mkdir(exist_ok=True)
(D/'history/run_terminal_once.cjs').write_text(worker0);(D/'history/monitor_once.py').write_text(monitor0);shutil.copyfile(BASE/'DRIVER_BINDINGS.json',D/'history/DRIVER_BINDINGS.json')
w=worker0;wo=[]
w=swap(w,str(BASE.parent),str(R),wo)
w=swap(w,str(R.parent/'root_third_terminal65_execution'),str(OUT),wo)
w=swap(w,'const BOUNDARY_PIN='+json.dumps(bindings0['boundary_pin'],separators=(',',':'))+';', 'const BOUNDARY_PIN='+json.dumps(bp,separators=(',',':'))+';',wo)
w=swap(w,'const SOURCE_PIN='+json.dumps(bindings0['source_pin'],separators=(',',':'))+';', 'const SOURCE_PIN='+json.dumps(query,separators=(',',':'))+';',wo)
w=swap(w,'extend_third_terminals_53_to_65.js','phase65_to79.js',wo)
w=swap(w,"assert(Object.keys(values).length===3,'all three exact arguments');", "assert(Object.keys(values).length===1&&Object.hasOwn(values,'leftRows'),'one exact leftRows argument');\n  assert(boundary.inputs.length===1&&boundary.inputs[0].json_field==='leftRows','exact wrapper field selection');",wo)
w=swap(w,'const limits={max_entered_states:500000,max_transition_attempts:1000000,max_elapsed_ms:10000};','const limits={max_states:28959,max_transition_attempts:57916,max_elapsed_ms:10000};',wo)
w=swap(w,'P196.third-terminal65','P196.terminal65-through79',wo,w.count('P196.third-terminal65'))
w=swap(w,'source_phase_interval:[53,65]','source_phase_interval:[65,79]',wo)
w=swap(w,'return extendThirdTerminals53to65;','return decideTerminal65FourPrefixesThrough79;',wo)
w=swap(w,'query(values.flat,values.leftRows,values.third,limits)','query(values.leftRows,limits)',wo)
w=swap(w,'p196-third-terminal53-through65-v1','p196-terminal65-four-prefix-through79-result-v1',wo)
w=swap(w,'roots:result.roots.map(r=>({root:r.root,feasible:r.feasible,witness_steps:r.witness?.length??0}))','roots:result.roots.map(r=>({prefix:r.prefix,feasible:r.feasible,status:r.status}))',wo)
w=swap(w,'Computational only. Positive partial continuations are not cap witnesses. Complete and partial negative memos require later finite certificates. No original136-root reduction or55/56/57 profile premise is asserted.','Computational only. The complete6859 universe is independent of previously visited20. Positive guarded prefix paths are not cap witnesses. An interrupted classification gives UNKNOWN roots and no negative adoption. Finite Lean certificates remain required. No outgoing79 or239-to0 edge is evaluated.',wo)
w=swap(w,'root_classifications:result.roots.map(r=>({root:r.root,feasible:r.feasible})),result:resultPin,receipt','root_counts:{live:result.counts.live_roots,dead:result.counts.dead_roots,unknown:result.counts.unknown_roots},result:resultPin,receipt',wo)
assert inverse(w,wo)==worker0
(D/'run_terminal79_once.cjs').write_text(w);wp=pin(w)
binding=dict(schema='p196-terminal65-through79-driver-bindings-v1',ready=False,worker_path=str(D/'run_terminal79_once.cjs'),worker_pin=wp,source_path=str(R/'phase65_to79.js'),source_pin=query,boundary_path=str(R/'BOUNDARY.json'),boundary_pin=bp,output_root=str(OUT),node_path=bindings0['node_path'],source_review='PENDING_INDEPENDENT_SOURCE_REVIEW',control_review='PENDING_INDEPENDENT_CONTROL_REVIEW',limits=host_limits,inputs=boundary['inputs'],algorithm_limits=source_limits,driver_invocations=0,mathematical_invocations=0)
bindp=save('driver/DRIVER_BINDINGS.json',binding)
m=monitor0;mo=[]
m=swap(m,str(R.parent/'root_third_terminal65_execution'),str(OUT),mo)
oldline=next(x for x in m.splitlines() if x.startswith('BINDINGS_PIN='))
m=swap(m,oldline,'BINDINGS_PIN='+json.dumps(bindp,separators=(',',':')),mo)
m=swap(m,'P196.third-terminal65','P196.terminal65-through79',mo,m.count('P196.third-terminal65'))
before="    # Exclusive directory creation is the outer no-retry latch. An old output\n    # directory is never cleared, reused or modified by another invocation.\n    OUT.mkdir(mode=0o700,exist_ok=False)\n    started=time.monotonic();deadline=started+60;invocation_id=uuid.uuid4().hex"
after="    # Inert preparation exits before any output directory, latch or child.\n    started=time.monotonic();deadline=started+60\n    exact(HERE/'DRIVER_BINDINGS.json',BINDINGS_PIN)\n    authorized=json.loads((HERE/'DRIVER_BINDINGS.json').read_text())\n    if authorized.get('ready') is not True:\n        raise SystemExit('NOT_READY_NO_OUTPUT_LATCH_OR_QUERY')\n    if not re.fullmatch(r'[0-9a-f]{40}',authorized.get('source_review','')) or authorized['source_review']=='0'*40:\n        raise SystemExit('MISSING_INDEPENDENT_SOURCE_REVIEW')\n    if authorized.get('control_review')!=args.driver_review:\n        raise SystemExit('INDEPENDENT_CONTROL_REVIEW_MISMATCH')\n    # This exclusive directory is the no-retry latch. It is never cleared.\n    OUT.mkdir(mode=0o700,exist_ok=False)\n    invocation_id=uuid.uuid4().hex"
m=swap(m,before,after,mo)
m=swap(m,"'PARTIAL_COMPLETED_MEMO_RETAINED'","'PARTIAL_RESULT_RETAINED_NO_ROOT_NEGATIVES'",mo)
assert inverse(m,mo)==monitor0
ast.parse(m);(D/'monitor_once.py').write_text(m)
inv=save('driver/WHOLE_CONTROL_INVERSE.json',dict(schema='p196-terminal65-through79-full-control-inverse-v1',status='AUTHOR_STATIC_SOURCE_ONLY_NOT_INVOKED',baseline=dict(worker=pin(worker0),monitor=pin(monitor0),bindings=pin((BASE/'DRIVER_BINDINGS.json').read_bytes())),current=dict(worker=wp,monitor=pin(m),bindings=bindp,boundary=bp),worker_operations=wo,monitor_operations=mo,whole_inverse_verified=True,current_python_AST_only=True,worker_or_monitor_invocations=0,query_invocations=0,Lean_invocations=0))
save('driver/AUTHOR_CONTROLS.json',dict(schema='p196-terminal65-through79-control-author-record-v1',status='INERT_READY_FALSE_SOURCE_ONLY',worker=wp,monitor=pin(m),bindings=bindp,boundary=bp,inverse=inv,source=query,port_input=portpin,exact_input_field='leftRows',source_review_pending=True,control_review_pending=True,resource_scope=host_limits,algorithm_scope=source_limits,one_child=True,exclusive_output_latch=True,no_automatic_retry=True,partial_root_negatives_disallowed=True,raw_result_before_receipt=True,unknown_outcome_preserved=True,source_or_controller_invocations=0))
print(json.dumps(dict(boundary=bp,worker=wp,monitor=pin(m),bindings=bindp,inverse=inv,worker_operations=len(wo),monitor_operations=len(mo))))
