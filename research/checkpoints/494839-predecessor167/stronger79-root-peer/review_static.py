from pathlib import Path
import ast, hashlib, json

ROOT=Path('/workspace/scratch/494839441414')
S=ROOT/'frontier_third79_reopening_preparation'
C=ROOT/'semantic_third79_controls'
OUT=ROOT/'root_stronger79_review'
checks=[]
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def check(label,condition):
    if not condition:raise AssertionError(label)
    checks.append({'label':label,'pass':True})
def read(p):return json.loads(p.read_text())
def inverse(label,before,after,operations,left,right):
    f=before
    for op in operations:
        check(label+' forward region '+str(len(checks)),f.count(op[left])==op.get('count',1))
        f=f.replace(op[left],op[right],op.get('count',1))
    check(label+' whole forward',f==after)
    b=after
    for op in reversed(operations):
        check(label+' reverse region '+str(len(checks)),b.count(op[right])==op.get('count',1))
        b=b.replace(op[right],op[left],op.get('count',1))
    check(label+' whole inverse',b==before)

source=(S/'reopen_third_column_through79.js').read_text()
old=(C/'baseline/resume_third_column_to65.js').read_text()
si=read(S/'SOURCE_INVERSE.json')
check('source exact',pin(source)==si['current'])
check('predecessor exact',pin(old)==si['predecessor'])
inverse('source',old,source,si['operations'],'before','after')
api=read(S/'COMPLETE_API.json')
check('whole outer API',api['full_outer_function']==source)
for row in api['complete_inner_functions']:
    check('full function '+row['name'],source.encode()[row['start_byte']:row['end_byte']].decode()==row['full'])
    check('function pin '+row['name'],pin(row['full'])==row['full_pin'])
    if row.get('byte_exact'):
        check('old exact function '+row['name'],row['full']==row['previous']['full'] and row['full'] in old)
for row in api['complete_inline_helpers']:
    check('whole inline '+row['name'],row['full'] in source and row['full'] in old)
    check('inline pin '+row['name'],pin(row['full'])==row['pin'])
def declarations(value):
    if isinstance(value,list):
        for item in value:yield from declarations(item)
    elif isinstance(value,dict):
        if all(k in value for k in ['full','type','body','full_pin','type_pin','body_pin']):yield value
        else:
            for item in value.values():yield from declarations(item)
records=list(declarations([api['physical_primitives'],api['conditional_terminal_suppliers'],api['current_actual_companion']['full_api']]))
for row in records:
    name=row.get('name',row.get('qualified_name',row['full_pin']['git_blob']))
    for field in ['full','type','body']:
        check('complete API '+name+' '+field,pin(row[field])==row[field+'_pin'])
    middle=row['full'][len(row['type']):len(row['full'])-len(row['body'])]
    check('complete declaration assembly '+name,row['full'].startswith(row['type']) and row['full'].endswith(row['body']) and middle.strip()==row.get('delimiter',row.get('separator')).strip())
check('actual companion full source',pin(api['current_actual_companion']['full_source'])==api['current_actual_companion']['source'])

binding=read(C/'DRIVER_BINDINGS.json');boundary=read(C/'BOUNDARY.json')
check('inert ready',binding['ready'] is False and binding['source_review'] is None)
check('same input list',binding['inputs']==boundary['inputs'] and len(binding['inputs'])==14)
for row in binding['inputs']:check('authenticated raw '+row['argument'],pin(Path(row['path']).read_bytes())==row['pin'])
for field in ['source','worker','boundary']:check('control '+field,pin(Path(binding[field+'_path']).read_bytes())==binding[field+'_pin'])
for field,name in [('worker','driver/run_terminal_once.cjs'),('monitor','monitor_once.py')]:
    inv=read(C/(field.upper()+'_INVERSE.json'));before=(C/'baseline'/name).read_text();after=(C/name).read_text()
    check(field+' before pin',pin(before)==inv['before']);check(field+' after pin',pin(after)==inv['after'])
    inverse(field,before,after,inv['operations'],'old','new')
bi=read(C/'BINDINGS_INVERSE.json');before=read(C/'baseline/DRIVER_BINDINGS.json');restored=dict(binding)
for op in bi['operations']:
    k=op['field'];check('binding current '+k,restored[k]==op['after'])
    if op['had_before']:restored[k]=op['before']
    else:del restored[k]
check('bindings whole reverse',restored==before)
monitor=(C/'monitor_once.py').read_text();ast.parse(monitor)
check('ready before output latch',monitor.index("pending_binding.get('ready')")<monitor.index('OUT.mkdir'))
check('source peer before output latch',monitor.index("source_review=pending_binding")<monitor.index('OUT.mkdir'))
check('exact host bounds',binding['limits']=={'wall_seconds':60,'rss_bytes':2147483648,'node_old_space_mib':1536,'result_bytes':134217728,'sample_seconds':0.05})
check('exact algorithm bounds',binding['algorithm_limits']==boundary['algorithm_limits']=={'max_entered_states':2000000,'max_memo_buckets':500000,'max_transition_attempts':4000000,'max_elapsed_ms':30000})
check('future output absent',not Path(binding['output_root']).exists())
report={'schema':'P196.stronger79.root-static-comparison.v1','status':'PASS','checks':checks,'check_count':len(checks),'source':pin(source),'complete_functions':len(api['complete_inner_functions']),'complete_inline_helpers':len(api['complete_inline_helpers']),'complete_Lean_API_records':len(records),'input_files':14,'query_calls':0,'transition_calls':0,'Lean_calls':0}
(OUT/'COMPARISON.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':'PASS','checks':len(checks),'comparison':pin((OUT/'COMPARISON.json').read_bytes())}))
