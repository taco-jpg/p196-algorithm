#!/usr/bin/env python3
"""Pure source/API packaging; no Lean, transition query, object access or replay."""
from pathlib import Path
import hashlib, json, re

ROOT = Path(__file__).resolve().parent
CORE = 'P196.Direct196Overflow.BFiveNineFiveNineReturn'
SELECTED = 'P196.Direct196Overflow.BFiveNineFiveNineSelectedReturn'

def pin(data):
    if isinstance(data, str): data = data.encode()
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}

def save(name, obj):
    text = obj if isinstance(obj, str) else json.dumps(obj,ensure_ascii=False,indent=2)+'\n'
    (ROOT/name).parent.mkdir(parents=True,exist_ok=True)
    (ROOT/name).write_text(text)
    return pin(text)

def declarations(s):
    matches=list(re.finditer(r'^(private )?(def|theorem) (\w+)\b',s,re.M))
    out={}
    for i,m in enumerate(matches):
        stop=matches[i+1].start() if i+1<len(matches) else len(s)
        body=s[m.start():stop]
        end=body.find('\n#print axioms ')
        if end>=0:body=body[:end]
        # The final body ends before its namespace close.
        end=body.find('\nend Direct196Overflow.')
        if end>=0:body=body[:end]
        header,proof=body.split(':=',1)
        out[m.group(3)]={'visibility':'private' if m.group(1) else 'public',
            'kind':m.group(2),'header':header.rstrip(),'body':body.rstrip()+'\n',
            'rhs':proof.strip()}
    return out

def audit(module, source, calls):
    namespace=module.removeprefix('P196.')
    header=source[:source.index('macro ')] if 'macro ' in source else source[:source.index('def ')]
    header=header[header.index('namespace '):]
    # Avoid source-only documentary comments in the imported audit.
    rows=[f'import {module}',header.rstrip(),'']
    decls=declarations(source)
    for name,args in calls.items():
        decl=decls[name]
        h=decl['header'].replace('theorem '+name,'example',1)
        rows += [h+' :=\n  '+name+' '+args,'']
    for name,d in decls.items():
        if d['kind']!='def' or d['visibility']!='public':continue
        if name=='FiveNineFiveNineIncomingAt':binders='(n R : Nat) (q : Nat → Nat)'; args='n R q'
        else:binders='(t n : Nat) (d : Nat → Nat)';args='t n d'
        rows += [f'#check ({name} : Nat → Nat → (Nat → Nat) → Prop)',
            f'example {binders} :\n    {name} {args} = (\n  '+d['rhs']+') := rfl','']
    for name,d in decls.items():
        if d['visibility']=='public':rows += [f'#print axioms {namespace}.{name}']
    rows += [f'end {namespace}','']
    return '\n'.join(rows)

def target(module,source,audit_file,decls):
    return {'module':module,'source':pin(source),'audit':pin((ROOT/audit_file).read_bytes()),
        'imports':re.findall(r'^import (\S+)',source,re.M),
        'theorem_endpoints':[module.removeprefix('P196.')+'.'+n for n,d in decls.items()
                             if d['visibility']=='public' and d['kind']=='theorem'],
        'definition_endpoints':[module.removeprefix('P196.')+'.'+n for n,d in decls.items()
                                if d['visibility']=='public' and d['kind']=='def'],
        'status':'SOURCE_ONLY_UNCOMPILED'}

def graph_plan(providers,targets,pending=None):
    pending=pending or {}
    graph={m:r['imports'] for m,r in providers.items()}
    graph.update({m:r['imports'] for m,r in pending.items()})
    graph.update({m:r['imports'] for m,r in targets.items()})
    seen=set();order=[];active=set()
    def walk(m):
        if m in ('Lean','Std'):return
        assert m in graph,m
        if m in seen:return
        assert m not in active,('cycle',m)
        active.add(m)
        for x in graph[m]:walk(x)
        active.remove(m);seen.add(m);order.append(m)
    for m in targets:walk(m)
    assert seen==set(graph),('unused nodes',set(graph)-seen)
    return {'schema':'P196.5959.SourceDependencyPlan.v1','status':'SOURCE_ONLY_UNCOMPILED',
        'providers':providers,'pending_providers':pending,'targets':targets,
        'accepted_provider_count':len(providers),'pending_provider_count':len(pending),
        'target_count':len(targets),'node_count':len(graph),'graph':graph,'topological_order':order,
        'standard_runtime_roots':sorted({x for xs in graph.values() for x in xs if x in ('Lean','Std')}),
        'old124_origin':pin((ROOT/'references/old124.plan.json').read_bytes()),
        'qualification':'Every original124 row remains literal. Added144 historical rows retain original whole metadata and three-gate qualifications; overlapping metadata tables are compared only by exact source/object/import triples. No old gate is replayed or upgraded.',
        'native_actions':0,'accepted_dependency_rebuilds':0,'accepted_dependency_replays':0,
        'restoration_actions':0,'transition_queries':0}

def main():
    core=(ROOT/'BFiveNineFiveNineReturn.lean').read_text()
    selected=(ROOT/'BFiveNineFiveNineSelectedReturn.lean').read_text()
    dc,ds=declarations(core),declarations(selected)
    ac='BFiveNineFiveNineReturn.full1.audit.lean'
    ass='BFiveNineFiveNineSelectedReturn.full3.audit.lean'
    save(ac,audit(CORE,core,{'previous_five_nine_five_nine':'t n d can head'}))
    save(ass,audit(SELECTED,selected,{
        'refine_five_nine_five_nine':'t n d history',
        'previous_five_nine_five_nine_selected':'t n d can head',
        'selected_preserves_five_nine_five_nine':'t n d history'}))
    tc,ts=target(CORE,core,ac,dc),target(SELECTED,selected,ass,ds)
    base=json.loads((ROOT/'references/old124.plan.json').read_text())['providers']
    extended=json.loads((ROOT/'references/144.closure_rows.json').read_text())
    accepted=dict(base)
    for m,row in extended.items():
        if m not in accepted:accepted[m]=row
        else:
            for k in ('source','object'):
                assert all(row[k][x]==accepted[m][k][x] for x in ('bytes','sha256','git_blob'))
            assert row['imports']==accepted[m]['imports']
    pcore=graph_plan(base,{CORE:tc})
    pselected=graph_plan(accepted,{SELECTED:ts},{CORE:tc})
    pbatch=graph_plan(accepted,{CORE:tc,SELECTED:ts})
    save('dependency_plan.core.json',pcore)
    save('dependency_plan.selected.json',pselected)
    save('dependency_plan.json',pbatch)
    save('public_contracts.json',{'core':{n:d for n,d in dc.items() if d['visibility']=='public'},
                                  'selected':{n:d for n,d in ds.items() if d['visibility']=='public'}})
    body=dc['FiveNineFiveNineEarlierAt']['rhs']
    selectedbody=ds['FiveNineFiveNineSelectedAt']['rhs']
    prefix,old=body.split('∃ (r : Nat → Nat) (R : Nat),\n',1)
    old=old.strip()
    wanted=prefix+'∃ (r : Nat → Nat) (R : Nat),\n    ('+old+') ∧\n    (carry (columnSum r R) R=1 → carry (columnSum r R) (R-1)=1)'
    norm=lambda s:re.sub(r'\s+','',s)
    assert norm(wanted)==norm(selectedbody)
    save('definition_inverse.json',{'original_body':body,'selected_body':selectedbody,
        'original_witness_body':old,'appended_body':'carry (columnSum r R) R=1 → carry (columnSum r R) (R-1)=1',
        'exact_whitespace_normalized_construction':True,
        'witnesses_preserved':['r','R'],'same_body_as_one_conjunct':True,
        'native_validation':False})
    print(json.dumps({'core':tc,'selected':ts,'counts':{
        'core':pcore['node_count'],'selected':pselected['node_count'],'batch':pbatch['node_count']},
        'pending':1},ensure_ascii=False,indent=2))

if __name__=='__main__':main()
