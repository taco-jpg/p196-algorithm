"""Compare saved obligation prefixes with exact retained Lean forest literals.
No transition function, recurrence, feasibility query or incoming enumeration is run.
"""
import collections, functools, hashlib, json, re
from pathlib import Path

ROOT = Path('/dev/shm/semantic_preimage171_earlier_closure/selected16_initial_provider')
EX = Path('/workspace/scratch/494839441414/frontier_selected16_early_graph_execution01')
EARLIER = Path('/dev/shm/semantic_preimage171_earlier_closure/generated')
THIRD = Path('/workspace/scratch/494839441414/frontier_third_negative_certificate/generated')

def pin(raw):
    if isinstance(raw, str): raw = raw.encode()
    return {'git_blob': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}

def read_json(path): return json.loads(path.read_bytes())
def dump(path, value): path.write_text(json.dumps(value, indent=2)+'\n')
checks=[]
def ck(name, condition):
    checks.append({'name':name, 'pass':bool(condition)})
    if not condition: raise ValueError(name)

result = read_json(EX/'RESULT.json')
ck('original_result_pin', pin((EX/'RESULT.json').read_bytes())['git_blob']=='a92d856ac5b2c1dd92680848c3b6145843f145f7')
artifacts={x['path']:x for x in result['artifacts']}
used=['SOURCE_CONTRACT.json','SELECTED_DECISIONS.json','RETAINED_INCOMING_CONTEXTS.json',
      'INITIAL_CANDIDATES.jsonl','OMITTED_CONTEXT_TRIPLES.jsonl','EXTERNAL_OBLIGATIONS.jsonl']
for f in used:
    ck('input_pin.'+f, pin((EX/f).read_bytes())=={k:artifacts[f][k] for k in ['git_blob','bytes','sha256']})

decls={}; sources=[]
def add_source(path, module, expected):
    raw=path.read_bytes();ck('source_pin.'+module,pin(raw)==expected);t=raw.decode()
    ns=re.search(r'^namespace (\S+)',t,re.M).group(1)
    sources.append({'module':module,'path':str(path),'pin':expected})
    pattern=r'^def (\w+)\s*:\s*(PrefixTree|Forest)\s*:=\s*(.*?)(?=\n(?:def|theorem|end|#)|\Z)'
    for m in re.finditer(pattern,t,re.M|re.S):
        name=ns+'.'+m[1];ck('unique_declaration.'+name,name not in decls)
        decls[name]={'namespace':ns,'name':m[1],'kind':m[2],'body':m[3].strip(),
                     'module':module,'source_pin':expected,'declaration_pin':pin(m[0].rstrip())}

for r in read_json(ROOT/'REFERENCE_INDEX.json')['files']:
    add_source(ROOT/'reference'/Path(*r['module'].split('.')).with_suffix('.lean.txt'),r['module'],r['pin'])
for base,key in [(THIRD,'files'),(EARLIER,'records')]:
    index=read_json(base/'SOURCE_INDEX.json')
    for r in index[key]:
        if re.search(r'(?:Tree\d+|ForcedTrees\d+)$',r['module']):
            add_source(base/r['path'],r['module'],r['pin'])

@functools.lru_cache(None)
def members(name):
    d=decls[name];body=d['body'];ns=d['namespace']
    tokens=re.findall(r'\.(?:node|empty|join|leaf)|[A-Za-z_][A-Za-z_0-9.]*|[0-9]+|[()\[\],]',body)
    ck('token_coverage.'+name,''.join(tokens)==re.sub(r'\s+','',body))
    at=0
    def walk():
        nonlocal at
        tok=tokens[at];at+=1
        if tok=='(':
            v=walk();ck('parenthesis.'+name,tokens[at]==')');at+=1;return v
        if tok=='.empty': return []
        if tok=='.leaf': return walk()
        if tok=='.join': return walk()+walk()
        if tok=='.node':
            left=walk();ck('row_start.'+name,tokens[at]=='[');at+=1;q=[]
            while tokens[at]!=']':
                if tokens[at]!=',': q.append(int(tokens[at]))
                at+=1
            at+=1;right=walk();return left+[tuple(q)]+right
        ref=tok if tok.startswith('W20ScalarT240.') else ('W20ScalarT240.'+tok if '.' in tok else ns+'.'+tok)
        ck('reference.'+name+'.'+ref,ref in decls)
        return list(members(ref))
    out=tuple(walk());ck('complete_expression.'+name,at==len(tokens));return out

ENS='W20ScalarT240.Terminal22Preimage171Earlier.'
TNS='W20ScalarT240.Terminal22PersistentThreeColumnFourCut.'
sets={};provider_rows=[]
for s in range(22,54):
    for kind,name in [('one',ENS+'oneTree'+str(s)),('two',ENS+'twoTree'+str(s)),('three',TNS+'threeTree'+str(s))]:
        qs=members(name);sets[name]=set(qs)
        provider_rows.append({'phase':s,'kind':kind,'name':name,'source':decls[name]['source_pin'],
                              'members':len(qs),'unique_members':len(sets[name]),
                              'members_pin':pin(json.dumps(qs,separators=(',',':'))+'\n')})
for name in decls:
    if name.startswith(ENS) and re.fullmatch(r'forced(?:One|Two)(?:22|23|24)_\d+Tree',decls[name]['name']):
        sets[name]=set(members(name))

def bindings(st):
    s=st['phase'];q=tuple(st['prefix']);k=st['retained_depth'];code=st.get('remaining_forced_code')
    out=[]
    for n,extra in [(ENS+'oneTree'+str(s),1),(ENS+'twoTree'+str(s),2),(TNS+'threeTree'+str(s),3)]:
        if n in sets and q[:k+extra] in sets[n]:out.append({'forest':n,'take':k+extra,'forced':False})
    if code is not None:
        for stem,extra in [('forcedOne',1),('forcedTwo',2)]:
            n=ENS+stem+str(s)+'_'+str(code)+'Tree'
            if n in sets and q[:k+extra] in sets[n]:out.append({'forest':n,'take':k+extra,'forced':True,'remaining_code':code})
    return out

short={'ONE_NEGATIVE','TWO_NEGATIVE','TWO_FORCED_NEGATIVE','THIRD_NEGATIVE','THIRD_FORCED_NEGATIVE'}
counts=collections.Counter();unresolved={};bound_unique={};phase_counts=collections.Counter()
with open(ROOT/'SHORTER_PROVIDER_COMPARISON.jsonl','w') as out:
    for line_no,line in enumerate(open(EX/'EXTERNAL_OBLIGATIONS.jsonl'),1):
        r=json.loads(line)
        if r['label'] not in short:continue
        st=r.get('state') or r.get('target');ck('shorter_state_present.'+str(line_no),isinstance(st,dict))
        bs=bindings(st);key=(r['label'],st['id']);counts[(r['label'],'bound' if bs else 'unbound')]+=1
        phase_counts[(r['label'],st['phase'],'bound' if bs else 'unbound')]+=1
        row={'original_line':line_no,'label':r['label'],'origin':r['origin'],'state':st,'bindings':bs,
             'status':'EXACT_LITERAL_PROVIDER_MEMBERSHIP' if bs else 'NO_MEMBERSHIP_IN_COMPARED_FORMAL_FORESTS'}
        out.write(json.dumps(row,separators=(',',':'))+'\n')
        (bound_unique if bs else unresolved).setdefault(key,row)

omitted_counts=collections.Counter();omitted_unbound=[]
with open(ROOT/'OMITTED_LITERAL_COMPARISON.jsonl','w') as out:
    for line_no,line in enumerate(open(EX/'OMITTED_CONTEXT_TRIPLES.jsonl'),1):
        r=json.loads(line);st={'phase':22,'prefix':r['prefix'],'retained_depth':12,'remaining_forced_code':None}
        bs=bindings(st);per=[]
        for variant in r['forced_variants']:
            st['remaining_forced_code']=variant['forced_code'];per.append({'selection_index':variant['selection_index'],'code':variant['forced_code'],'bindings':bindings(st)})
        all_bound=all(x['bindings'] for x in per)
        omitted_counts[(r['preimage'],'all_selected_codes_bound' if all_bound else 'unbound')]+=1
        row={'original_line':line_no,'preimage':r['preimage'],'context':r['context'],'triple_index':r['context_triple_index'],
             'prefix':r['prefix'],'unforced_bindings':bs,'per_selected_code':per,
             'status':'EXACT_LITERAL_MEMBERSHIP_FOR_ALL_SELECTED_CODES' if all_bound else 'UNRESOLVED_OMITTED_INITIAL_TRIPLE'}
        out.write(json.dumps(row,separators=(',',':'))+'\n')
        if not all_bound:omitted_unbound.append(row)

summary={'schema':'p196-selected16-existing-provider-literal-comparison-v1','status':'EXACT_LITERAL_COMPARISON_WITH_EXPLICIT_UNCOVERED_OBLIGATIONS',
 'source_count':len(sources),'parsed_tree_declarations':len(decls),'source_checks':len(checks),'provider_forests':provider_rows,
 'shorter_obligation_counts':[{'label':a,'status':b,'count':n} for (a,b),n in sorted(counts.items())],
 'shorter_unique_bound':len(bound_unique),'shorter_unique_unbound':len(unresolved),
 'shorter_by_phase':[{'label':a,'phase':b,'status':c,'count':n} for (a,b,c),n in sorted(phase_counts.items())],
 'omitted_counts':[{'preimage':a,'status':b,'count':n} for (a,b),n in sorted(omitted_counts.items())],
 'omitted_unbound':len(omitted_unbound),'original_result':pin((EX/'RESULT.json').read_bytes()),
 'qualification':'Membership comparison only. A memo label or missing membership is neither a new feasibility classification nor a proof of impossibility. Universal actual incoming coverage remains a separate finite Lean obligation.',
 'actions':{'transition_evaluations':0,'incoming_enumerations':0,'feasibility_queries':0,'Lean_invocations':0}}
dump(ROOT/'SOURCE_LITERAL_IDENTITY.json',{'sources':sources,'checks':checks,'definitions':decls})
dump(ROOT/'UNBOUND_SHORTER_STATES.json',list(unresolved.values()))
dump(ROOT/'UNBOUND_OMITTED_TRIPLES.json',omitted_unbound)
dump(ROOT/'SUMMARY.json',summary)
print(json.dumps({k:v for k,v in summary.items() if k not in ['provider_forests','shorter_by_phase']},indent=2))
