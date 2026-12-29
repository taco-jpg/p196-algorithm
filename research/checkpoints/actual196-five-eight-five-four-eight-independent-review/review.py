import hashlib
import itertools
import json
import pathlib
import re

HERE = pathlib.Path(__file__).resolve().parent
PACKETS = pathlib.Path('/workspace/scratch/02f47ca1bccf/m193-current-m234-m235')
SPECS = {
    'M234': ('FiveEightFiveFourEightIncoming', 'dfb077add48c11cfc33d40a4e1552bc7724ee4b6', 2, 16, 13),
    'M235': ('TwelveSevenNineSelectedContinuation', 'fabb42dd58cfb1c17efd018f58c0428eeace8aff', 3, 22, 19),
}
def pin(b):
    return {'bytes':len(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest()}
def same_pin(a,b):
    return all(a[k] == b.get(k,b.get('blob') if k == 'git_blob' else None) for k in ['bytes','git_blob','sha256'])
def declaration(text,name):
    m = re.search(r'^(?:private )?theorem\s+'+re.escape(name)+r'(.*?)\s*:=',text,re.M|re.S)
    assert m,name
    return m.group(0).removesuffix(':=').rstrip()
def low(q):
    out=[0]
    for x in q: out.append((x+out[-1])//10)
    return out
def high(q,e):
    out=[e]
    for x in reversed(q):out.append((x+out[-1])//10)
    return list(reversed(out))
def emitted(q,e):
    l,h=low(q),high(q,e)
    return (q[3]+l[3])%10+(q[3]+h[4])%10

for key,(short,commit,nend,ncaller,ninterfaces) in SPECS.items():
    folder=PACKETS/key
    source=(folder/'sources'/(short+'.lean.txt')).read_text()
    audit=(folder/'sources/ImportedAudit.lean.txt').read_text()
    api=json.loads((folder/'API_BINDINGS.json').read_text())
    deps=json.loads((folder/'DEPENDENCY_BINDINGS.json').read_text())
    binding=json.loads((folder/'ACTUAL_SOURCE_BINDING.json').read_text())
    checks=[]
    def ck(name,good,detail=None):
        checks.append({'name':name,'passed':bool(good),'detail':detail})
        assert good,(key,name)
    ck('whole exact source',same_pin(pin(source.encode()),api['source']))
    ck('whole exact audit',same_pin(pin(audit.encode()),api['audit']))
    ck('binding source/audit literal',same_pin(api['source'],binding['source']) and same_pin(api['audit'],binding['audit']))
    ck('no proof escape',not re.search(r'\b(sorry|admit|native_decide|axiom)\b',source+'\n'+audit))
    public=dict(re.findall(r'^theorem\s+(\w+)(.*?) := by',source,re.M|re.S))
    ck('complete endpoint set',len(public)==nend and len(api['endpoints'])==nend)
    ck('complete caller count',sum(len(x['argument_order']) for x in api['endpoints'])==ncaller)
    for x in api['endpoints']:
        full=x['full_name'];args=' '.join(x['argument_order'])
        ck(full+' complete raw type',public[x['name']]==x['raw_type'] and same_pin(pin(x['raw_type'].encode()),x['raw_type_pin']))
        ck(full+' full imported application','example'+x['raw_type']+' := by\n  exact '+full+' '+args in audit)
        ck(full+' axiom inventory', '#print axioms '+x['name'] in source and '#print axioms '+full in audit)
    suppliers=deps['complete_supplier_sources']
    corpus=source+'\n'+'\n'.join(x['body'] for x in suppliers.values())
    for name,body in api['complete_named_predicates'].items():
        ck(name+' entire predicate bound',body in corpus)
        ck(name+' actual imported definition printed',bool(re.search(r'^#print [^\n]*\.'+re.escape(name)+r'$',audit,re.M)))
    provider={x['module']:x for x in deps['accepted_provider_closure']}
    ck('exact accepted133 closure',len(provider)==133)
    ck('pending parent count',deps['pending_dependencies']==([] if key=='M234' else ['P196.Actual196NongrowthAdjacency.FiveEightFiveFourEightIncoming']))
    supplier_observations=[]
    for name,row in suppliers.items():
        observed=pin(row['body'].encode())
        ck(name+' whole supplier source identity',same_pin(observed,row['pin']))
        if row['module'] in provider:
            ck(name+' source equals accepted role',same_pin(observed,provider[row['module']]['source']))
        else:
            ck(name+' pending exact M234 source',key=='M235' and row['module'].endswith('.FiveEightFiveFourEightIncoming') and observed['git_blob']=='a3fcab47f7cb242e87f6d229c5dce6e0f6572c84')
        supplier_observations.append({'key':name,'module':row['module'],'source':observed})
    ck('complete supplier interface count',len(deps['complete_imported_interfaces'])==ninterfaces)
    for x in deps['complete_imported_interfaces']:
        row=suppliers[x['source_key']]
        ck(x['name']+' declaration exact',declaration(row['body'],x['name'].rsplit('.',1)[1])==x['header'] and same_pin(row['pin'],x['source_pin']))
    for name,body in deps['complete_predicates'].items():ck(name+' full dependency predicate',body in corpus)
    physical=[]
    unresolved_locations=[]
    for row in provider.values():
        ck(row['module']+' original import closure',set(row['imports'])<=set(provider)|{'Std','Lean','Init'})
        for role in ['source','object']:
            spec=row[role];p=pathlib.Path(spec.get('path','/nonexistent'))
            if p.is_absolute() and p.is_file():
                observed=pin(p.read_bytes());ck(row['module']+' '+role+' retained bytes',same_pin(observed,spec))
                physical.append({'module':row['module'],'role':role,'path':str(p),**observed})
            else:unresolved_locations.append({'module':row['module'],'role':role,'identity':spec})
    finite=[]
    if key=='M234':
        gate=json.loads((folder/'evidence/accepted_seven_six_gate.json').read_text())
        ck('old seven-six gate exact',pin((folder/'evidence/accepted_seven_six_gate.json').read_bytes())['git_blob']=='8e9932db23c627c92583ea031ca47d7fcc76dff1')
        ck('old seven-six advertised acceptance',deps['accepted_seven_six_gate']['status']=='PASSED_STRICT_REPLAY_IMPORTED15')
        for r,c in itertools.product(range(2),repeat=2):
            rows=[([14,3,11,2+4*r+9*c],[0,1,0,1,c],[1,0,1,c],None),([7,1,15,10+2*r+5*c],[0,0,0,1,1],[0,0,1,1],2+4*r+9*c),([3,10,17,4+r+3*c],[0,0,1,1,0],[0,1,1,0],10+2*r+5*c),([12,7,9,14+r+3*c],[0,1,0,0,1],[1,0,1,1],None)]
            for q,lo,hi,y in rows:
                outlets=[e for e in range(2) if high(q,e)[:4]==hi and (y is None or emitted(q,e)==y)]
                ck('physical scalar row '+str((r,c,q)),low(q)==lo and outlets==([0,1] if y is None else [1-c]))
                finite.append({'r':r,'c':c,'source':q,'low':low(q),'allowed_high4':outlets,'emitted_fourth':y})
        ck('paired width8 contradiction uses both SAME rows','paired_middle_width_ne_eight' in source and 'fhigh.trans ghigh.symm' in source and 'J H c equalG portsF portsG' in source)
        ck('width and clock are derived','8≤K ∧ K+2=W' in source and '0<(((k-1)-1)-1)-1' in source and 'have oldestWide : 8≤K := by omega' in source)
        semantic=[
            'Every predecessor is obtained at orbit196(k-1) from the original canonical predecessor theorem. Full pointwise joins, width and finite relations remain on that same witness.',
            'The discarded high-second growing branch uses accepted actual76 growing source head16, then the exact original inverse requires head3; no old76 theorem is reproved.',
            'The low-third branch reaches actual head1 with second15, contradicting the accepted all-time outer-one bound. Each nongrowing transition first establishes equal width.',
            'The four surviving rows are G14311, NG7115, NG31017, G1279 with common r,c. At initial width9 the two middle width8 rows force the same1-c to equal both1 and0; their digit functions remain distinct and their parameter c remains shared.',
            'The101610 wrapper keeps all v=8,9,17 values and applies the585 theorem to its same nongrowing source, retaining the physical high4=v%2.',
            'No actual occurrence, full family exclusion, closed recurrence or P196 solution is claimed.'
        ]
    else:
        parent=deps['parent_full_body']
        extension=deps['parent_extension']
        body=api['complete_named_predicates']['FiveEightFiveSelectedHistory']
        ck('entire parent literally retained before extension',parent+extension in body and api['parent_extension']['append_only'])
        ck('same oldest row passed to continuation','K (14+r+3*c) h' in source and 'canH wordH' in source)
        for b,u in itertools.product(range(2),repeat=2):
            q=[10,18,5+9*b,3+9*u];s=[5,9,2+5*b,11-10*b+5*u]
            ck('terminal growing ports '+str((b,u)),low(q)==[0,1,1,b,u] and all(high(q,e)[:4]==[1,1,b,u] for e in range(2)))
            outlets=[e for e in range(2) if high(s,e)[:4]==[0,0,0,1-b] and emitted(s,e)==3+9*u]
            ck('terminal nongrowing ports '+str((b,u)),low(s)==[0,0,0,0,1-b] and outlets==[1-u])
            finite.append({'b':b,'u':u,'growing_source':q,'nongrowing_source':s,'high4':outlets})
        ck('branches remain explicit','b<2 ∧ u<2 ∧ e<2' in source and '[5,9,2+5*b,11-10*b+5*u]' in source)
        ck('width8 obstruction retained','one_ten_ports_width_ne_eight' in source and 'exact Nat.zero_ne_one high' in source)
        semantic=[
            'The discarded1279 fourth17/18 branches terminate at original empty predecessor lists through only same-width nongrowing rows; widths are transported before the next completeness theorem is applied.',
            'The surviving sequence1279→63917→31918→110148→G1018(5+9b)(3+9u)→NG59(2+5b)(11-10b+5u) retains all five actual rows and maps, both b,u bits, and all physical port vectors.',
            'The terminal width5 case would require incompatible center parities for the two SAME-width rows. Width6 forces an impossible third/fourth reflection. The110148 physical fourth ports exclude its width8, giving oldest width at least8 and current width at least9.',
            'The refiner retains the complete M234 witness tuple as a literal predicate prefix. It applies the new1279 theorem on that same oldest h,K; fourth14/15 forces the existing c=0, then clock≥10 and width≥11 follow.',
            'M234 remains a pending dependency, and both59 third2/7 branches remain. This is a conditional source history, not a completed descent or P196 proof.'
        ]
    report={'schema':'p196-independent-source-api-review-v1','status':'SOURCE_API_PASS_NATIVE_PENDING','reviewer':'Root95','source_author':'Serotine659 / root/m193_research','reviewed_commit':commit,'module':api['module'],'source':api['source'],'audit':api['audit'],'source_origin':binding['source_origin'],'audit_origin':binding['audit_origin'],'endpoints':api['endpoints'],'complete_named_predicates':api['complete_named_predicates'],'complete_imported_interfaces':deps['complete_imported_interfaces'],'supplier_sources_checked':supplier_observations,'accepted_provider_count':133,'pending_dependencies':deps['pending_dependencies'],'physical_roles_checked':physical,'physical_locations_requiring_native_intake_binding':unresolved_locations,'checks':checks,'checks_passed':len(checks),'checks_failed':0,'finite_scalar_review':finite,'semantic_review':semantic,'source_edited':False,'native_invocations':0,'accepted_provider_builds':0,'accepted_provider_replays':0,'scope':'Full source, intended statements, same-witness joins, predicate bodies and imported interfaces reviewed. Physical native intake binding is separate where historical paths have changed; no proof acceptance is inferred.'}
    target=HERE/key;target.mkdir(exist_ok=True)
    (target/'COMBINED_REVIEW.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({'module':key,'status':report['status'],'checks':len(checks),'physical_roles':len(physical),'location_binding_pending':len(unresolved_locations),'report':pin((target/'COMBINED_REVIEW.json').read_bytes())},ensure_ascii=False))
