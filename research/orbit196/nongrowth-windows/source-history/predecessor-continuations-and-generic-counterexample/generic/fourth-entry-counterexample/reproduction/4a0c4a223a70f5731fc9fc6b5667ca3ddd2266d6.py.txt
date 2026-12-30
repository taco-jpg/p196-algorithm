from pathlib import Path
import json,hashlib,re,argparse
def encode(x): return json.dumps(x,indent=2)+'\n'
def pin(s):
    b=s.encode('utf-8') if isinstance(s,str) else s
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def declarations(source):
    matches=list(re.finditer(r'^(def|theorem) (\w+)\b',source,re.M));out=[]
    for m in matches:
        start=m.start();rest=source[start:]
        end=re.search(r'\n(?=/--|#print|end |(?:def|theorem) )',rest)
        span=rest[:end.start() if end else len(rest)]
        sep=':= by' if m[1]=='theorem' else ':='
        header=span.split(sep,1)[0]+sep
        out.append({'kind':m[1],'name':m[2],'start_byte':len(source[:start].encode()),'end_byte':len(source[:start+len(span)].encode()),'complete_header':header,'complete_span':span,'header_pin':pin(header),'span_pin':pin(span)})
    return out
def build(raw):
    checks=[]
    def check(name,condition):
        checks.append({'name':name,'pass':bool(condition)})
        assert condition,name
    source=raw['source'];closure=json.loads(raw['executed_closure']);plan=json.loads(raw['plan']);result=json.loads(raw['result']);endpoints=json.loads(raw['endpoints']);trans=json.loads(raw['object_transport']);driverhist=json.loads(raw['driver_history'])
    check('complete input role count',len(raw)==25)
    check('exact candidate source',pin(source)=={'blob':'efd0210e308f6046b29628c12bd837f6a899cfba','sha256':'ac441a09969265022f3f4f901fb3bba0b6f0698852463c48090069896635f34e','bytes':4261})
    check('frozen whole source',raw['frozen_source']==source)
    check('closure whole source',closure['candidate_source']==pin(source))
    check('plan whole source',plan['source']==pin(source))
    check('result whole source',result['source']==pin(source))
    check('candidate import',re.findall(r'^import (\S+)$',source,re.M)==closure['candidate_imports']==['P196.Actual196OneGrowthFirstHitWord'])
    check('native complete PASS',result['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT')
    check('same object unchanged',result['same_object_unchanged'] is True)
    check('all four accepted pairs unchanged',result['inputs_unchanged'] is True and result['input_modules']==4)
    check('zero parent rebuild',result['accepted_rebuilds']==0 and plan['accepted_rebuilds']==0)
    check('zero historical replay',plan['historical_proof_replays']==0)
    check('actual196 open',result['actual196_resolved'] is False)
    check('original fixture-free computation source',not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',source,re.M))
    check('fixed limits',closure['limits']=={'cpu_seconds':1200,'wall_seconds':1210,'address_space_bytes':8589934592,'threads':1})
    check('compiler hash',closure['compiler']['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
    check('checker hash',closure['checker']['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
    check('checker revision',closure['checker']['commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f')
    check('plan exact closure',plan['input_closure']==pin(raw['executed_closure']))
    check('result exact plan',result['plan']==pin(raw['plan']))
    check('result driver',result['driver']==pin(raw['driver']))
    check('closure driver',closure['driver']==pin(raw['driver']))
    check('full derivative current driver',driverhist['full_current']==raw['driver'])
    reverse=raw['driver']
    for i,e in enumerate(reversed(driverhist['edits'])):
        check('driver reverse unique '+str(i),reverse.count(e['new'])==1)
        reverse=reverse.replace(e['new'],e['old'])
    check('whole reversed driver',reverse==driverhist['full_prior'])
    check('prior driver identity',pin(reverse)==driverhist['prior_driver']==closure['prior_driver'])
    forward=reverse
    for i,e in enumerate(driverhist['edits']):
        check('driver forward unique '+str(i),forward.count(e['old'])==1)
        forward=forward.replace(e['old'],e['new'])
    check('whole forward driver',forward==raw['driver'])
    check('all exact endpoints',plan['endpoints']==result['endpoints']==closure['endpoints']==endpoints)
    ds=declarations(source);theorems=[x for x in ds if x['kind']=='theorem']
    check('all complete declarations',len(ds)==10 and len(theorems)==7)
    names=['GenericLowGrowthFourthCounterexample.'+x['name'] for x in theorems]
    check('source endpoint inventory',names==endpoints)
    check('print endpoint inventory',['GenericLowGrowthFourthCounterexample.'+x for x in re.findall(r'^#print axioms (\w+)$',source,re.M)]==endpoints)
    for d in ds:
        check('declaration span '+d['name'],source.encode()[d['start_byte']:d['end_byte']].decode()==d['complete_span'])
        check('complete header '+d['name'],d['complete_span'].startswith(d['complete_header']))
    docs=[]
    for i,row in enumerate(closure['rows']):
        text=raw['parent_source_'+str(i)]
        check('parent complete source '+str(i),pin(text)==row['source'])
        check('parent direct imports '+str(i),re.findall(r'^import (\S+)$',text,re.M)==row['imports'])
        docs.append({'module':row['module'],'source':row['source'],'object':row['object'],'imports':row['imports'],'full_text':text})
    expected_edges=[[row['module'],d] for row in closure['rows'] for d in row['imports'] if d.startswith('P196.')]+[[closure['module'],'P196.Actual196OneGrowthFirstHitWord']]
    check('complete project edges',closure['project_edges']==expected_edges and len(expected_edges)==4)
    check('complete standard edges',closure['standard_edges']==[['P196.Foundations.LychrelDigitSums','Std']])
    check('parent source sum',closure['source_bytes']==sum(x['source']['bytes'] for x in closure['rows']))
    check('parent object sum',closure['object_bytes']==sum(x['object']['bytes'] for x in closure['rows']))
    check('full input count',closure['expected_input_pairs']==4 and closure['expected_input_members']==8 and closure['nodes_with_candidate']==5)
    for stage in ['strict','official-replay','imported-axioms']:
        s=json.loads(raw[stage+'.json'])
        check(stage+' complete stage record',s==next(x for x in result['stages'] if x['name']==stage))
        check(stage+' status',s['status']=='PASS' and s['exit_code']==0 and s['wall_timeout'] is False)
        check(stage+' whole log',s['log_pin']==pin(raw[stage+'.log']))
        check(stage+' unchanged limits',s['limits']==closure['limits'])
        check(stage+' one assigned CPU',len(s['cpu_affinity'])==1)
    check('ordered three stages',[x['name'] for x in result['stages']]==['strict','official-replay','imported-axioms'])
    check('strict warning flags','-j1' in result['stages'][0]['command'] and '-DwarningAsError=true' in result['stages'][0]['command'])
    check('replay exact official checker',result['stages'][1]['command']==[closure['checker']['path'],closure['module']])
    check('imported warning flags','-j1' in result['stages'][2]['command'] and '-DwarningAsError=true' in result['stages'][2]['command'])
    axiom_pattern=r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for stage in ['strict','imported-axioms']:
        observed={}
        for m in re.finditer(axiom_pattern,raw[stage+'.log'],re.S):
            vals=[] if m[2] is None else [x.strip() for x in m[2].split(',') if x.strip()]
            check(stage+' unique endpoint '+m[1],m[1] not in observed)
            check(stage+' allowed axioms '+m[1],len(vals)==len(set(vals)) and set(vals)<={'propext','Classical.choice','Quot.sound'})
            observed[m[1]]=vals
        check(stage+' exact axiom order',list(observed)==endpoints)
        key='strict_axioms' if stage=='strict' else 'imported_axioms'
        check(stage+' exact axiom map',observed==result[key])
    check('same strict/imported axioms',result['strict_axioms']==result['imported_axioms'])
    check('five axiom-free endpoints',sum(not x for x in result['strict_axioms'].values())==5)
    check('exact imported audit source',raw['imported_audit_source']=='import '+closure['module']+'\n'+''.join('#print axioms '+x+'\n' for x in endpoints))
    check('object manifest raw identity',trans['raw_object']==result['object'])
    check('opaque complete text identity',pin(raw['opaque'])==trans['opaque_transport'])
    check('one new encode zero decode',trans['encoding_count']==1 and trans['decoding_count']==0)
    check('encoding reservation exact',trans['reservation']==pin(raw['encoding_reservation']))
    check('transport native identity',trans['native_result']==pin(raw['result']) and trans['source']==pin(source))
    arithmetic=json.loads(raw['arithmetic_report'])
    check('supplied original seed',arithmetic['decimal_seed']==99300070)
    check('original complete source word',arithmetic['supplied_single_word']==[9,16,3,0,0,3,16,9])
    check('original chain',arithmetic['decimal_values']==[99300070,106300469,1070304070,1774334771])
    check('preparation remains arithmetic-only',arithmetic['status']=='COMPUTED_ARITHMETIC_ONLY_NOT_LEAN_VERIFIED')
    check('native source has no actual196 theorem',all('orbit 196' not in x['complete_header'] for x in theorems))
    check('kernel decide source credit',source.count('by decide')>=9 and '  decide\n' in source)
    dispositions=[
      {'endpoint':names[0],'claim':'The displayed eight digits are the complete canonical representation of 99300070.','proof':'Kernel-checked finite digit bound, leading digit and positional value.'},
      {'endpoint':names[1],'claim':'Every source coefficient equals the complete symmetric word [9,16,3,0,0,3,16,9].','proof':'Kernel-checked Fin8 equality, then exact bounded-index conversion.'},
      {'endpoint':names[2],'claim':'Calculated final carry is1, actual width is9, and every output coefficient equals [10,6,10,3,0,3,10,6,10].','proof':'Kernel-checked finite calculated-carry and complete Fin9 output equalities.'},
      {'endpoint':names[3],'claim':'The exact existing LowGrowthWord holds on the computed image and actual nextWidth.','proof':'All eight adjacent digitWeight inequalities are checked, and all nine positions are proved unequal to9.'},
      {'endpoint':names[4],'claim':'The same source has prefix[9,16,3] and fourth coefficient0, hence not14.','proof':'Kernel decision on those exact five finite equalities/inequality.'},
      {'endpoint':names[5],'claim':'Three exact decimal steps reach1774334771; the preceding three values are not palindromes and the final value is.','proof':'Kernel evaluation of the existing reverseFuel-based step and Palindrome definitions.'},
      {'endpoint':names[6],'claim':'The unqualified universally quantified fourth-fourteen implication is false.','proof':'Apply the proposed universal statement to this same complete canonical witness and contradict its proved fourth coefficient.'}
    ]
    scope=[
      'This is one supplied generic counterexample, not a new actual196 orbit occurrence or exclusion.',
      'The original first-hit predicate hardcodes orbit196. No FirstHitSegment is instantiated or generalized.',
      'The original arithmetic report remains immutable. Its false actual196 flags mean no claimed actual196 membership, not a theorem of nonmembership.',
      'All finite computations are kernel checked; no native_decide or oracle is used.',
      'Four closed parent source/object pairs are reused byte exactly. Their full inherited mathematical review is not repeated.',
      'Strict warnings, pinned compiler/checker, one thread,8GiB,1200CPU and1210wall are unchanged.',
      'This new candidate alone has one strict stage, one same-object replay and one imported seven-endpoint audit.',
      'Only its new object is encoded once; no parent object, historical raw window or historical log is reopened.',
      'The exact original source and every full native stage/log/plan/result are retained.',
      'Current source has no repair or rejected Lean attempt. Driver has exactly three recorded literal substitutions.',
      'This result rejects the generic q3=14 route. Any stronger actual196 implication remains an independent obligation.',
      'Canonical adoption and independent source review are separate and pending.'
    ]
    current_closure={'schema':'p196.GenericFourth159.CurrentClosure.v1','status':'NATIVE_PASS7_PEER_AND_ADOPTION_PENDING','module':closure['module'],'source':pin(source),'object':result['object'],'imports':closure['candidate_imports'],'rows':closure['rows'],'project_edges':closure['project_edges'],'standard_edges':closure['standard_edges'],'counts':{'parents':4,'members':8,'nodes':5,'project_edges':4,'standard_edges':1,'endpoints':7},'complete_executed_closure':closure,'native_result':pin(raw['result']),'object_transport':pin(raw['object_transport']),'accepted_rebuilds':0,'parent_proof_replays':0,'historical_codecs':0}
    contract={'schema':'p196.GenericFourth159.CompleteCurrentContract.v1','author':'/root/orbit_route','status':'NATIVE_PASS7_PEER_AND_ADOPTION_PENDING','module':closure['module'],'source':pin(source),'complete_source':source,'object':result['object'],'complete_declarations':ds,'endpoints':endpoints,'endpoint_dispositions':dispositions,'complete_defining_documents':docs,'complete_current_closure':current_closure,'complete_plan':plan,'complete_native_result':result,'complete_opaque_transport_manifest':trans,'scope':scope,'actual196_credit':0,'candidate_findings':[],'candidate_changes':[]}
    history={'schema':'p196.GenericFourth159.CompleteHistory.v1','arithmetic_only_preparation':arithmetic,'arithmetic_script':raw['arithmetic_script'],'complete_driver_derivative':driverhist,'complete_preparation_script':raw['preparer'],'complete_encoding_reservation':json.loads(raw['encoding_reservation']),'complete_executed_closure':closure,'source_repairs':[],'failed_native_attempts':[],'qualification':scope[2]}
    bindings={'schema':'p196.GenericFourth159.CompleteBindings.v1','source':pin(source),'object':result['object'],'complete_source':source,'endpoints':endpoints,'native_result':pin(raw['result']),'parent_pairs':closure['rows'],'complete_plan':plan,'complete_stage_records':result['stages'],'complete_stage_logs':{n:raw[n+'.log'] for n in ['strict','official-replay','imported-axioms']},'full_input_pins':{k:pin(v) for k,v in raw.items()},'current_closure':current_closure,'math_dispositions':dispositions,'scope':scope}
    audit={'schema':'p196.GenericFourth159.AuthorDataAudit.v1','checks':checks,'counts':{'DATA':len(checks),'math_dispositions':len(dispositions),'scope':len(scope),'failed':sum(not x['pass'] for x in checks)},'status':'PASS','candidate_findings':[],'candidate_changes':[]}
    outputs={'complete-contract.json':contract,'current-closure.json':current_closure,'complete-bindings.json':bindings,'complete-history.json':history,'scope.json':{'schema':'p196.GenericFourth159.Scope.v1','scope':scope,'actual196_credit':0},'author-audit.json':audit}
    return {k:encode(v) for k,v in outputs.items()}
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--inputs',required=True);ap.add_argument('--outdir',required=True);a=ap.parse_args()
    raw=json.loads(Path(a.inputs).read_text())['inputs'];out=Path(a.outdir);assert not out.exists();out.mkdir()
    outputs=build(raw)
    for name,text in outputs.items():(out/name).write_text(text)
    (out/'output-map.json').write_text(encode({k:pin(v) for k,v in outputs.items()}))
    print(encode({'outputs':len(outputs),'counts':json.loads(outputs['author-audit.json'])['counts']}))
if __name__=='__main__':main()
