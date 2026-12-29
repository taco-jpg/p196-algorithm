#!/usr/bin/env python3
"""Reproducible source/identity inspection only; never invokes Lean or a checker."""
from pathlib import Path
import hashlib
import json
import re
from build_packet import declarations, pin, graph_plan

ROOT = Path(__file__).resolve().parent
CORE = 'P196.Direct196Overflow.BFiveNineFiveNineReturn'
SELECTED = 'P196.Direct196Overflow.BFiveNineFiveNineSelectedReturn'
TEN = 'P196.Direct196Overflow.BTenEighteenZeroNineReturn'
NINE = 'P196.Direct196Overflow.BThreeFourNineReturn'
FOURTEEN = 'P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen'
checks = []

def check(name, condition, evidence=None):
    checks.append({'name': name, 'pass': bool(condition), 'evidence': evidence})
    if not condition:
        raise AssertionError(name)

def read(name):
    return (ROOT/name).read_text()

def obj(name):
    return json.loads(read(name))

def norm(s):
    return re.sub(r'\s+', '', s)

def imports(s):
    return re.findall(r'^import (\S+)', s, re.M)

def literal_decl(s, name):
    m = re.search(r'^(private )?(theorem|def|abbrev) '+re.escape(name)+r'\b', s, re.M)
    if m is None:
        raise AssertionError('missing declaration '+name)
    z = re.search(r'^(?:private )?(?:theorem|def|abbrev|inductive|macro|namespace|end) |^#print', s[m.end():], re.M)
    stop = m.end()+z.start() if z else len(s)
    body = s[m.start():stop].rstrip()
    # Preserve the exact declaration itself, excluding trailing documentation.
    end = body.find('\n\n-- Existing declaration:')
    if end >= 0:
        body = body[:end]
    header, rhs = body.split(':=', 1)
    return {'private': bool(m.group(1)), 'kind': m.group(2),
            'header': header.rstrip(), 'body': body+'\n', 'rhs': rhs.strip()}

def source_for(module, row):
    candidates = [ROOT/'references'/f'{module}.lean',
                  ROOT/'references/additions'/f'{module}.lean']
    if module == FOURTEEN:
        candidates.insert(0, ROOT/'references/FourteenFourThirdEighteen.source.lean')
    if row['source'].get('path'):
        candidates.append(Path(row['source']['path']))
    if row['source'].get('local_path'):
        candidates.append(Path(row['source']['local_path']))
    path = next((p for p in candidates if p.is_file()), None)
    if path is None:
        raise AssertionError('source unavailable '+module)
    data = path.read_bytes()
    actual = pin(data)
    for k in ('bytes', 'sha256', 'git_blob'):
        check('source identity '+module+' '+k, actual[k] == row['source'][k],
              {'expected':row['source'][k], 'actual':actual[k]})
    text = data.decode()
    check('literal imports '+module, imports(text) == row['imports'], row['imports'])
    return text

def main():
    core = read('BFiveNineFiveNineReturn.lean')
    selected = read('BFiveNineFiveNineSelectedReturn.lean')
    dc, ds = declarations(core), declarations(selected)
    pc = obj('dependency_plan.core.json')
    ps = obj('dependency_plan.selected.json')
    pb = obj('dependency_plan.json')
    original = obj('references/old124.plan.json')['providers']
    historical = obj('references/144.closure_rows.json')
    check('old124 count', len(original) == 124)
    check('core original124 whole rows', pc['providers'] == original)
    check('combined original124 whole rows', all(pb['providers'][m] == r for m,r in original.items()))
    additions = {m:r for m,r in historical.items() if m not in original}
    check('ten added existing suppliers', len(additions) == 10)
    check('all ten added rows literal', all(pb['providers'][m] == r for m,r in additions.items()))
    for m in sorted(original):
        other = historical[m]
        for k in ('source', 'object'):
            check('overlap exact '+m+' '+k,
                  all(original[m][k][x] == other[k][x] for x in ('bytes','sha256','git_blob')))
        check('overlap imports '+m, original[m]['imports'] == other['imports'])
    texts = {m:source_for(m,r) for m,r in pb['providers'].items()}
    for label, plan, expected in [('core',pc,(124,0,1,125)),
                                  ('selected',ps,(134,1,1,136)),
                                  ('combined',pb,(134,0,2,136))]:
        regenerated = graph_plan(plan['providers'], plan['targets'], plan['pending_providers'])
        check(label+' exact minimal graph', regenerated == plan)
        check(label+' counts', tuple(plan[k] for k in
              ('accepted_provider_count','pending_provider_count','target_count','node_count')) == expected)
        check(label+' sole standard roots', plan['standard_runtime_roots'] == ['Lean','Std'])
        check(label+' no actions claimed', all(plan[k] == 0 for k in
              ('native_actions','accepted_dependency_rebuilds','accepted_dependency_replays',
               'restoration_actions','transition_queries')))
    check('core exact imports', imports(core) == ['Lean',TEN])
    check('selected exact imports', imports(selected) == [CORE,FOURTEEN])

    for label, text, decls, audit_name, counts in [
            ('core',core,dc,'BFiveNineFiveNineReturn.full1.audit.lean',(1,2)),
            ('selected',selected,ds,'BFiveNineFiveNineSelectedReturn.full3.audit.lean',(3,1))]:
        audit = read(audit_name)
        public = {n:d for n,d in decls.items() if d['visibility']=='public'}
        actual_counts = (sum(d['kind']=='theorem' for d in public.values()),
                         sum(d['kind']=='def' for d in public.values()))
        check(label+' endpoint counts',actual_counts == counts)
        check(label+' no admissions',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',
              re.sub(r'--[^\n]*|/\-![\s\S]*?\-/', '', text)))
        check(label+' no bare by_contra', 'by_contra' not in text)
        check(label+' frozen options',all(x in text and x in audit for x in
              ['set_option autoImplicit false','set_option Elab.async false',
               'set_option maxHeartbeats 1000000']))
        namespace = (CORE if label=='core' else SELECTED).removeprefix('P196.')
        for name,d in public.items():
            check(label+' source axiom print '+name,
                  '#print axioms '+namespace+'.'+name in text)
            check(label+' audit axiom print '+name,
                  '#print axioms '+namespace+'.'+name in audit)
            if d['kind']=='theorem':
                expected_header=d['header'].replace('theorem '+name,'example',1)
                check(label+' complete theorem audit '+name, expected_header+' :=' in audit)
            else:
                check(label+' typed predicate check '+name,
                      '#check ('+name+' : Nat → Nat → (Nat → Nat) → Prop)' in audit)
                check(label+' whole predicate rfl '+name, d['rhs']+') := rfl' in audit)
        check(label+' plan exact source',pb['targets'][CORE if label=='core' else SELECTED]['source'] == pin(text))
        check(label+' plan exact audit',pb['targets'][CORE if label=='core' else SELECTED]['audit'] == pin(audit))
    main_header = dc['previous_five_nine_five_nine']['header']
    check('generic entry has only canonical and head4',norm(main_header) == norm('''
      theorem previous_five_nine_five_nine (t n : Nat) (d : Nat → Nat)
        (can : Canonical (orbit 196 t) d n)
        (head : wordPrefix (columnSum d n) 4=[5,9,5,9]) :
        FiveNineFiveNineEarlierAt t n d'''))
    check('one actual predecessor selection',core.count('ZeroGapASecondActual.previous_columns') == 1)
    check('consumer never selects a predecessor','previous_columns' not in selected)
    check('consumer uses supplied original witness',
          'obtain ⟨can,head,room,clock,r,R,old⟩ := history' in selected and
          'refine ⟨can,head,room,clock,r,R,old,?_⟩' in selected)
    check('projection retains exact old body','exact ⟨can,head,room,clock,r,R,old⟩' in selected)
    inverse=obj('definition_inverse.json')
    old=dc['FiveNineFiveNineEarlierAt']['rhs']
    prefix,witness=old.split('∃ (r : Nat → Nat) (R : Nat),\n',1)
    wanted=prefix+'∃ (r : Nat → Nat) (R : Nat), ('+witness.strip()+') ∧ ('+inverse['appended_body']+')'
    check('selected whole-parent construction inverse',norm(wanted)==norm(ds['FiveNineFiveNineSelectedAt']['rhs']))
    check('inverse file binds actual RHS',inverse['original_body']==old and
          inverse['selected_body']==ds['FiveNineFiveNineSelectedAt']['rhs'])

    ten_names=['NgCell','ng_cell','ng_old_inverse','ng_zero_one_nine',
               'actual_width_at_least_three','nongrowing_next_cut','growing_next_cut']
    used_ten=set(re.findall(r'accepted5959Ten\[(\w+)\]',core))
    used_nine=set(re.findall(r'accepted5959ThreeFourNine\[(\w+)\]',core))
    check('seven exact acceptedTen aliases',used_ten==set(ten_names))
    check('one exact accepted349 alias',used_nine=={'ng_one_zero_nine'})
    donor_declarations={}
    for module,names in [(TEN,ten_names),(NINE,['NgCell','ng_one_zero_nine'])]:
        for name in names:
            dec=literal_decl(texts[module],name)
            check('accepted private declaration exists '+module+'.'+name,dec['private'])
            donor_declarations[module+'.'+name]={'source':pb['providers'][module]['source'],**dec}
    check('NgCell definitions literally identical',
          donor_declarations[TEN+'.NgCell']['body']==donor_declarations[NINE+'.NgCell']['body'])
    check('correct official private module names',
          'let supplier := `'+TEN in core and 'let supplier := `'+NINE in core and
          core.count('Lean.mkPrivateNameCore supplier (space ++ n.getId)')==2)
    for key,dec in donor_declarations.items():
        check('no literal private donor proof copied '+key,dec['body'].strip() not in core)
    public_calls={
      'P196.Actual196FourteenSourceNineReturnSlice01':['prefix_four','image_four','growing_four_frame','nongrowing_prefix'],
      'P196.Actual196FourteenSourceNineReturnSlice02':['actual_width_five_three'],
      'P196.Actual196FourteenSourceNineReturnSlice03':['growing_actual_interior_balance'],
      'P196.Actual196TwoFourteenOuterMiddleRows':['five_seven_nine_nongrowing_source'],
      'P196.Actual196FourteenSourceEighteenZeroReturnStructure':['prefix_two'],
      'P196.Foundations.LychrelDigitSums':['Admissible','carry_bounded','folded_carry_transition','canonical_admissible'],
      'P196.Direct196Overflow.ZeroGapASecondActual':['previous_columns'],
      FOURTEEN:['actual196_fourteen_four_third_history']}
    for module,names in public_calls.items():
        for name in names:
            dec=literal_decl(texts[module],name)
            check('public declaration visibility '+module+'.'+name,not dec['private'])
            donor_declarations[module+'.'+name]={'source':pb['providers'][module]['source'],**dec}
    check('three accepted interior-balance applications',core.count(':= growing_actual_interior_balance')==3)
    check('accepted579 adapter once',core.count('Actual196TwoFourteenOuterAncestry.five_seven_nine_nongrowing_source')==1)
    check('actual144 application once',selected.count('FourteenFourThirdEighteen.actual196_fourteen_four_third_history')==1)
    check('same actual144 row and own width','(t-1) R r (by omega) canR pair).1' in selected)
    check('no late graph premise',all(x not in core+selected for x in ['late_prefix_mem','FwdW3','101 ≤','101≤']))
    check('neutral nine both public arms retained',
          'wordPrefix q 4=[2,9+5*a,12,14-10*a+5*b]' in core and
          'b<2 ∧ b≤a' in core)
    check('growing fourth bit retained','wordPrefix q 4=[14,4+9*a,1+9*b,8+9*c]' in core)
    check('growing far fourth bit retained','carry q 4=c ∧ carry q (R-4)=f' in core)
    check('growing reverse transition retained','SevenColumn.carry (8+9*c) f=c' in core)
    check('nongrowing full raw relation retained','NoOverflow [5,9,5,9] (wordPrefix q 4) 0 0' in core)
    check('growing full raw relation retained','OverflowTail [9,5,9] (segment q 1 3) 14 1 1' in core)
    check('R7 corner retained','(R=7 → c=0 ∧ f=b)' in core)
    check('R8 nongrowing corner retained','(R=8 → a=1 ∧ b=0)' in core)
    check('R8 growing corner retained','(R=8 → f=c)' in core)
    check('all four nongrowing cuts',core.count('accepted5959Ten[nongrowing_next_cut]')==4)
    check('all four growing cuts',core.count('accepted5959Ten[growing_next_cut]')==4)
    check('current width derived','private theorem room_five_nine_five_nine' in core and ': 8≤n := by' in core)
    check('all five small current widths handled','n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7' in core)
    check('own predecessor age derived','actual_width_five_three (t-1) R r (by omega) canR' in core)
    check('whole finite map retained','(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)' in core)
    record=obj('references/FourteenFourThirdEighteen.result.json')
    check('144 actual accepted result flag',record['accepted'] is True)
    check('144 original exactly three stages',[x['kind'] for x in record['stages']]==['compile','replay','audit'])
    check('144 source matches recorded result',record['source']==pin(read('references/FourteenFourThirdEighteen.source.lean')))
    check('144 audit matches recorded result',record['audit']==pin(read('references/FourteenFourThirdEighteen.audit.lean')))
    check('144 object identity unchanged',all(record['object'][k]==pb['providers'][FOURTEEN]['object'][k]
          for k in ('bytes','sha256','git_blob')))
    for stage in record['stages']:
        check('144 recorded '+stage['kind']+' passes',stage['returncode']==0 and stage['status']=='PASS' and not stage['timed_out'])
        check('144 recorded '+stage['kind']+' same object',stage['object_after']==record['object'])
    check('144 original record pin',pin(read('references/FourteenFourThirdEighteen.result.json'))['git_blob']=='74703ad534162d8ac16594b3ae633d1c9c7dffb8')
    comments=[obj('references/issue505.comment.'+x+'.json') for x in ['8112003308','8136809071']]
    check('Root95 recorded supplier abbreviation','FourteenFourThirdEighteen' in comments[0]['body'] and
          'source74c250a1/object7616bcac4b5f69ac14781dff970feb3771a57bde' in comments[0]['body'])
    check('owned5959 scope in central ledger','5959' in comments[1]['body'] and 'issue_frontier' in comments[1]['body'])
    lookup=obj('references/exact_5959_code_lookup.json')
    check('bounded exact source-name lookup empty',lookup['structuredContent']['results']==[])
    (ROOT/'used_api_declarations.json').write_text(json.dumps(donor_declarations,ensure_ascii=False,indent=2)+'\n')
    report={'schema':'P196.5959.AuthorChecks.v1','status':'PASS_SOURCE_ONLY_UNCOMPILED',
            'independent_peer':False,'native_validation':False,
            'executed_checks':len(checks),'failed_checks':sum(not x['pass'] for x in checks),
            'checks':checks,
            'scope':'Text, identity, exact declaration/audit correspondence and dependency inspection only. Semantic argument is separately authored; no kernel acceptance is inferred.',
            'new_native_actions':0,'old_native_replays':0,'object_reads':0,'object_restorations':0,
            'original_transition_queries':0,'accepted_proof_copies_in_new_sources':0}
    (ROOT/'author_checks.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({'checks':report['executed_checks'],'failed':report['failed_checks'],
                      'core':pin(core),'selected':pin(selected),'status':report['status']}))

if __name__=='__main__':
    main()
