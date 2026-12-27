"""Independent saved-record/source comparison. Does not evaluate a transition."""
from pathlib import Path
import base64
import collections
import gzip
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/494839441414')
AUTHOR = ROOT / 'root_fourth_chosen_lift/finite_certificate/packet01'
ORIGINAL = ROOT / 'root_fourth_chosen_lift'
OUT = Path(__file__).resolve().parent
RESULT_PIN = {'git_blob':'840d4399766b4cb3bf6d69eb4508495c7458546b','bytes':1248669,'sha256':'af0c2f5e68380837ce85b8ed62877678f565795f9df5e13ee9eae522c675fb25'}
OCCURRENCE_PIN = '7cec68eeb1dcaa00a2e54741333d3414477416c4'
checks = []

def pin(raw):
    return {'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}

def strict(raw):
    def pairs(xs):
        d = {}
        for k,v in xs:
            if k in d:
                raise AssertionError('duplicate JSON key: '+k)
            d[k] = v
        return d
    return json.loads(raw, object_pairs_hook=pairs)

def check(name, condition, **evidence):
    item = {'check':name,'pass':bool(condition),**evidence}
    checks.append(item)
    if not condition:
        raise AssertionError(name)

def write(name, value):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = (json.dumps(value,ensure_ascii=False,indent=2)+'\n').encode()
    with path.open('xb') as f:
        f.write(raw)
    return {'path':name,**pin(raw)}

def whole_blocks(text):
    starts = list(re.finditer(r'(?m)^(structure|def|theorem) ([A-Za-z0-9_]+)',text))
    records = []
    for m in starts:
        stop = re.search(r'(?m)^(?:structure|def|theorem) |^#print axioms |^end ',text[m.end():])
        end = m.end()+stop.start() if stop else len(text)
        records.append({'name':m[2],'kind':m[1],'full':text[m.start():end]})
    return records

def compact(xs):
    return json.dumps(xs,separators=(',',':'))

def theorem_text(i):
    return f'theorem case{i:03d}_checked : checkB case{i:03d}=true := by decide +kernel\n\n'

index_raw = (AUTHOR/'INDEX.json').read_bytes()
check('exact_author_index',pin(index_raw)['git_blob']=='9e2513daf7700dcfc5eca354cddee4733d956862')
idx = strict(index_raw)
manifest = strict((AUTHOR/'MANIFEST.json').read_bytes())
files = {}
for f in idx['files']:
    raw = (AUTHOR/f['path']).read_bytes()
    check('author_file_pin:'+f['path'],all(pin(raw)[k]==f[k] for k in ('git_blob','bytes','sha256')))
    files[f['path']] = {'pin':pin(raw),'text':raw.decode()}
check('unique_author_paths',len(files)==len(idx['files'])==33)
check('manifest_scope',manifest['subjects']==23 and manifest['finite_groups']==21 and manifest['cases']==189 and manifest['axiom_commands']==236)
check('source_only_status',manifest['status']==idx['status']=='SOURCE_ONLY_NOT_INVOKED')
check('no_claimed_replay',manifest['query_replays']==manifest['finite_predicate_evaluations_in_serializer']==0)

tr = strict((AUTHOR/'case-bindings/TRANSPORT.json').read_bytes())
packed = base64.b64decode(''.join((AUTHOR/p['path']).read_text().strip() for p in tr['parts']),validate=True)
check('case_binding_packed_pin',pin(packed)==tr['packed'])
raw_bindings = gzip.decompress(packed)
check('case_binding_raw_pin',pin(raw_bindings)==tr['raw'])
check('case_binding_logical_role',tr['raw_git_blob_role']=='LOGICAL_HASH_ONLY')
bindings = strict(raw_bindings)
check('case_binding_count',len(bindings['cases'])==189)
check('case_binding_no_replay',bindings['transitions_reevaluated']==bindings['old_queries_replayed']==0)

result_raw = (ORIGINAL/'execution01/RESULT_DATA.json').read_bytes()
check('exact_original_result',pin(result_raw)==RESULT_PIN)
result = strict(result_raw)
check('complete_result_counts',result['complete'] is True and result['counts']=={'selected_decisions':189,'lifted':0,'chosen_path_failures':189,'unknown':0})
check('original_result_replay_counters',all(result[k]==0 for k in ('old_queries_replayed','incoming_triples_enumerated','Lean_invocations','original_root_exclusions_claimed')))
check('source_computational_status',result['status']=='COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED')
check('width16_qualification','Width>=16' in result['qualification'] and 'No full-cap construction or root exclusion' in result['qualification'])
check('manifest_and_binding_result',manifest['result']==bindings['input']==RESULT_PIN)

occurrence_path = ROOT/'frontier_fourth_chosen_lift_review/SAVED_OCCURRENCE_COMPARISON.json'
occurrence_raw = occurrence_path.read_bytes()
check('prior_whole_occurrence_comparison',pin(occurrence_raw)['git_blob']==OCCURRENCE_PIN)
occurrences = strict(occurrence_raw)
check('prior_occurrence_count',occurrences['count']==len(occurrences['selected'])==189)
check('prior_occurrence_no_replay',occurrences['transition_evaluations']==occurrences['query_calls']==0)

auth = strict((ORIGINAL/'execution01/INPUT_AUTHENTICATION.json').read_bytes())
lock = strict((ORIGINAL/'execution01/INVOCATION_LOCK.json').read_bytes())
process = strict((ORIGINAL/'host01/PROCESS.json').read_bytes())
start = strict((ORIGINAL/'host01/STARTED.json').read_bytes())
stdout_raw = (ORIGINAL/'host01/STDOUT.txt').read_bytes()
stderr_raw = (ORIGINAL/'host01/STDERR.txt').read_bytes()
stdout = strict(stdout_raw)
check('custody_stdout_stderr',pin(stdout_raw)==process['stdout'] and pin(stderr_raw)==process['stderr'])
check('custody_result',process['result']==stdout['result']==RESULT_PIN)
check('custody_one_successful_child',process['returncode']==0 and process['termination'] is None and process['error'] is None and process['launch_attempts']==1 and process['child_process_started'] is True)
check('custody_worker_source',process['source']==start['source']==lock['source']==pin((ORIGINAL/'lift_saved_paths.py').read_bytes()) and process['source']['git_blob']=='4a31c7ee969e1f1d35c7723843e2d3d65cad38ba')
check('custody_limits',process['wall_limit_seconds']==30 and process['address_space_limit_bytes']==1073741824 and lock['limits']==result['limits']=={'seconds':20,'states':240000,'transitions':500000,'result_bytes':67108864})
check('custody_observed_bounds',0<process['elapsed_seconds']<30 and 0<stdout['final_observed_elapsed_seconds']<20 and RESULT_PIN['bytes']<67108864)
check('custody_exact_inputs',auth==result['inputs'] and {k:{x:v[x] for x in ('git_blob','bytes','sha256')} for k,v in auth.items()}==occurrences['inputs'])
for name,f in auth.items():
    check('input_pin:'+name,all(pin((ROOT/f['path']).read_bytes())[k]==f[k] for k in ('git_blob','bytes','sha256')))

source_records = []
declarations = []
print_records = []
source_by_group = {}
for f in manifest['sources']:
    path = f['path']; text = files[path]['text']
    check('manifest_source_pin:'+path,files[path]['pin']=={k:f[k] for k in ('git_blob','bytes','sha256')})
    namespace = re.search(r'(?m)^namespace (\S+)',text)[1]
    imports = re.findall(r'(?m)^import (\S+)$',text)
    prints = re.findall(r'(?m)^#print axioms (\S+)$',text)
    blocks = whole_blocks(text)
    stripped = re.sub(r'/\-.*?\-/','',text,flags=re.S)
    stripped = re.sub(r'--[^\n]*','',stripped)
    check('no_unproved_source_escape:'+path,re.search(r'\b(?:sorry|admit|native_decide|axiom)\b',stripped) is None)
    for d in blocks:
        declarations.append({'path':path,**d})
    source_records.append({'path':path,**files[path]['pin'],'module':path.removeprefix('source/').removesuffix('.lean.txt').replace('/','.'),'namespace':namespace,'imports':imports,'prints':[namespace+'.'+x for x in prints],'declarations':blocks,'status':'NOT_INVOKED'})
    print_records.extend({'module':source_records[-1]['module'],'name':namespace+'.'+p} for p in prints)
    match = re.search(r'SavedPathLiftGroup(\d\d)\.lean\.txt$',path)
    if match:
        source_by_group[int(match[1])] = source_records[-1]
check('all_complete_declarations',declarations==strict((AUTHOR/'COMPLETE_DECLARATIONS.json').read_bytes())['declarations'] and len(declarations)==452)
check('all_print_commands',len(print_records)==236 and len({p['name'] for p in print_records})==236)
check('all_groups',sorted(source_by_group)==list(range(21)))

case_components = []
case_summaries = []
all_frame_count = all_obligation_count = all_accepted_count = all_initial_count = all_states_count = 0
histogram = collections.Counter()
for g in range(21):
    sr = source_by_group[g]
    path = sr['path']; text = files[path]['text']; ds = {d['name']:d for d in sr['declarations']}
    expected_names = []
    group_cases = []
    for i in range(9*g,9*(g+1)):
        r = result['results'][i]; old = occurrences['selected'][i]; binding = bindings['cases'][i]
        ident = f'case{i:03d}'; cut = r['first_empty_phase']-22
        check(ident+':same_original_occurrence',all(r[k]==old[k] for k in ('preimage','future','parameter','incoming_context','incoming_context_index','source21')) and r['forced_carries']==old['stored_original_forced_carries']==old['projected_carries'])
        check(ident+':same_old_path',r['old_path']==old['path'] and r['ports']=={k:old['ports'][k] for k in ('low15','high15')})
        check(ident+':negative_scope',r['lifted'] is False and r['witness'] is None and r['inlet_witness'] is None and r['terminal_extras']==[] and r['status']=='NO_LIFT_OF_THIS_CHOSEN_TRAJECTORY')
        check(ident+':complete_saved_lengths',len(r['old_path'])==len(r['frontiers'])==58 and len(r['obligations'])==57)
        check(ident+':first_empty',2<=cut<=25 and all(r['frontiers'][:cut]) and all(not a for a in r['frontiers'][cut:]))
        initial = r['frontiers'][0]
        check(ident+':initial_witness_domain',[w['extra22'] for w in r['initial_witnesses']]==initial)
        l,h = r['ports']['low15'],r['ports']['high15']
        check(ident+':exact_initial_image',l in (0,1) and h in (0,1) and initial==[w for w in range(19) if not(l==1 and h==0 and w==0) and not(l==0 and h==1 and w==18)])
        for n,w in enumerate(r['initial_witnesses']):
            u,e,x=w['source21_extra'],w['inward21'],w['extra22']
            check(ident+':stored_initial_scalar_witness:'+str(n),0<=u<=18 and e in (0,1) and (u+e)//10==h and (u+l)%10+(u+e)%10==x)
        frames=[]; steps=[]
        for j in range(58):
            p = r['old_path'][j]; domain = r['frontiers'][j]
            check(ident+':frame_shape:'+str(j),p['phase']==22+j and domain==sorted(set(domain)) and all(type(x) is int and 0<=x<=18 for x in domain) and all(type(x) is int and 0<=x<=18 for x in p['prefix']))
            check(ident+':carry_shape:'+str(j),p['old_inward'] in (0,1) if j<57 else p['old_inward'] is None)
            if j<=cut:
                frames.append([p['phase'],p['prefix'],p['old_inward'],domain])
            if j==57:
                continue
            nxt = r['old_path'][j+1]
            check(ident+':depth_progression:'+str(j),len(nxt['prefix'])==len(p['prefix'])-(1 if p['phase']%4==0 else 0))
            ob = r['obligations'][j]
            check(ident+':both_bit_coverage:'+str(j),[(a,b) for a,b,_ in ob]==[(x,e) for x in domain for e in (0,1)])
            for n,(x,e,y) in enumerate(ob):
                compatible=(x+e)//10==p['old_inward']
                check(ident+':stored_obligation:'+str(j)+':'+str(n), (type(y) is int and 0<=y<=18 and y in r['frontiers'][j+1]) if compatible else y is None)
            check(ident+':exact_next_saved_domain:'+str(j),sorted({y for _,_,y in ob if y is not None})==r['frontiers'][j+1])
            if j<cut:
                steps.append({'phase':p['phase'],'source_domain':domain,'old_inward':p['old_inward'],'both_bit_obligations':ob,'target_domain':r['frontiers'][j+1],'new_partialRaw_evaluations':0})
            all_obligation_count+=len(ob)
            all_accepted_count+=sum(y is not None for _,_,y in ob)
        defblock=ds[ident]['full']
        match=re.fullmatch(r'def '+ident+r' : List Frame :=\n  (\[.*\])\n\n',defblock,flags=re.S)
        check(ident+':definition_syntax',match is not None)
        parsed=strict(match[1].replace('⟨','[').replace('⟩',']'))
        check(ident+':all_literal_frames',parsed==frames)
        check(ident+':whole_checked_body',ds[ident+'_checked']['full']==theorem_text(i))
        expected_binding={'case':i,'module':sr['module'],'definition':ident,'kernel_theorem':ident+'_checked','preimage':r['preimage'],'future':r['future'],'parameter':r['parameter'],'incoming_context':r['incoming_context'],'incoming_context_index':r['incoming_context_index'],'ports':r['ports'],'initial_domain':initial,'first_empty_phase':r['first_empty_phase'],'frame_count':cut+1,'old_path_prefix_and_bits':r['old_path'][:cut+1],'domains':r['frontiers'][:cut+1]}
        check(ident+':whole_binding',binding==expected_binding)
        expected_names.extend([ident,ident+'_checked'])
        group_cases.append({'case':i,'binding':binding,'full_definition':defblock,'full_checked_theorem':ds[ident+'_checked']['full'],'parsed_frames':frames,'saved_steps':steps,'original_occurrence_comparison':{'pin':OCCURRENCE_PIN,'selected_index':i,'all58_rows_and_carries_equal':True},'transition_model_evaluations':0})
        case_summaries.append({'case':i,'preimage':r['preimage'],'future':r['future'],'parameter':r['parameter'],'first_empty_phase':r['first_empty_phase'],'frame_count':len(frames),'initial_domain':initial,'source':sr['pin'] if 'pin' in sr else {k:sr[k] for k in ('git_blob','bytes','sha256')}})
        all_frame_count+=len(frames);all_initial_count+=len(initial);all_states_count+=sum(map(len,r['frontiers']));histogram[r['first_empty_phase']]+=1
    names=[f'case{i:03d}' for i in range(9*g,9*(g+1))]
    expected_names+=['entries','all_checked','cases_excluded']
    check('group'+str(g)+':complete_declaration_order',list(ds)==expected_names)
    check('group'+str(g)+':entries',ds['entries']['full']=='def entries : List (List Frame) := ['+','.join(names)+']\n\n')
    check('group'+str(g)+':all_checked_body',ds['all_checked']['full']=='theorem all_checked : entries.all checkB=true := by\n  simp only [entries,List.all_cons,List.all_nil,'+','.join(n+'_checked' for n in names)+',Bool.true_and]\n\n')
    check('group'+str(g)+':exclusion_body',ds['cases_excluded']['full']=='theorem cases_excluded (frames : List Frame) (hm : frames∈entries)\n    (x : Nat) (hx : x∈initialDomain frames) : ¬Realizes frames x := by\n  exact check_excludes frames (List.all_eq_true.mp all_checked frames hm) x hx\n\n')
    expected_header=f'import P196.W20ScalarT240.SavedPathLiftCertificate\n\nnamespace W20ScalarT240.SavedPathLiftGroup{g:02d}\nopen SavedPathLiftCertificate\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 16000000\nset_option maxRecDepth 100000\n\n'
    expected_tail='\n'.join('#print axioms '+n+'_checked' for n in names)+'\n#print axioms all_checked\n#print axioms cases_excluded\nend W20ScalarT240.SavedPathLiftGroup'+f'{g:02d}'+'\n'
    check('group'+str(g)+':whole_source_coverage',text==expected_header+''.join(d['full'] for d in sr['declarations'])+expected_tail)
    case_components.append(write(f'comparison/cases/group{g:02d}.json',{'group':g,'cases':group_cases,'query_replays':0,'transition_evaluations':0}))

aggregate=next(s for s in source_records if s['module'].endswith('SavedPathLiftAll189'))
ads={d['name']:d['full'] for d in aggregate['declarations']}
terms=[f'SavedPathLiftGroup{g:02d}.entries' for g in range(21)]
expression=terms[-1]
for t in terms[-2::-1]:expression=t+' ++ ('+expression+')'
check('aggregate_entries_complete_order',ads['entries']=='def entries : List (List Frame) := '+expression+'\n\n')
check('aggregate_count_exact',ads['cases_count']=='theorem cases_count : entries.length=189 := by rfl\n\n')
check('aggregate_all_checked_exact',ads['all_checked']=='theorem all_checked : entries.all checkB=true := by\n  simp only [entries,List.all_append,'+','.join(f'SavedPathLiftGroup{g:02d}.all_checked' for g in range(21))+',Bool.true_and]\n\n')
check('aggregate_membership_scope',ads['all_selected_trajectories_excluded']=='theorem all_selected_trajectories_excluded (frames : List Frame)\n    (hm : frames∈entries) (x : Nat) (hx : x∈initialDomain frames) :\n    ¬Realizes frames x := by\n  exact check_excludes frames (List.all_eq_true.mp all_checked frames hm) x hx\n\n')
check('aggregate_imports',aggregate['imports']==[f'P196.W20ScalarT240.SavedPathLiftGroup{g:02d}' for g in range(21)])
check('aggregate_whole_source_coverage',files[aggregate['path']]['text']==''.join('import '+x+'\n' for x in aggregate['imports'])+'\nnamespace W20ScalarT240.SavedPathLiftAll189\nopen SavedPathLiftCertificate\nset_option autoImplicit false\nset_option Elab.async false\n\n'+''.join(ads.values())+'#print axioms cases_count\n#print axioms all_checked\n#print axioms all_selected_trajectories_excluded\nend W20ScalarT240.SavedPathLiftAll189\n')
check('kernel_exact_peer_subject',manifest['sources'][0]['git_blob']=='98b016883f93874054a38d0fa1431f89b122a1bf')
check('kernel_called_api_exact',files['reference/ActualPrefixForward.lean.txt']['pin']['git_blob']=='833866648ac7576893da7d2960736e2f97e4bd41')
check('saved_stats_exact',result['stats']=={'states':all_states_count,'transitions':all_obligation_count,'full_new_prefix_evaluations':all_initial_count+all_accepted_count,'rejected_old_carry':all_obligation_count-all_accepted_count,'accepted_edges':all_accepted_count,'initial_prefixes':all_initial_count})
check('stdout_counts_and_stats',stdout['counts']==result['counts'] and stdout['stats']==result['stats'])
author_comparison=strict((AUTHOR/'AUTHOR_COMPARISON.json').read_bytes())
check('author_comparison_preserved',len(author_comparison['checks'])==author_comparison['checks_passed']==971 and all(c['pass'] for c in author_comparison['checks']))

components=[]
components.append(write('COMPLETE_SOURCE_API.json',{'schema':'p196-saved189-independent-complete-source-api-v1','sources':source_records,'declarations':len(declarations),'print_commands':print_records,'kernel_peer':'a004dc5bab53a2bea2e6f8c7fb33400573419130','all_subjects':'NOT_INVOKED'}))
components.append(write('CASE_SUMMARY.json',{'schema':'p196-saved189-independent-case-summary-v1','cases':case_summaries,'first_empty_histogram':dict(sorted(histogram.items())),'frames':all_frame_count,'saved_obligations':all_obligation_count,'compatible_saved_obligations':all_accepted_count,'initial_values':all_initial_count,'query_replays':0,'transition_evaluations':0}))
components.append(write('ORIGINAL_CUSTODY_COMPARISON.json',{'result':RESULT_PIN,'worker':process['source'],'process':process,'started':start,'invocation_lock':lock,'stdout':stdout,'input_authentication':auth,'input_hashes_verified':True,'prior_complete_occurrence_comparison':pin(occurrence_raw),'prior_occurrence_peer':'28fc1242dd70955a3a745a606808a2160e37e604','outer_control_peer':'442f8dd214678bcdb8b1c83880abd890bc7b8ca9','scope':result['qualification'],'new_invocations':0}))
components.append(write('COMPARISON.json',{'schema':'p196-saved189-full-independent-comparison-v1','checks':checks,'checks_passed':len(checks),'sources':23,'complete_declarations':452,'prints':236,'cases':189,'frames':all_frame_count,'saved_obligations':all_obligation_count,'components':case_components,'source_status':'NOT_INVOKED','review_status':'PASS_SOURCE_DATA_API_STATIC','transition_evaluations':0,'query_replays':0,'compiler_invocations':0,'serializer_invocations':0,'finite_predicate_evaluations':0,'scope':'Only listed fixed prefix/carry paths and their listed initial domains. No complete alternative-path or incoming-port cover; no original cap/root exclusion. Closed Lean finite decisions remain uninvoked.'}))
components.append(write('COMPARISON_INDEX.json',{'schema':'p196-saved189-independent-comparison-index-v1','files':components+case_components,'all_files_full_text':True}))
print(json.dumps({'checks':len(checks),'components':len(components)+len(case_components),'frames':all_frame_count,'obligations':all_obligation_count,'source_bytes':sum(f['bytes'] for f in manifest['sources']),'summary':components[-1]},ensure_ascii=False))
