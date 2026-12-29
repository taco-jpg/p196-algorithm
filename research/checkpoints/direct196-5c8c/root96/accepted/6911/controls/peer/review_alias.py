from pathlib import Path
import hashlib,json,re
W=Path(__file__).resolve().parent
I=W/'input';D=W/'selected'
checks=[]
def need(name,ok,detail=None):
    checks.append({'name':name,'passed':bool(ok),'detail':detail})
    if not ok:raise AssertionError(name)
def pin(p):
    b=p.read_bytes();return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def exact(p,e):
    q=pin(p);return all(q[k]==e[k] for k in ('bytes','sha256','git_blob'))
m=json.loads((D/'packet_map.json').read_text())
for e in m['files']:need('delta_payload:'+e['path'],exact(D/e['path'],e),e)
need('all13_delta_bodies',len(m['files'])==13 and sum(e['bytes'] for e in m['files'])==m['total_bytes'])
old=(I/'BSixNineEdgeReturn.lean').read_text();new=(D/'BSixNineEdgeReturn.lean').read_text();r=json.loads((D/'repair.json').read_text());b=r['exact_block_replacement'];mapping=r['mapping']
need('original_immutable',old==(D/'history/BSixNineEdgeReturn.literal-utilities.lean').read_text())
need('complete_audit_literal',(D/'BSixNineEdgeReturn.full3.audit.lean').read_bytes()==(I/'BSixNineEdgeReturn.full3.audit.lean').read_bytes())
need('old_block_unique',old.count(b['oldBlock'])==1)
need('new_block_unique',new.count(b['aliasBlock'])==1)
marker=r['references_replaced_only_after'];f=old.replace(b['oldBlock'],b['aliasBlock']).replace(b['oldNote'],b['newNote']);cut=f.index(marker);head,tail=f[:cut],f[cut:]
for src,dst in mapping.items():tail=re.sub(r'\b'+re.escape(src)+r'\b',dst,tail)
need('complete_forward_exact',head+tail==new)
cut=new.index(marker);head,tail=new[:cut],new[cut:]
for src,dst in mapping.items():tail=re.sub(r'\b'+re.escape(dst)+r'\b',src,tail)
rev=(head+tail).replace(b['aliasBlock'],b['oldBlock']).replace(b['newNote'],b['oldNote'])
need('complete_inverse_exact',rev==old)
need('nine_aliases_exact',len(mapping)==9 and set(mapping)=={'NgCell','ng_cell','growing_emission','actual_width_at_least_three','actual_room_five_of_three','nongrowing_next_cut','growing_next_cut','ng_old_inverse','actual_room_six_third_nine'})
donor=(D/'reference/BFifteenTwelveNineReturn.lean').read_text()
for src,dst in mapping.items():
    alias='macro "'+dst+'" : term =>\n  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BFifteenTwelveNineReturn\n    `Direct196Overflow.BFifteenTwelveNineReturn.'+src+'))'
    need('official_alias:'+src,alias in new and len(re.findall(r'(?m)^macro "'+re.escape(dst)+'"',new))==1,alias)
    need('accepted_private_declaration:'+src,bool(re.search(r'(?m)^private (?:def|theorem) '+re.escape(src)+r'\b',donor)) and not re.search(r'(?m)^private (?:def|theorem) '+re.escape(src)+r'\b',new))
need('same_NgCell_and_ng_cell_authority','BFifteenTwelveNineReturn.NgCell))' in new and 'BFifteenTwelveNineReturn.ng_cell))' in new)
for name in ['previous_seven_sixteen_eight','previous_fifteen_twelve_edge','previous_six_nine_eleven_or_twelve']:
    def h(s):
        i=s.index('theorem '+name);return s[i:s.index(':= by',i)]
    need('full_public_type_literal:'+name,h(old)==h(new),h(new))
for name in ['SevenSixteenEightAt','FifteenTwelveEdgeAt','SixNineEdgeAt']:
    def d(s):
        i=s.index('def '+name);return s[i:s.index('\n\n',i)]
    need('full_predicate_literal:'+name,d(old)==d(new))
p=json.loads((D/'dependency_plan.json').read_text());q=json.loads((I/'dependency_plan.json').read_text())
for key in ['providers','imports','standard_roots','provider_count','p196_graph_nodes','topological_order','qualification']:
    need('unchanged_plan:'+key,p[key]==q[key])
need('selected_source_plan_and_map',p['source']==m['source'] and exact(D/'BSixNineEdgeReturn.lean',p['source']))
need('selected_audit_plan_and_map',p['audit']==m['audit'])
need('no_admissions_unsafe_or_native_decide',not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',new))
original=json.loads((W/'review_original.json').read_text())
need('prior_complete336_checks',original['passed']==336 and original['failed']==0 and len(original['mathematical_scope_assessments'])==18)
finding={'id':'DEDUP-1','status':'RESOLVED_BY_SELECTED_DIRECT_ACCEPTED_ALIASES','kind':'REUSE_REQUIREMENT','repair':pin(D/'repair.json'),'scope':'Nine helper declarations/proofs are imported through official two-Name aliases. Complete forward and inverse are exact; no new helper proof remains. Original source-only finding and its complete report remain immutable.'}
report={'schema':'p196.six-nine-edge.independent-source-review-selected.v1','reviewer':'/root','source_author':'/root/issue_frontier','role_disclosure':original['role_disclosure'],'status':'SOURCE_API_PASS_NATIVE_PENDING','source':pin(D/'BSixNineEdgeReturn.lean'),'audit':pin(D/'BSixNineEdgeReturn.full3.audit.lean'),'original_review':pin(W/'review_original.json'),'original_packet':pin(I/'packet_map.json'),'selected_packet':pin(D/'packet_map.json'),'dependency_plan':pin(D/'dependency_plan.json'),'delta_checks':checks,'delta_passed':len(checks),'passed':original['passed']+len(checks),'failed':0,'mathematical_scope_assessments':original['mathematical_scope_assessments'],'resolved_findings':[finding],'open_findings':[],'full_theorem_assertions':3,'definition_signatures':3,'definition_body_assertions':3,'axiom_endpoint_count':6,'provider_count':132,'p196_graph_nodes':133,'native_actions':0,'provider_object_reads':0,'accepted_dependency_rebuilds':0,'accepted_dependency_replays':0,'p196_status':'UNDECIDED'}
(W/'review_selected.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'passed':report['passed'],'delta_passed':len(checks),'failed':0,'scope_assessments':18,'open_findings':0,'status':report['status']},sort_keys=True))
