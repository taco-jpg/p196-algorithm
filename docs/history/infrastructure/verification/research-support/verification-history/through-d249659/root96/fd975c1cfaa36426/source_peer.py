"""Bind the existing complete134-check review; keep its resolved core finding."""
import hashlib,json,re
def verify_source_peers(C,W,exact,need):
    raw=(W/'peers/source/path_map.json').read_bytes()
    need(hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='3ce55e04f3fab81101aae7ddcd9456cc446a757e','exact independent peer map differs')
    m=json.loads(raw);r=json.loads((W/'peers/source/review.json').read_bytes())
    need(m['reviewer']==r['reviewer']=='/root/lean_environment/retained169_scope_check' and m['author']==r['source_author']=='/root/issue_frontier' and r['independent_of_source_author'] is True,'independent roles differ')
    need(m['checks']==dict(passed=134,failed=0) and r['checks']['passed']==134 and r['checks']['failed']==0,'completed source checks differ')
    need(m['mathematical_assessments']==r['mathematical_assessment_count']==len(r['mathematical_assessments'])==24,'complete mathematical review differs')
    need(r['unresolved_findings']==[] and len(r['findings'])==1 and r['findings'][0]['id']=='F01' and r['findings'][0]['status']=='RESOLVED_IN_SELECTED_SOURCE_ONLY_SUCCESSOR','original resolved namespace finding changed')
    need(m['native_actions']==0 and all(r['boundaries'][k]==0 for k in ('native','checker','transition_queries','accepted_proof_replays','provider_rebuilds','source_edits_by_reviewer','git_ref_mutations')),'review-only boundary changed')
    t=C['targets'][0];p=next(x for x in m['selected_targets'] if x['module']==t['module']);q=next(x for x in r['selected_targets'] if x['module']==t['module'])
    src=(W/t['source_path']).read_bytes();aud=(W/t['audit_path']).read_bytes()
    exact(src,p['source']);exact(aud,p['audit']);exact(src,q['source_pin']);exact(aud,q['audit_pin'])
    need(t['theorem_endpoints']==p['full_theorems']==q['theorems'] and t['definition_endpoints']==p['predicate_definitions']==q['definitions'],'complete endpoint classification changed')
    core=next(x for x in m['selected_targets'] if x['module'].endswith('.BTenEighteenZeroNineReturn'))
    e=C['retained_acceptances'][core['module']];out=json.loads((W/e['outcome']['relative_path']).read_bytes())
    for k in ('source','audit'):need({a:core[k][a] for a in ('bytes','sha256')}=={a:out[k][a] for a in ('bytes','sha256')} and core[k]['blob']==out[k]['git_blob'],'accepted selected core differs from peer')
    types=json.loads((W/'input/source_packets/original/public_types.json').read_bytes());types=[x for x in types if x['module']=='BThreeFourNineTwoOlder']
    need(len(types)==3,'whole public declaration inventory differs');s=src.decode();a=aud.decode();norm=lambda x:re.sub(r'\s+','',x)
    for x in types:
        if x['kind']=='theorem':
            h=x['complete_type'];need(s.count(h+' :=')==1,'complete theorem header differs')
            need(norm(h.replace('theorem '+x['name'],'example',1)+' :=') in norm(a),'complete theorem audit type differs')
        else:
            d=x['complete_definition'];need(s.count(d)==1,'complete predicate declaration differs')
            body=d.split(': Prop :=\n',1)[1];need(norm('('+body+') := rfl') in norm(a),'complete predicate body audit differs')
    need(r['counts']==dict(full_theorems=4,predicate_signatures=3,expanded_predicate_bodies=3,axiom_endpoints=7,literal_private_helpers=14,retained_provider_records=9),'original two-target review accounting changed')
