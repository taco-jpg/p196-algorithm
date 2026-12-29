"""Bind accepted source reviews to exact local originals; no production execution."""
from pathlib import Path
from datetime import datetime, timezone
import json
from p196_io import ROOT, identity, exact, encode, save
from git_objects import write_blob

checks=[]
def check(name, condition):
    checks.append({'name':name,'pass':bool(condition)})
    if not condition: raise AssertionError(name)

def read(path, expected_sha=None):
    b=Path(path).read_bytes(); p=identity(b)
    if expected_sha: check('whole '+str(path),p['git_blob']==expected_sha)
    return json.loads(b),p

def parts(base,index,whole,consumer=False):
    b=bytearray()
    for n,r in enumerate(index['parts']):
        p=Path(base)/(f'evidence-part-{n:02}.utf8' if consumer else r['path'])
        raw=p.read_bytes()
        check('part identity '+str(p),exact(identity(raw),r['identity']))
        check('part ordinal '+str(p),r.get('ordinal',r.get('index'))==n)
        check('part offset '+str(p),r.get('offset',r.get('offset_utf8'))==len(b))
        b.extend(raw)
    check('reconstructed evidence '+str(base),exact(identity(b),whole))
    return whole

def seal(path,d):
    b=encode(d); pin=save(path,b); check('local Git object '+path,write_blob(b)==pin['git_blob']); return pin

stamp=datetime.now(timezone.utc).isoformat()
base=Path('/workspace/p196-prior-review301/consumer-continuation/package')
peer=Path('/workspace/p196-portable-review301/consumer-source')
s,sp=read(base/'SOURCE.json','8531de12e588fabf9b47efa9ed2dc43153a4b2f2')
i,ip=read(base/'INDEX.json','f481f4403c34a5341f55f7e29356a83f32342ed9')
r,rp=read(peer/'REVIEW.json','30e7e6c5b032c4c989edfd7cdb13c4e489399182')
e,ep=read(peer/'EVIDENCE-INDEX.json','a84a09f0410202b72c4b6ea7e825ac834425b781')
check('consumer source/peer joins',exact(sp,r['source']) and exact(ip,r['source_index']) and exact(ep,r['complete_evidence_index']))
check('consumer independent accepted',r['decision']=='PASS_SOURCE_ONLY_NO_CORRECTION' and r['independent_observer']['passed']==1199 and r['independent_observer']['failed']==0)
check('consumer record domain',len(s['records'])==len(i['records'])==40 and len(s['external_input_records'])==15)
for n,row in enumerate(s['records']):
    check('consumer full inline '+str(n),exact(identity(row['body'].encode()),row['identity']))
    check('consumer indexed inline '+str(n),exact(row['identity'],i['records'][n]['identity']))
check('consumer actuals remain unbound',all(s[k] is None for k in ['actual_INPUT','actual_activation','actual_authority','actual_cache_restore','actual_controller','actual_downstream_adoption','actual_fit','actual_native','actual_outputs','actual_production_consumer']))
check('consumer preserved full obligations',r['native_acceptance'] is False and r['source_corrections_required']==0)
cw=parts(peer,e,e['whole'],True)
c=seal('consumer-continuation/Root-SOURCE-adoption.json',{
 'schema':'p196.root301.consumer-continuation.source-adoption.v1',
 'status':'ROOT_ADOPTS_INDEPENDENTLY_REVIEWED_SOURCE_ONLY','source':sp,'index':ip,
 'independent_review':rp,'complete_evidence_index':ep,'complete_evidence':cw,
 'independent_checks':1199,'existing_literal_declarations':143,'prior_declarations':148,
 'preserved_requirements':['Exact frozen00e9/cf938 source and runtime bindings.','Only authenticated same-source failed build progress; zero inherited replay credit.','All7492 fresh official kernel replays,40 policy cases and five fresh full-type/axiom audits.','Complete actual byte fit, genuine bounded authority, independent physical controller acceptance and seven exact consumer outputs.'],
 'actual_consumer':None,'actual_native_acceptance':False,'main_updated':False,
 'recorded_at':stamp})

m=Path('/tmp/p196-prior-review301/Main28-review')
mr,mrp=read(m/'review.json','6cace74e1174a92a3241da24c3d82f0db68272d3')
mi,mip=read(m/'evidence-index.json','0de4aa1c4b52df4fd8f55106d3df7cbde1fa244c')
ms,msp=read(ROOT/'Main28/SOURCE.json','60f64682e43f3c8778068e1c375af1c368d94d4c')
mx,mxp=read(ROOT/'Main28/INDEX.json','9ffe2d91d70e8ba16118abed4550e304311e4a87')
check('Main28 source/peer joins',exact(msp,mr['source']) and exact(mxp,mr['source_index']) and exact(mip,mr['evidence_index']))
check('Main28 independent accepted',mr['decision']=='PASS_BOUNDED_SOURCE_ONLY' and mr['independent_conditions']=={'failed':0,'passed':24394})
mw=parts(m,mi,mi['whole_evidence']['identity'])
own,ownp=read(ROOT/'Main28/Root-source-review.json','bf17d31a26c11d1130a1d39652f52c6e78e8fc5b')
ma=seal('Main28/Root-SOURCE-adoption.json',{
 'schema':'p196.root301.Main28.source-adoption.v1','status':'ROOT_ADOPTS_SOURCE_ONLY',
 'source':msp,'index':mxp,'independent_review':mrp,'complete_evidence_index':mip,'complete_evidence':mw,
 'Root_own_source_review':ownp,'independent_checks':24394,'Root_own_checks':15349,
 'prospective_tree':'8c082da31a23b4cd79e202d2f8ff1927e86a9754',
 'operations':{'add':923,'modify':1,'delete':0},'raw_affected_directories':133,'unchanged_boundaries':52,
 'required_ordered_parents':['519f1ffb5a9a4868c71b824c4a32bb43157fd259','24312e308a8bac32b6d3105f1531c98e688690c3'],
 'preservation_qualification':mr['body_custody'],'actual_commit_under_separate_review':'08487692ecf6fe50b37661888d7dbd9293a40be7',
 'actual_adoption':None,'native_credit':False,'main_updated':False,'recorded_at':stamp})

d,dp=read(ROOT/'docs32/hosting-closure.json','bea4368407ac75cd2955dbe26fad961605008e0a')
da,dap=read(ROOT/'docs32/Root-source-adoption.json','69be01b8568d4b51fef58d6c32530f62708fabd1')
ds,dsp=read(ROOT/'docs32/current-source/SOURCE.json','32bd3f83928ab9aac5bebcb70d178577cbeee774')
di,dip=read(ROOT/'docs32/current-source/INDEX.json','b17dbd0be4ac83482b95b94b3f83d8f290d0fb31')
check('Docs32 unchanged accepted source',exact(dsp,d['source']) and exact(dip,d['index']['identity']) and exact(dap,d['Root_source_adoption']['identity']))
check('Docs32 readback domain',len(d['fresh_part_readbacks'])==15 and d['complete_reconstruction']['all_pass'] is True and d['complete_reconstruction']['check_count']==89)
offset=0
for n,row in enumerate(d['fresh_part_readbacks']):
    check('Docs32 fresh part '+str(n),row['part']==n and row['offset']==offset and row['complete_literal_readback'] is True and exact(row['expected'],row['observed']))
    offset+=row['observed']['bytes']
check('Docs32 complete carrier byte count',offset==14548376 and d['complete_reconstruction']['reconstructed_whole']==ds['combined_template'])
check('Docs32 fourteen actual values stay null',d['actual14_values_bound']==0 and d['actual_instantiation'] is None and d['native_acceptance'] is False)
dr=seal('docs32/Root-hosting-closure-adoption.json',{
 'schema':'p196.root301.docs32.remote-hosting-adoption.v1','status':'ROOT_ADOPTS_COMPLETE_REMOTE_PART_HOSTING',
 'source':dsp,'index':dip,'prior_source_adoption':dap,'independent_hosting_closure':dp,
 'remote_part_count':15,'independent_checks':89,'whole_carrier':d['complete_reconstruction']['reconstructed_whole'],
 'historical_source_flags_retained':True,'actual_values_bound':0,'actual_instantiation':None,'actual_docs_adoption':None,
 'current_consumer_source_adoption':c,'native_acceptance':False,'main_updated':False,'recorded_at':stamp})
result={'schema':'p196.root301.current-source-adoptions.v1','checks':checks,'passed':len(checks),
 'consumer':c,'Main28':ma,'Docs32':dr,'native_acceptance':False,'canonical_mutation':False}
pin=seal('source-adoptions/current-adoptions.json',result)
print(json.dumps({'decision':'PASS','checks':len(checks),'receipt':pin,'consumer':c,'Main28':ma,'Docs32':dr}))
