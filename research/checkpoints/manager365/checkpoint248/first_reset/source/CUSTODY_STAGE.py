import json,hashlib,os,sys,time
from pathlib import Path
Q=Path(__file__).resolve().parent;B=Q.parent/'first_reset_split/native'
sid=sys.argv[2];assert sid in ['01','02','03'];ordinal=int(sid)-1
C=B/'stage_custody/stages'/sid
def ident(p):
 b=Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(p,v):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('x') as f:json.dump(v,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
 return ident(p)
def load(p):return json.loads(p.read_text())
def same(x,y):return all(x[k]==y[k] for k in ['bytes','sha256','git_blob'])
cap=load(C/'COMPLETE_STAGE.json');result=cap['original_stage_result'];P=load(B/'NATIVE_PLAN.json');ACT=ident(B/'ACTIVATION.json')
assert result['id']==sid and result['status'] in ['PASS','FAILED']
action=sys.argv[1];outputs={}
if action=='index':
 pub=load(C/'CAPSULE_PUBLICATION.json');assert pub['literal_readback'] and same(pub,ident(C/'COMPLETE_STAGE.json'))
 value={'schema':'P196_ROOT949_FIRST_RESET_SPLIT_STAGE_INDEX_248','base_checkpoint':'77b3e1a32477291a0bcf290a3ab54c15e8806542','base_index':'dc8c8830a6475e4f453ddeea472b492ca446f1a4','stage_id':sid,'capsule':pub,'status':result['status'],'prior_native_history':P['prior_native_history'],'research_owner':949,'prior_manager':832,'source_author':392,'repair_author':390,'execution_decision':ident(B/'ROOT_GRANT.json'),'new_native_calls_this_repair':ordinal+1,'known_family_calls':ordinal+2,'root_known_collected_calls':402+ordinal+1,'cumulative_active_seconds':result['cumulative_active_seconds'],'cumulative_cleanup_seconds':result['cumulative_cleanup_seconds'],'admission':False,'original29':'UNBOUND','P196':'UNDECIDED'}
 outputs['index']=save(C/'STAGE_INDEX.json',value)
elif action=='ack':
 pub=load(C/'CAPSULE_PUBLICATION.json');ipub=load(C/'INDEX_PUBLICATION.json')
 assert pub['literal_readback'] and same(pub,ident(C/'COMPLETE_STAGE.json'))
 assert ipub['literal_readback'] and same(ipub,ident(C/'STAGE_INDEX.json'))
 prev=None if ordinal==0 else ident(B/'stage_acknowledgements'/(str(ordinal).zfill(2)+'.json'))
 ack={'schema':'p196-root365-durable-stage-ack-v1','global_ACT':ACT,'plan':ident(B/'NATIVE_PLAN.json'),'stage_id':sid,'ordinal':ordinal,'previous_ack':prev,'capsule':pub,'durable_index_receipt':{'acknowledged':True,'index':ipub},'record_identities':cap['record_identities'],'stage_status':result['status'],'cumulative_active_seconds':result['cumulative_active_seconds'],'cumulative_cleanup_seconds':result['cumulative_cleanup_seconds'],'products':result['output_products'],'stage_authorization':ident(B/'stage_authorizations'/(sid+'.json'))}
 aid=save(C/'ACK_DRAFT.json',ack);outputs['ack']=aid
 if result['status']=='PASS' and ordinal<2:
  t=load(Q/'CURRENT_NATIVE_CLAIM.json')['task'];assert t['agentNumber']==949 and t['status']=='active' and t['fence']==P['task']['fence'] and time.time()*1000<t['expiresAt']
  nxt=load(B/'stage_authorizations/01.json');nxt.update(stage_id=str(ordinal+2).zfill(2),ordinal=ordinal+1,job=P['jobs'][ordinal+1],previous_ack=aid,charged_before_active=result['cumulative_active_seconds'],charged_before_cleanup=result['cumulative_cleanup_seconds'],task=t)
  outputs['next_authorization']=save(C/'NEXT_AUTHORIZATION_DRAFT.json',nxt)
elif action=='install':
 entries=[('ACK_DRAFT.json','ACK_PUBLICATION.json',B/'stage_acknowledgements'/(sid+'.json'))]
 if (C/'NEXT_AUTHORIZATION_DRAFT.json').exists():entries.append(('NEXT_AUTHORIZATION_DRAFT.json','NEXT_AUTHORIZATION_PUBLICATION.json',B/'stage_authorizations'/(str(ordinal+2).zfill(2)+'.json')))
 for source,publication,destination in entries:
  pub=load(C/publication);assert pub['literal_readback'] and same(pub,ident(C/source))
  assert not destination.exists() and not destination.with_name(destination.stem+'.publication.json').exists()
 for source,publication,destination in entries:
  destination.parent.mkdir(parents=True,exist_ok=True)
  for origin,dest in [(C/source,destination),(C/publication,destination.with_name(destination.stem+'.publication.json'))]:
   with dest.open('xb') as f:f.write(origin.read_bytes());f.flush();os.fsync(f.fileno())
   assert dest.read_bytes()==origin.read_bytes()
  fd=os.open(destination.parent,os.O_RDONLY|os.O_DIRECTORY);os.fsync(fd);os.close(fd)
  outputs[str(destination)]=ident(destination)
else:raise ValueError(action)
print(json.dumps({'action':action,'stage':sid,'stage_status':result['status'],'outputs':outputs,'native_calls':0}))
