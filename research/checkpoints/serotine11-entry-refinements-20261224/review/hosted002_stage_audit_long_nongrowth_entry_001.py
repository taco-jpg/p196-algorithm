from pathlib import Path
from datetime import datetime
import hashlib,json,re,math
r=Path('/workspace/scratch/5c34843965bc/p196-r11/research/checkpoints/serotine11-first-hit/verification/hosted002-run51654967675/artifact')
J=lambda p:json.loads((r/p).read_text());H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();D=lambda s:datetime.fromisoformat(s.replace('Z','+00:00'))
o=J('original/short-bundle-002-manifest.json.txt');n=J('relocated/short-bundle-002-manifest.json');b=J('attempt/bundle-result.json');start=J('attempt/bundle-start.json');errors=[];count=0

def ck(ok,label):
 global count
 count+=1
 if not ok:errors.append(label)
def ax(text):
 pairs=[(m.group(1),sorted(v.strip() for v in m.group(2).split(',') if v.strip())) for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text,re.S)]
 pairs +=[(m.group(1),[]) for m in re.finditer(r"'([^']+)' does not depend on any axioms",text)]
 ck(len(pairs)==len(dict(pairs)),'unique axiom names')
 return dict(pairs)
targets={v['module']:v for v in o['targets']};deps={v['module']:v for v in o['dependencies']};std={v['module']:v for v in o['standard_imports']}
sh={};oh={}
for m,v in targets.items():
 p=r/('target-sources/'+m.replace('.','/')+'.lean.txt');q=r/('attempt/produced-objects/'+m.replace('.','/')+'.olean');sh[m]=H(p);oh[m]=H(q);ck(sh[m]==v['source_sha256'] and p.stat().st_size==v['source_bytes'],'source '+m)
ck(oh==b['produced_objects'],'bundle object hashes')
stages=[]
for i,m in enumerate(targets,1):stages +=[(f'{i:02d}-compile','compile',[m]),(f'{i:02d}-replay','replay',[m])]
stages +=[('06-full-imported-audit','audit',list(targets))]
prev={m:None for m in targets};finish=D(start['started_at_utc']);total=0.0;pids=set();rows=[];flags=['-j1','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true'];cwd=n['checkpoint_root']+'/verification/short-bundle-002-attempt-github-51654967675-1/root'
for s,kind,mods in stages:
 x=J('attempt/'+s+'.json');cmd=[n['toolchain']['lean']['path'],*flags,'ImportedAudit.lean']
 if kind=='compile':rel=mods[0].replace('.','/');cmd=[n['toolchain']['lean']['path'],*flags,'-o',rel+'.olean',rel+'.lean']
 elif kind=='replay':cmd=[n['toolchain']['checker']['path'],'-v',mods[0]]
 ck(x['stage']==s and x['kind']==kind and x['modules']==mods and x['command']==cmd,'exact command '+s)
 ck(x['status']==('PROCESS_PASSED_ENDPOINT_VALIDATION_PENDING' if kind=='audit' else 'PASSED'),'status '+s)
 ck(x['process_exit_code']==0 and not any(x[k] for k in ['timed_out','unreaped_process','launch_error','integrity_error','warning_seen']),'clean stage '+s)
 ck(x['address_space_limit_bytes']==2147483648,'2GiB '+s)
 ck(x['cwd']==cwd and x['environment']['LEAN_PATH']==cwd and x['environment']['LEAN_NUM_THREADS']==x['environment']['KERNEL_REPLAY_JOBS']=='1','environment '+s)
 ck(x['source_hashes_before']==x['source_hashes_after']==sh,'source identity '+s)
 ck(x['object_hashes_before']==prev,'object chain '+s)
 after=dict(prev)
 if kind=='compile':ck(after[mods[0]] is None,'fresh target '+s);after[mods[0]]=oh[mods[0]]
 ck(x['object_hashes_after']==after,'same object '+s);prev=after
 direct={}
 for m in mods:
  for d in targets[m]['imports']:direct[d]=deps[d]['object_sha256'] if d in deps else oh[d] if d in targets else std[d]['sha256']
 ck(x['direct_dependency_hashes_before']==x['direct_dependency_hashes_after']==direct,'dependency pins '+s)
 ck(D(x['started_at_utc'])>=finish and D(x['finished_at_utc'])>=D(x['started_at_utc']),'serial timestamps '+s)
 ck(abs((D(x['finished_at_utc'])-D(x['started_at_utc'])).total_seconds()-x['native_wall_seconds'])<.01,'time consistency '+s);finish=D(x['finished_at_utc'])
 ck(math.isclose(x['timeout_seconds'],60-total-.75,abs_tol=1e-10),'timeout '+s);total+=x['native_wall_seconds'];ck(math.isclose(total,x['aggregate_native_wall_seconds'],abs_tol=1e-10),'aggregate '+s)
 ck(x['manifest_sha256']==H(r/'relocated/short-bundle-002-manifest.json') and x['seal_sha256']==H(r/'relocated/short-bundle-002-seal.json') and x['allocation_reference']=='github-actions:51654967675:1','frozen bindings '+s)
 log=r/('attempt/logs/'+s+'.log');ck(H(log)==x['raw_log_sha256'] and Path(x['raw_log']).name==log.name,'log hash '+s)
 if kind=='replay':ck(log.read_text().strip()=='replaying '+mods[0],'replay log '+s)
 pids.add(x['process_id']);rows.append({'stage':s,'kind':kind,'modules':mods,'receipt_sha256':H(r/('attempt/'+s+'.json')),'log_sha256':H(log),'exit_code':x['process_exit_code'],'started_at_utc':x['started_at_utc'],'finished_at_utc':x['finished_at_utc'],'native_wall_seconds':x['native_wall_seconds']})
ck(len(pids)==b['native_process_count']==11,'process count');ck(total==b['aggregate_native_wall_seconds']==8.987950896999997 and total<60,'total wall');ck(prev==oh,'final objects')
ck(len(b['stage_receipts'])==12,'receipt inventory')
for ref in b['stage_receipts']:
 p=r/'attempt'/Path(ref['path']).name;ck(H(p)==ref['sha256'] and json.loads(p.read_text())['status']==ref['status'],'receipt binding '+p.name)
obs=ax((r/'attempt/logs/06-full-imported-audit.log').read_text());v=J('attempt/06-endpoint-inventory-validation.json')
ck(len(obs)==14 and set(obs)==set(o['endpoint_inventory']),'14 imported endpoints');ck(all(set(q)<={'propext','Classical.choice','Quot.sound'} for q in obs.values()),'standard axioms');ck(obs==v['observed_axioms']==b['imported_endpoint_axioms'],'axiom agreement')
ck(v['status']=='PASSED' and v['errors']==[] and v['object_hashes']==oh and v['raw_log_sha256']==H(r/'attempt/logs/06-full-imported-audit.log'),'validation binding')
for i,m in enumerate(targets,1):ck(ax((r/f'attempt/logs/{i:02d}-compile.log').read_text())=={k:obs[k] for k in targets[m]['endpoints']},'compile/import axioms '+m)
s=(r/'original/short-bundle-002-imported-audit.lean.txt').read_text();ck(re.findall(r'^import (\S+)$',s,re.M)==list(targets) and re.findall(r'^#print axioms (\S+)$',s,re.M)==o['endpoint_inventory'],'audit source inventory')
events=[json.loads(line) for line in (r/'native-controller.log').read_text().splitlines() if line.startswith('{')]
for e in ['starting','finished']:ck([x['stage'] for x in events if x.get('event')==e]==[x[0] for x in stages],'controller events '+e)
ck(finish<=D(v['recorded_at_utc'])<=D(b['finished_at_utc']),'audit completion timestamps')
print(json.dumps({'checks':count,'errors':errors,'stage_count':len(rows),'stage_rows':rows,'total_native_seconds':total,'address_space_limit_bytes':2147483648,'target_sources':sh,'produced_objects':oh,'imported_endpoint_axioms':obs}))

