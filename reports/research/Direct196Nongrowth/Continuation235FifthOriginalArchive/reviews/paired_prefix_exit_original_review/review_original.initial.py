#!/usr/bin/env python3
"""Independent exact original completion review; no Lean/native/provider execution."""
import argparse,json,re,sys
from pathlib import Path
from evidence_core import Review,pin,core,short,dumps,guard
from source_parser import binders
MODULE='P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedPrefixExit'
OWNER='aa4df64a4fb1a3e6d0e9f35905bcc220ca36bb64'
ACTIVATION='ade6fd768baf7dfc2e4f4991d0b5951772fdc532'
PACKET='88baefb04a7df65b19bb73b0446ac1610184cc3f'
SOURCE_REVIEW='e434f772b354903a5ba5803210358035eae1d5a6'
def review(raw):
 x=json.loads(raw);r=Review(x,raw);f=x['original_files'];b=r.body;j=r.js
 r.ok('Exact bounded original input schema',x['schema']=='p196-paired-prefix-exit-original-input-v1' and x['lane']=='paired_prefix_exit')
 r.group(f,'original');r.group(x['dependency_origin_files'],'copy-origins')
 for k,v in x['common'].items():r.exact(v,'common/'+k)
 for k,v in x['authorities'].items():r.exact(v,'authority/'+k)
 a=j(f['ACTIVATION.json']);res=j(f['RESULT.json']);meta=j(f['ENDPOINTS.json']);reuse=j(f['evidence/dependency-reuse.json']);p=j(r.authorities['source_packet']);peer=j(r.authorities['source_review']);peer_repro=j(r.authorities['source_review_reproduction'])
 rel=MODULE.replace('.','/');sp=core(f['work/'+rel+'.lean']);ap=core(f['ImportedAudit.lean']);op=core(f['work/'+rel+'.olean']);source=b(f['work/'+rel+'.lean']);audit=b(f['ImportedAudit.lean'])
 r.ok('Exact current source packet',r.authorities['source_packet']['git_blob']==PACKET and core(a['source_packet'])==core(r.authorities['source_packet']))
 r.ok('Module binds all independent authorities',a['module']==res['module']==meta['module']==p['module']==peer['module']==MODULE)
 r.ok('Whole current source and full audit exact',source==p['files'][p['source_path']]['content'] and audit==p['files'][p['audit_path']]['content'] and sp==p['source']==peer['source'] and ap==p['audit']==peer['audit'])
 r.ok('Exact current source and audit identities',sp=={'bytes':7611,'sha256':'f4cb6c3556498958c6b14362b7975dd4d733a046aef21d8fc8cbc6904d3c5739','git_blob':'9bff92c1c208cdd31bd40d9acf58f59dd873e6a4'} and ap=={'bytes':9537,'sha256':'353e5f98c5f3c3bca500d51c3ba77e0c653ab5bd6e9c02036046deaa7cb82f44','git_blob':'51af0112df349054a82332147288bec4748cfa32'})
 r.ok('Whole original endpoint metadata preserved',b(f['ENDPOINTS.json'])==p['files']['ENDPOINTS.json']['content'] and meta['source']==sp and meta['audit']==ap)
 r.ok('Existing independent full source authority reused',r.authorities['source_review']['git_blob']==SOURCE_REVIEW==a['review'] and peer['status']=='PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY' and peer['check_count']==170 and peer['finding_count']==16 and peer['source_correction_required'] is False)
 r.ok('Existing source review reproduction exact',peer_repro['status']=='PASS_WHOLE_REPORT_BYTE_IDENTICAL' and peer_repro['report']==core(r.authorities['source_review']) and peer_repro['checks']==170)
 r.ok('Genuine distinct original activation and source owner',a['source_commit']==res['source_commit']==OWNER and res['activation_blob']==f['ACTIVATION.json']['git_blob']==ACTIVATION and a['status']=='AUTHORIZED_SINGLE_LOCAL_ORIGINAL' and a['output']==x['original_directory'])
 r.ok('Activation exact current source audit metadata',core(a['source'])==sp and core(a['audit'])==ap and core(a['endpoints'])==core(f['ENDPOINTS.json']))
 r.ok('One new module full1 and three original stages',a['scope']=={'new_modules':1,'full_endpoints':1,'max_native':3,'old_modules':5,'old_native':0,'closure':6} and res['native_processes']==3 and res['old_native']==0 and res['full_endpoints']==1)
 r.ok('Original result remains unmodified pending Root admission',res['status']=='PASS_NATIVE_PENDING_INDEPENDENT_ADMISSION' and res['error'] is None and res['acceptance_credit']==0 and res['github_run'] is None and a['prior_failure'] is None)
 r.ok('Result exact source and audit hashes',res['source_sha256']==sp['sha256'] and res['audit_sha256']==ap['sha256'])
 r.ok('Whole actual newly compiled object read',op['bytes']==389144 and op['sha256']=='49027637dc7490ba9a2602775b001a0bd08f3891e900edcd77984c15759d3078' and f['work/'+rel+'.olean']['whole_body_actually_read'])
 ep=meta['endpoints'][0];names=[ep['fully_qualified_name']];m=re.search(r'^theorem '+re.escape(ep['name'])+r'\b',source,re.M);assert m
 typ=source[m.end():source.index(':= by',m.end())].rstrip();args,_,_=binders(typ);header='theorem '+ep['name']+typ
 example=audit[audit.index('example\n'):audit.index('\n#print axioms')].strip()+'\n';prior_ep=peer['full_endpoint_table'][0]
 r.ok('Full20 public argument list exact',args==ep['argument_names']==prior_ep['argument_names'] and len(args)==ep['argument_count']==prior_ep['argument_count']==20 and typ==ep['source_type'])
 r.ok('Complete public header matches reviewed statement',header==prior_ep['complete_public_header'])
 r.ok('Entire literal full-type audit matches reviewed statement',example==ep['complete_audit_example']==prior_ep['complete_literal_audit'] and audit==peer['complete_literal_audit'])
 r.ok('Exactly full1 type and qualified axiom query',len(meta['endpoints'])==1 and meta['full_endpoint_count']==p['full_endpoint_count']==1 and a['endpoint_names']==names and re.findall(r'^#print axioms (\S+)',audit,re.M)==names and len(re.findall(r'^example\b',audit,re.M))==1)
 r.ok('Source-local policies and no hidden proof bypass','set_option autoImplicit false' in source and 'set_option autoImplicit false' in audit and 'set_option maxHeartbeats 4000000' in source and not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',source+'\n'+audit))
 r.runtime(j(r.common['runtime_control']),a);driver=b(r.common['driver'])
 r.ok('Exact unchanged original driver',core(r.common['driver'])==core(a['driver']) and r.common['driver']['git_blob']=='c67f92f0f24640dec5431268f8af2211831bee20')
 for text in ["'--execute-local'","a['scope']['old_native']==0","assert not output.exists()","h.check_snapshots(snapshots)","h.validate_runtime(args,control)","h.NATIVE_PROCESSES==0","os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})"]:r.ok('Existing driver guard '+text,text in driver)
 r.ok('Original helper and runtime-control pin bound',a['stage_helper_sha256']==r.common['helper']['sha256'] and a['runtime_control']==r.common['runtime_control']['local_path'])
 dmap={v['path']:v for v in a['dependencies']};r.ok('All eleven old source/object/trace copies retained',len(dmap)==len(a['dependencies'])==len(reuse['files'])==11 and set(dmap)==set(reuse['files'])==set(x['dependency_origin_files']) and reuse['old_native']==0)
 oldmods=[];copytable=[]
 for path,d in dmap.items():
  src=x['dependency_origin_files'][path];dst=f['work/'+path];record=reuse['files'][path]
  r.ok('Exact old copy identity '+path,core(src)==core(dst)==core(d) and short(dst)=={'bytes':record['bytes'],'sha256':record['sha256']})
  r.ok('Actual recorded copy paths '+path,src['local_path']==d['original_local_path']==record['source'] and dst['local_path']==record['destination']==a['output']+'/work/'+path)
  if path.endswith('.lean'):oldmods.append(path[:-5].replace('/','.'))
  copytable.append({'path':path,'actual_original':core(src),'actual_copied':core(dst),'record':record})
 r.ok('No extra staged accepted proof files',set(f)=={'ACTIVATION.json','RESULT.json','ImportedAudit.lean','ENDPOINTS.json','evidence/dependency-reuse.json',*('evidence/'+stage+ext for stage in ['compile','replay','audit'] for ext in ['.json','.log']),*('work/'+path for path in dmap),'work/'+rel+'.lean','work/'+rel+'.olean'})
 r.ok('Five exact old modules and one Foundation trace',len(oldmods)==5 and sum(v.endswith('.olean') for v in dmap)==5 and [v for v in dmap if v.endswith('.trace')]==['P196/Foundations/LychrelDigitSums.trace'])
 accepted=json.loads(p['files']['context/ACCEPTED_SUPPLIER_RECORDS.json']['content'])['accepted'];accepted_table=[]
 for key in ['five_four_mirrored_inlet_core2','five_four_mirrored_four_nine_inlet2','five_four_mirrored_seven_five_return2','five_four_mirrored_paired_first_exit2']:
  q=accepted[key];module=q['module'];base=module.replace('.','/');ss=q.get('source_sha256') or q['source']['sha256'];oo=q.get('object_sha256') or q['object']['sha256']
  r.ok('Existing accepted supplier identity '+key,q['status']=='ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT' and dmap[base+'.lean']['sha256']==ss and dmap[base+'.olean']['sha256']==oo)
  accepted_table.append({'key':key,'module':module,'source':core(dmap[base+'.lean']),'object':core(dmap[base+'.olean']),'existing_admission':q['acceptance_blob']})
 foundation={'.lean':('218799','ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57'),'.olean':('13922984','a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'),'.trace':('24198','9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea')}
 for ext,(size,sha) in foundation.items():r.ok('Original accepted Foundation '+ext,dmap['P196/Foundations/LychrelDigitSums'+ext]['bytes']==int(size) and dmap['P196/Foundations/LychrelDigitSums'+ext]['sha256']==sha)
 closure=r.imports(f,oldmods,MODULE);r.ok('Exact semantic closure with no restoration-only proof module',closure['semantic_closure_count']==6 and set(closure['semantic_old'])==set(oldmods) and closure['restoration_only']==[])
 work=a['output']+'/work';commands={'compile':[a['compiler'],'-DwarningAsError=true','-j1','-o',work+'/'+rel+'.olean',work+'/'+rel+'.lean'],'replay':[a['checker'],MODULE],'audit':[a['compiler'],'-DwarningAsError=true','-j1',a['output']+'/ImportedAudit.lean']};stages=[]
 r.ok('Exactly compile replay audit once',len(res['stages'])==3 and [v['stage'] for v in res['stages']]==['compile','replay','audit'])
 for i,stage in enumerate(['compile','replay','audit']):
  receipt=f['evidence/'+stage+'.json'];log=f['evidence/'+stage+'.log'];record=j(receipt)
  r.ok('Raw original stage equals result projection '+stage,record==res['stages'][i])
  stages.append(r.stage(record,receipt,log,stage,sp,ap,op,commands[stage],work,core(f['evidence/dependency-reuse.json'])))
  r.ok('No failed elaboration or hidden bypass in stage '+stage,not re.search(r'sorryAx|\berror:|INTERNAL PANIC|timed out',b(log)))
 r.ok('Compile and quiet checker original logs explicitly empty',b(f['evidence/compile.log'])==b(f['evidence/replay.log'])=='')
 parsed=r.parser(b(f['evidence/audit.log']),names);r.ok('Exact full endpoint axiom parser output',parsed==res['axioms'] and set(parsed)==set(names))
 for name,axs in parsed.items():r.ok('Only standard axioms '+name,set(axs)=={'propext','Classical.choice','Quot.sound'} and len(axs)==3)
 r.ok('Actual collector read all object and runtime bytes',x['collector']['whole_target_and_old_objects_read'] and x['collector']['whole_runtime_binaries_read'] and x['collector']['native']==x['collector']['provider_original']==x['collector']['refs']==0)
 findings=[
  'One new full20 endpoint completed the exact original compile, same-object replay and full-type/axiom audit; final Root admission remains separate.',
  'The actual 7611-byte source and 9537-byte full audit exactly match genuine88ba and independent170+16 source review. The source proof is not rederived here.',
  'The complete actual public header and literal full audit match the existing source-review table; no type is shortened at an inner let assignment.',
  'The weaker selected-prefix certificate and all same-witness induction conclusions are the already-reviewed source bytes. This original review does not manufacture additional Q/S/Z premises.',
  'The actual new object was wholly read and hashed at 389144 bytes, matching compile output and both subsequent input/output hashes.',
  'All eleven old source/object/trace files were wholly reread at both original copy paths and the current work paths; all identities match activation and reuse receipt.',
  'The exact semantic closure is Foundation, InletCore, FourNineInlet, SevenFiveReturn, PairedFirstExit, plus the new target. No old native stage occurred.',
  'A compiled actual13 workspace is only a copy location for these independently accepted old objects; no acceptance of its audit-timeout target is inferred.',
  'Existing accepted supplier source/object pins and Root admission locators agree with the actual copies; original supplier outcomes are not reacquired.',
  'The actual compiler/checker binaries, saved runtime receipt, manifest and restoration pins match Runtime36 and the unchanged helper.',
  'The original driver, 2118-byte run_stage span, explicit local mode, fresh-output guard and snapshot validation remain exact.',
  'Actual argv retains warningAsError, -j1 and the exact quiet checker invocation. autoImplicit false is source-local, not an invented argv flag.',
  'Each stage used 8GiB,1200CPU,1200wall and LEAN_NUM_THREADS=1. Exact command, cwd, source/audit/log/reuse hashes are recorded independently.',
  'Empty compile and quiet-replay logs are preserved literally. The existing audit log names the full qualified endpoint and contains only propext, Classical.choice and Quot.sound.',
  'DATA replay uses frozen complete text and collector-recorded whole binary reads. It does not claim a second binary acquisition or rerun any proof process.',
  'No provider-original acquisition, native execution, binary publication, branch/ref action or admission was performed by the reviewer.'
 ]
 return r.report('p196-paired-prefix-exit-original-independent-review-v1',MODULE,findings,source=sp,audit=ap,object=op,activation=core(f['ACTIVATION.json']),source_owner=OWNER,source_packet=core(r.authorities['source_packet']),source_review=core(r.authorities['source_review']),full_endpoint_count=1,argument_counts=[20],full_endpoint_table=[{'fully_qualified_name':names[0],'argument_names':args,'argument_count':20,'complete_public_header':header,'complete_literal_audit':example}],original_stage_table=stages,axioms=parsed,original_result=res,dependency_copies=copytable,accepted_supplier_bindings=accepted_table,import_closure=closure,runtime={k:core(v) for k,v in r.common.items()},scope=a['scope'],original_member_inventory={k:core(v) for k,v in f.items()},qualifications={'whole_object_reads_executed_by_collector':True,'source_reproof':False,'native_repetition':0,'original_acquisition':0,'original_result_unchanged':True,'final_admission_owner':'Root'})
def main():
 p=argparse.ArgumentParser();p.add_argument('--inputs',type=Path,required=True);p.add_argument('--output',type=Path,required=True);a=p.parse_args();raw=a.inputs.read_bytes();v=review(raw);out=dumps(v);a.output.write_bytes(out);print(json.dumps({'status':v['status'],'checks':v['check_count'],'findings':v['finding_count'],'report':pin(out)}))
if __name__=='__main__':sys.addaudithook(guard);main()
