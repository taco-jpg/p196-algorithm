from pathlib import Path
import copy,datetime,hashlib,importlib.util,json,subprocess,sys,traceback,urllib.request
r=Path('/workspace/scratch/6c01021eb5e1/periodic_core_hosted')
sys.path.insert(0,str(r))
out=r/'reviews';out.mkdir(exist_ok=True)
started=datetime.datetime.now(datetime.timezone.utc).isoformat()
calls=[]
def forbidden(*a,**k):
    calls.append(repr(a)[:160])
    raise AssertionError('Network/native process forbidden in source/metadata-only preparation')
subprocess.Popen=forbidden
subprocess.run=forbidden
urllib.request.OpenerDirector.open=forbidden
spec=importlib.util.spec_from_file_location('periodic_core_controller',r/'controller.py')
module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
pins=json.loads((r/'pins.json').read_bytes())
def gate():
    g=object.__new__(module.PeriodicCoreGate)
    g.packet=r;g.p=copy.deepcopy(pins);g.report={};g.save=lambda:None
    g.api=forbidden;g.run_native=forbidden
    return g
log=[]
receipt={'schema':'p196-periodic-three-consumer-python-only-preflight-v1','started_at_utc':started,
    'controller_sha256':hashlib.sha256((r/'controller.py').read_bytes()).hexdigest(),
    'pins_sha256':hashlib.sha256((r/'pins.json').read_bytes()).hexdigest(),
    'workflow_sha256':hashlib.sha256((r/'serotine62-periodic-observed-core.yml.txt').read_bytes()).hexdigest(),
    'constructor_invoked':False,'gate_launched':False,'native_calls':0,'network_calls':0,'negative_checks':[]}
try:
    g=gate();g.preflight()
    receipt['actual_metadata_result']=copy.deepcopy(g.report)
    log.append('PASS exact frozen source/acceptance-map/import-closure preflight')
    try:
        g.release_and_dedup()
        raise AssertionError('The held packet was released')
    except module.Hold as exc:
        receipt['actual_hold_reason']=str(exc)
        log.append('PASS held before any dependency retrieval, runtime transport, or native call')
    def reject(label,mutate):
        g=gate();mutate(g)
        try:g.preflight()
        except (ValueError,AssertionError) as exc:
            receipt['negative_checks'].append({'check':label,'status':'REJECTED_AS_REQUIRED','actual_error':str(exc)})
            log.append('PASS rejected '+label+': '+str(exc))
        else:raise AssertionError('Unsafe preparation variant was accepted: '+label)
    reject('changed native process cap',lambda g:g.p['resource_limits'].__setitem__('kernel_processes',2))
    reject('changed frozen target source identity',lambda g:g.p['modules'][0].__setitem__('source_sha256','0'*64))
    def add_unaccepted(g):
        original=g.frozen_json
        def altered(name):
            data=original(name)
            if name=='dependency_manifest.json.gz':
                data=copy.deepcopy(data)
                data['dependencies']['P196.UnacceptedExtra']=copy.deepcopy(next(iter(data['dependencies'].values())))
            return data
        g.frozen_json=altered
    reject('unaccepted extra dependency object',add_unaccepted)
    assert not calls
    receipt['status']='PASS_SOURCE_ACCEPTANCE_METADATA_AND_HOLD_NO_NATIVE'
except Exception as exc:
    receipt['status']='FAILED'
    receipt['error']=type(exc).__name__+': '+str(exc)
    log.append(traceback.format_exc())
finally:
    receipt['forbidden_calls']=calls
    receipt['finished_at_utc']=datetime.datetime.now(datetime.timezone.utc).isoformat()
    raw=('\n'.join(log)+'\n').encode()
    (out/'preflight.log').write_bytes(raw)
    receipt['log_sha256']=hashlib.sha256(raw).hexdigest()
    (out/'preflight_receipt.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':receipt['status'],'receipt_sha256':hashlib.sha256((out/'preflight_receipt.json').read_bytes()).hexdigest(),
        'log_sha256':receipt['log_sha256'],'native_calls':0,'network_calls':0,'checks':len(receipt['negative_checks'])}))
if receipt['status']!='PASS_SOURCE_ACCEPTANCE_METADATA_AND_HOLD_NO_NATIVE':
    raise SystemExit(1)
