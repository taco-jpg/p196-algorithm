"""Prepare finite source inputs, expected outputs, and lossless delivery parts."""
import base64
import gzip
import json
from pathlib import Path
from build_routes import P, W, EXPECTED_BASE, encode, pin

S=P/'seal';S.mkdir(exist_ok=True)


def main():
    names=['build_routes.py','build_support.py','build_native.py',
           'ACTUAL_BASE_SELECTION.json','INTAKE_SOURCE_QUALIFICATION.json','EXACT_INTERFACES.json',
           'CAP_SOURCE_SELECTION.json','CAP_SOURCE_SELECTOR.json','CAP_SOURCE_REVIEW.json',
           'CAP_EXACT_INTERFACES.json','CAP_SCOPE_VIEWS.json','CAP_OBSERVATIONS.json','CAP_REVIEW_HANDOFF.json',
           'ROOT_NATIVE171_176_REVIEW.json','ROOT_NATIVE171_176_SOURCE.json','ROOT_STATUS_REPRODUCTION.json',
           'STATUS_SELECTOR.json','SCOPE_WITNESSES.json','README_BEFORE.md',
           'SOURCE_READING_INDEX.json','SOURCE_READING_HANDOFF.json','SOURCE_READING_OBSERVATIONS.json',
           'REFERENCE_NORMALIZATION_RESULT.json','CONSTRUCTION_OBSERVATIONS.json','BUILDER_SUCCESSION.json']
    paths=[P/n for n in names]
    paths.extend(sorted((P/'bodies').glob('*.txt')))
    paths.extend(W/n for n in [
        'tail624-review/current-extension/COMPARISON.json',
        'tail624-review/comparison/GROUPS.json','tail624-review/semantic/COMMITS.json',
        'tail624-review/literal/public-p196-latest663-partitioned/resume.py',
        'tail624-review/literal/public-p196-latest663-partitioned/antecedent/collect.py',
        'tail624-placement/native172-review/WORK.json','tail624-placement/native172-review/BRIDGE.json',
        'tail624-placement/native172-review/check172.py',
        'tail624-placement/motif-phase1/PLAN.json','tail624-placement/motif-phase1/ROUTES.json',
        'tail624-placement/archive196-bridge/ACTUAL.json','tail624-placement/archive196-bridge/WORK.json',
        'tail624-placement/archive196-bridge/FRESH_COMMIT.json','tail624-placement/archive196-bridge/FRESH_ROOT.json',
        'tail624-placement/archive196-bridge/check_bridge.py'])
    paths.extend(sorted((P/'observer-corrections/pre-final-cap-and-archive196').glob('*')))
    files=[]
    for path in sorted(set(paths)):
        raw=path.read_bytes();files.append({'relative_path':path.relative_to(W).as_posix(),'identity':pin(raw),'raw_utf8':raw.decode('utf8')})
    routes=json.loads((P/'ROUTES.json').read_bytes())
    bundle={'schema':'p196.tail624.terminal-exact-source-input-bundle.v1','base':EXPECTED_BASE,'interval':routes['interval'],'files':files}
    bundled=encode(bundle);(S/'SOURCE_INPUTS.json').write_bytes(bundled)
    inventory_path=W/'tail624-review/current-extension/CURRENT_INVENTORY.json'
    inventory={'relative_path':inventory_path.relative_to(W).as_posix(),'identity':pin(inventory_path.read_bytes()),'delivery':{'git_blob':'fe63de06b4099654a21afad52b28a3e711a172c7','bytes':10473,'sha256':'ca276fd240ce22737c895f4f17dfc0597fda4e3de8fc127dc81ec84b422cd5be'}}
    inputs={'schema':'p196.tail624.terminal-reproduction-inputs.v1','base':EXPECTED_BASE,'files':[{k:r[k] for k in ('relative_path','identity')} for r in files]+[{k:inventory[k] for k in ('relative_path','identity')}],'source_bundle':pin(bundled),'source_bundle_availability':'PARTS_ONLY_DELIVERY_REQUIRED','complete_current_inventory':inventory,'no_original_endpoint_request':True,'invocation':'python reproduce.py --root <materialized-root> --inputs INPUTS.json --expected EXPECTED_OUTPUTS.json --output REPLAY_RESULT.json'}
    (S/'INPUTS.json').write_bytes(encode(inputs))
    outs=[P/n for n in ['ROUTES.json','SUPPORT_FILES.json','SUPPORT_RESULT.json','PLAN.json','LINKS.json','NATIVE_RESULT.json','GUIDE_PAIR.json']]
    outs.append(W/'tail624-placement/archive196-bridge/BRIDGE.json')
    support=json.loads((P/'SUPPORT_FILES.json').read_bytes())['files']
    outs.extend(P/'support'/r['path'] for r in support)
    expected={'schema':'p196.tail624.terminal-exact-expected-outputs.v1','files':[{'relative_path':p.relative_to(W).as_posix(),'identity':pin(p.read_bytes())} for p in outs]}
    (S/'EXPECTED_OUTPUTS.json').write_bytes(encode(expected))
    prepared=[]
    for role,path in [('PLAN',P/'PLAN.json'),('LINKS',P/'LINKS.json'),('ROUTES',P/'ROUTES.json'),('SOURCE_INPUTS',S/'SOURCE_INPUTS.json')]:
        raw=path.read_bytes();compressed=gzip.compress(raw,compresslevel=9,mtime=0);coded=base64.b64encode(compressed)
        assert gzip.decompress(base64.b64decode(coded,validate=True))==raw
        folder=P/'delivery'/role.lower();folder.mkdir(parents=True,exist_ok=True);parts=[]
        for start in range(0,len(coded),240000):
            n=len(parts);body=coded[start:start+240000];f=folder/('part-'+str(n).zfill(3)+'.txt');f.write_bytes(body)
            parts.append({'ordinal':n,'identity':pin(body),'local_file':str(f.resolve())})
        d={'schema':'p196.lossless-gzip-base64-delivery.v1','role':role,'whole':pin(raw),'whole_availability':'LOCAL_COMPLETE_PENDING_CLOSED_PARTS','compressed':pin(compressed),'encoding':'gzip then base64, ordered ASCII chunks','parts':parts,'complete_roundtrip':True,'original_actions_requests':0}
        (folder/'PREPARED_INDEX.json').write_bytes(encode(d));prepared.append(d)
    (S/'DELIVERY_PREPARATION.json').write_bytes(encode({'schema':'p196.tail624.terminal-delivery-preparation.v1','deliveries':prepared}))
    print(json.dumps({'input_files':len(inputs['files']),'output_files':len(expected['files']),'bundle':pin(bundled),'deliveries':[{'role':d['role'],'parts':len(d['parts']),'whole_bytes':d['whole']['bytes'],'compressed_bytes':d['compressed']['bytes']} for d in prepared]},indent=2))


if __name__=='__main__':main()
