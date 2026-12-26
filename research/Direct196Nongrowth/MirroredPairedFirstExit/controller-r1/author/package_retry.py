#!/usr/bin/env python3
"""Package exact UTF-8 bounded parts and complete data-only reproduction inputs."""
from pathlib import Path
import json
from retry_common import dump,pin,require

ROOT=Path(__file__).resolve().parent
FROZEN=ROOT/'frozen'
OUT=FROZEN/'transfer'


def split(name,raw):
    parts=[];offset=0
    while offset<len(raw):
        end=min(len(raw),offset+900000)
        while True:
            try:raw[offset:end].decode();break
            except UnicodeDecodeError:end-=1
        body=raw[offset:end];index=len(parts)+1
        fn=name+'-%02d.txt'%index
        (OUT/fn).write_bytes(body)
        parts.append({'index':index,'path':str(OUT/fn),'filename':fn,'offset':offset,**pin(body)})
        offset=end
    require(b''.join((Path(p['path']).read_bytes() for p in parts))==raw,'Exact raw part concatenation')
    return parts


def main():
    OUT.mkdir(parents=True,exist_ok=True)
    raw=(FROZEN/'CONTROLLER_PROPOSAL.json').read_bytes();proposal=json.loads(raw)
    baseline=(ROOT/'baseline/CONTROLLER_PROPOSAL.json').read_bytes()
    programs={}
    for n in ['retry_common.py','preparation_model.py','build_retry.py','check_retry.py','reconstruct_retry.py','bootstrap_retry.py','package_retry.py']:
        b=(ROOT/n).read_bytes();programs[n]={'pin':pin(b),'content':b.decode()}
    provided={
        'PAIRED_FIRST_EXIT_R1_SOURCE_PACKET.json':'targets/ElevenFiveFourMirroredPairedFirstExit/SOURCE_PACKET.json',
        'INDEPENDENT_SOURCE_DELTA_REVIEW.json':'targets/ElevenFiveFourMirroredPairedFirstExit/independent_source_delta_review.json',
        'FAILURE_CUSTODY_MANIFEST.json':'history/generic3-original-failure/CUSTODY_MANIFEST.json',
        'ORIGINAL_JOB.log':'history/generic3-original-failure/ORIGINAL_JOB.log',
        'decode_original_console.js':'history/generic3-original-failure/decode_original_console.js',
        'INTAKE_RESERVATION.json':'history/generic3-original-failure/INTAKE_RESERVATION.json',
        'LOG1_SPENT_JOURNAL.json':'history/generic3-original-failure/LOG1_SPENT_JOURNAL.json'}
    inputs={}
    for path in sorted((ROOT/'inputs').iterdir()):
        if not path.is_file():continue
        b=path.read_bytes();item={'pin':pin(b)}
        if path.name in provided:
            ref=provided[path.name];require(proposal['files'][ref]['content'].encode()==b,'Exact proposal input extraction')
            item['proposal_file']=ref
        else:item['content']=b.decode()
        inputs['inputs/'+path.name]=item
    reports={}
    for path in sorted((ROOT/'reports').rglob('*')):
        if path.is_file():
            b=path.read_bytes();reports[path.relative_to(ROOT).as_posix()]={'pin':pin(b),'content':b.decode()}
    auxiliary={}
    for n in ('WORKFLOW_INVERSE_RECIPE.json','BUILD_RESULT.json'):
        b=(FROZEN/n).read_bytes();auxiliary['frozen/'+n]={'pin':pin(b),'content':b.decode()}
    bundle={'schema':'p196-generic3-r1-complete-reproduction-inputs-v1','proposal':pin(raw),
            'baseline':{'proposal':pin(baseline),'transfer_blob':'e6fa7a1519d2c13c3c1f1c852231c27e9de6776c',
                        'whole_blob_created':False,'instruction':'Concatenate the six genuine raw parts from the existing baseline transfer without separators.'},
            'programs':programs,'inputs':inputs,'reports':reports,'auxiliary':auxiliary,
            'expected_model':pin((FROZEN/'PREPARATION_MODEL_COMPLETE.json').read_bytes()),
            'instructions':[
                'Reconstruct the exact old proposal and new proposal from their genuine bounded parts.',
                'Run bootstrap_retry.py with --proposal, --baseline, --reproduction and a fresh --output directory.',
                'Run reconstruct_retry.py in that materialized directory. It replays exact inverse recipes, data validators, whole control construction and all3157+12 checks.',
                'All binary/trace inputs remain descriptor-only; no positive actual-copy or native acceptance is implied.'],
            'native':0,'provider_original':0,'old_binary_reads':0,'ref_actions':0}
    reproduction=dump(bundle);(FROZEN/'REPRODUCTION_INPUTS.json').write_bytes(reproduction)
    result={'schema':'p196-generic3-r1-local-bounded-parts-v1','proposal':pin(raw),'reproduction':pin(reproduction),
            'proposal_parts':split('proposal',raw),'reproduction_parts':split('reproduction',reproduction),
            'whole_proposal_blob_created':False,'whole_reproduction_blob_created':False,
            'programs':{n:v['pin'] for n,v in programs.items()},
            'author_report':pin((ROOT/'reports/AUTHOR_DATA_REVIEW.json').read_bytes()),
            'complete_reproduction':pin((ROOT/'reports/COMPLETE_REPRODUCTION.json').read_bytes())}
    (OUT/'LOCAL_PARTS.json').write_bytes(dump(result))
    print(json.dumps({k:v for k,v in result.items() if k not in ['proposal_parts','reproduction_parts','programs']}))


if __name__=='__main__':main()
