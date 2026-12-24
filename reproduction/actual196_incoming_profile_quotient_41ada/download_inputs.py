#!/usr/bin/env python3
"""Use the unchanged reviewed downloader for four exact existing artifact archives."""
import json, os
from pathlib import Path
from common import PACKAGE, REPOSITORY, load_module, need, plan, record
def main():
    value, dispatch=plan()
    need(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_RUN_ATTEMPT')=='1',
         'One hosted attempt only')
    token=os.environ.get('GH_TOKEN','')
    need(token and os.environ.get('GITHUB_REPOSITORY')==REPOSITORY,'Owning read-only artifact token required')
    destination=Path(os.environ['RUNNER_TEMP'])/'incoming_quotient_raw_artifacts'
    destination.mkdir(exist_ok=False)
    helper=load_module('reviewed_download',PACKAGE/'download_artifact_original.py',
                      value['files']['download_artifact_original.py']['sha256'])
    need([r['file_name'] for r in value['artifacts']]==['runtime.zip','prefix.zip','factoring.zip','profile.zip'],
         'Exact four-archive boundary')
    state={'status':'RUNNING','completed':[],'proof_invocations':0}
    try:
        for row in value['artifacts']:
            state['completed'].append(helper.download(row,destination,token))
        state['status']='PASS_FOUR_EXACT_ARTIFACT_ARCHIVES'
    except BaseException as error:
        state.update(status='INCOMPLETE',error_class=type(error).__name__)
        record(destination/'download_receipt.json',state)
        raise RuntimeError('Exact artifact download failed; see retained receipt') from None
    record(destination/'download_receipt.json',state)
    print(json.dumps({'status':state['status'],'artifacts':4}))
if __name__=='__main__':main()
