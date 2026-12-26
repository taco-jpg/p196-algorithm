#!/usr/bin/env python3
"""Record explicit Root LOCAL step outcomes; this grants no native admission."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys
sys.dont_write_bytecode = True
import frozen_input_binding as binding

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,required=True)
    parser.add_argument('--source-commit',required=True)
    parser.add_argument('--root-activation',type=Path,required=True)
    parser.add_argument('--expected-root-activation',required=True)
    for name in ('prepare','runtime','native'):
        parser.add_argument('--'+name+'-outcome',choices=['SUCCESS','FAILURE','SKIPPED','UNKNOWN'],required=True)
    args=parser.parse_args()
    binding.require(os.environ.get('GITHUB_ACTIONS')!='true','Local record cannot claim hosted identity')
    raw=binding.ordinary(args.root_activation).read_bytes()
    binding.require(hashlib.sha256(raw).hexdigest()==args.expected_root_activation,'Activation hash differs')
    activation=json.loads(raw)
    binding.require(activation['source_commit']==args.source_commit and activation['scope']==binding.SCOPE
                    and activation['authority']=='Root129' and activation['execution_environment']=='ROOT_OWNED_LOCAL',
                    'Root local activation/source/scope differs')
    result={'schema':'p196-local-suffix13-outcomes-v1','source_commit':args.source_commit,
            'execution_environment':'ROOT_OWNED_LOCAL','root_activation_sha256':args.expected_root_activation,
            'workflow_run':None,'workflow_attempt':None,'workflow_branch':None,
            'outcomes':{name:getattr(args,name+'_outcome') for name in ('prepare','runtime','native')},
            'scope':binding.SCOPE,'collector_native_processes':0,'provider_original_acquisitions':0,
            'original_evidence_transport':'Root preserves complete original local tree/archive',
            'new_acceptance_by_this_record':False}
    destination=args.output.absolute()
    binding.require(not any(p.is_symlink() for p in [destination,*destination.parents]),'Unsafe outcome path')
    destination.parent.mkdir(parents=True,exist_ok=True)
    with destination.open('xb') as handle: handle.write(binding.dumps(result))
    print(json.dumps(result,sort_keys=True))
    return 0

if __name__=='__main__': sys.exit(main())
