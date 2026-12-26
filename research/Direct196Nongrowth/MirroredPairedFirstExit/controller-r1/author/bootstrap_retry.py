#!/usr/bin/env python3
"""Materialize the complete data-only replay corpus from two exact proposals.
No network or native process is executed. Run reconstruct_retry.py afterward.
"""
import argparse
import hashlib
import json
from pathlib import Path,PurePosixPath


def pin(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--proposal',type=Path,required=True)
    p.add_argument('--baseline',type=Path,required=True)
    p.add_argument('--reproduction',type=Path,required=True)
    p.add_argument('--output',type=Path,required=True)
    a=p.parse_args();raw=a.proposal.read_bytes();base=a.baseline.read_bytes()
    bundle=json.loads(a.reproduction.read_bytes());proposal=json.loads(raw)
    assert pin(raw)==bundle['proposal'] and pin(base)==bundle['baseline']['proposal']
    assert not a.output.exists();a.output.mkdir(parents=True)
    written=[]
    def save(name,body,expected):
        rel=PurePosixPath(name)
        assert not rel.is_absolute() and '..' not in rel.parts and rel.as_posix()==name
        assert pin(body)==expected
        out=a.output/name;out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(body)
        assert out.read_bytes()==body;written.append({'path':name,**expected})
    for group in ('programs','inputs','reports','auxiliary'):
        for name,item in bundle[group].items():
            if 'content' in item:
                body=item['content'].encode()
            else:
                body=proposal['files'][item['proposal_file']]['content'].encode()
            save(name,body,item['pin'])
    save('baseline/CONTROLLER_PROPOSAL.json',base,bundle['baseline']['proposal'])
    save('frozen/CONTROLLER_PROPOSAL.json',raw,bundle['proposal'])
    workflow=proposal['workflow']['content'].encode()
    save('frozen/WORKFLOW.yml',workflow,{k:proposal['workflow'][k] for k in ('bytes','sha256','git_blob')})
    # All five old source bodies are text. Old binaries/traces remain descriptor-only.
    import sys
    sys.path.insert(0,str(a.output))
    from preparation_model import make_model
    from retry_common import dump
    files={n:d['content'].encode() for n,d in proposal['files'].items() if 'content' in d}
    old_sources=json.loads((a.output/'inputs/OLD_SOURCE_TEXTS.json').read_bytes())
    model=make_model(files,old_sources)
    save('frozen/PREPARATION_MODEL_COMPLETE.json',dump(model),bundle['expected_model'])
    receipt={'schema':'p196-generic3-r1-bootstrap-v1','status':'ALL_TEXT_INPUTS_MATERIALIZED_AND_MODEL_REBUILT',
             'files':written,'count':len(written),'native':0,'old_binary_reads':0,'provider_original':0,'refs':0}
    (a.output/'BOOTSTRAP_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps({'status':receipt['status'],'files':len(written),'native':0}))


if __name__=='__main__':main()
