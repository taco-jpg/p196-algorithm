#!/usr/bin/env python3
"""Restore one verified gzip envelope to the exact original ZIP; no ZIP members are opened."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

def require(ok,message):
    if not ok:raise ValueError(message)

def pin(path):
    h=hashlib.sha256();n=0
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):n+=len(b);h.update(b)
    return {'bytes':n,'sha256':h.hexdigest()}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--report',required=True);ap.add_argument('--envelope',required=True)
    ap.add_argument('--output',required=True);ap.add_argument('--receipt',required=True)
    a=ap.parse_args();report_path=Path(a.report);source=Path(a.envelope);out=Path(a.output);receipt=Path(a.receipt)
    report=json.loads(report_path.read_bytes())
    require(report['status']=='PASS_EXACT_ORIGINAL_ZIP_IN_LOSSLESS_GZIP_ENVELOPE','Custody report is not successful')
    original=report['original']['artifact']
    require(original['id']==17855232578 and original['bytes']==541178142,'Original identity differs')
    require(original['sha256']=='ea9295528ce3d92458a297970f12b2c38cf4d89a51083725ea66362c3deacc6a','Original digest differs')
    require(pin(source)=={k:report['envelope'][k] for k in ('bytes','sha256')},'Envelope bytes differ')
    partial=out.with_suffix(out.suffix+'.part')
    require(not out.exists() and not partial.exists() and not receipt.exists(),'Fresh native custody paths required')
    out.parent.mkdir(parents=True,exist_ok=True);receipt.parent.mkdir(parents=True,exist_ok=True)
    h=hashlib.sha256();size=0
    with gzip.open(source,'rb') as f,partial.open('xb') as g:
        for b in iter(lambda:f.read(1024*1024),b''):
            size+=len(b);require(size<=original['bytes'],'Restored bytes exceed original');h.update(b);g.write(b)
    require(size==original['bytes'] and h.hexdigest()==original['sha256'],'Restored original differs')
    partial.replace(out)
    result={'schema':'p196-original35-native-gzip-restoration/v1','status':'PASS_EXACT_ORIGINAL_ZIP_RESTORED',
        'original':original,'restored_path':str(out),'bytes':size,'sha256':h.hexdigest(),
        'envelope':pin(source),'custody_report':pin(report_path),'gzip_crc_checked':True,
        'zip_member_reads':0,'metadata_reader_calls':0,'proof_or_intake_calls':0,'network_calls':0}
    receipt.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n');print(json.dumps(result))

if __name__=='__main__':main()
