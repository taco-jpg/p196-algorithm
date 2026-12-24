"""Read one exact certificate member; never expand or regenerate a graph."""
from pathlib import Path
import argparse, hashlib, json, tarfile

BASE=Path(__file__).resolve().parent
CATALOG_SHA='b8fd5b7cd7ae381098aa2787f720a3013bbf7ece2078bcbaa74dec726eda6f55'
digest=lambda data:hashlib.sha256(data).hexdigest()

def read_member(cut,depth,kind):
    assert cut in range(4) and depth in range(1,8) and kind in ['rank','potential']
    raw=(BASE/'SPATIAL8_CERTIFICATE_CATALOG.json').read_bytes()
    assert digest(raw)==CATALOG_SHA
    records=[r for r in json.loads(raw)['certificates'] if r['cut']==cut and r['depth']==depth]
    assert len(records)==1
    record=records[0];archive=BASE/record['archive']
    assert digest(archive.read_bytes())==record['archive_sha256']
    with tarfile.open(archive,'r:gz') as tf:
        entry=tf.getmember(record[kind+'_member']);assert entry.isfile()
        payload=tf.extractfile(entry).read()
    assert digest(payload)==record[kind+'_sha256']
    data=json.loads(payload)
    assert (data['cut'],data['k'],data['T'])==(cut,depth,228)
    assert data['graph_sha256']==record['graph_sha256']
    return record,payload

def load_member(cut,depth,kind):
    record,payload=read_member(cut,depth,kind)
    return record,json.loads(payload)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--cut',type=int,required=True,choices=range(4))
    p.add_argument('--depth',type=int,required=True,choices=range(1,8))
    p.add_argument('--kind',required=True,choices=['rank','potential'])
    p.add_argument('--out',type=Path)
    a=p.parse_args();record,payload=read_member(a.cut,a.depth,a.kind)
    target=a.out or Path('/tmp/p196_29b_certificate_members')/f'cut{a.cut}_depth{a.depth}_{a.kind}.json'
    target.parent.mkdir(parents=True,exist_ok=True)
    reused=target.exists()
    if reused:assert digest(target.read_bytes())==digest(payload),'Existing different file retained'
    else:target.write_bytes(payload)
    print(json.dumps({'output':str(target.resolve()),'bytes':len(payload),'sha256':digest(payload),
                      'reused_existing':reused,'catalog_sha256':CATALOG_SHA,
                      'archive':record['archive'],'member':record[a.kind+'_member'],
                      'graph_read_or_regenerated':False}))
