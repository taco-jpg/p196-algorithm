#!/usr/bin/env python3
"""Rebuild derived matrices from archived learner bytes and archived masks only."""
import argparse,gzip,hashlib,json,struct,subprocess,tempfile
from pathlib import Path

def sha(path):
    h=hashlib.sha256()
    with path.open('rb') as stream:
        while chunk:=stream.read(1024*1024):h.update(chunk)
    return h.hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('manifest',type=Path)
    p.add_argument('--round',type=int,required=True)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args();root=args.manifest.resolve().parent
    data=json.loads(args.manifest.read_text())
    recipe=next(x for x in data['derived_products'] if x['round']==args.round)
    for name,expected in data['rebuild_source_hashes'].items():assert sha(root/name)==expected,name
    learner=root/recipe['learner'];guard=root/recipe['guard']
    assert sha(learner)==recipe['learner_sha256'] and sha(guard)==recipe['guard_sha256']
    args.output.mkdir(parents=True,exist_ok=True)
    initial=args.output/f'round{args.round:03}.initial.dfa'
    saturated=args.output/f'round{args.round:03}.saturated.dfa'
    assert not initial.exists() and not saturated.exists()
    with tempfile.TemporaryDirectory() as tmp:
        binary=Path(tmp)/'rebuild_product'
        command=['g++','-O2','-std=c++20','-I'+str(root/'base'),str(root/'learner/rebuild_product.cpp'),'-o',str(binary)]
        subprocess.run(command,check=True)
        with initial.open('wb') as stream:
            subprocess.run([str(binary),str(learner),str(guard),str(recipe['safety_depth'])],stdout=stream,check=True)
    assert sha(initial)==recipe['initial_sha256'], 'initial product byte mismatch'
    maskfile=root/recipe['saturated_mask_file']
    assert sha(maskfile)==recipe['saturated_mask_file_sha256']
    masks=gzip.decompress(maskfile.read_bytes())
    assert len(masks)==2*recipe['states']
    with initial.open('rb') as inp,saturated.open('wb') as out:
        out.write(inp.readline())
        for index,line in enumerate(inp):
            mask=struct.unpack_from('<H',masks,2*index)[0]
            out.write(str(mask).encode()+b' '+line.split(b' ',1)[1])
    assert sha(saturated)==recipe['saturated_sha256'], 'saturated product byte mismatch'
    print(json.dumps({'round':args.round,'status':'BYTE_EXACT_RECONSTRUCTION',
                      'initial_sha256':sha(initial),'saturated_sha256':sha(saturated),
                      'learning_performed':False,'closure_search_performed':False}))

if __name__=='__main__':main()
