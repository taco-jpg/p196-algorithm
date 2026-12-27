"""Reproduce only the saved source DATA checks; never invoke Lean or a controller."""
from pathlib import Path
import hashlib, json, runpy, sys

def encoded(value):
    return (json.dumps(value,indent=2,ensure_ascii=False)+'\n').encode('utf-8')

def main():
    if len(sys.argv)!=4:
        raise SystemExit('usage: REPRODUCE_REVIEW.py CANDIDATE_PACKET REVIEW_PACKET OUTPUT_JSON')
    candidate,review,out=map(Path,sys.argv[1:])
    bindings=json.loads((review/'REVIEW_INPUT_BINDINGS.json').read_bytes())
    author_pin=next(r for r in bindings['candidate_files'] if r['path']=='AUTHOR_DATA_CHECKER.py')
    author_bytes=(candidate/'AUTHOR_DATA_CHECKER.py').read_bytes()
    if hashlib.sha256(author_bytes).hexdigest()!=author_pin['sha256']:
        raise SystemExit('author DATA checker identity mismatch')
    author=runpy.run_path(str(candidate/'AUTHOR_DATA_CHECKER.py'))['check_packet'](candidate)
    author_text=encoded(author)
    if author_text!=(candidate/'AUTHOR_DATA_CHECKS.json').read_bytes():
        raise SystemExit('complete author DATA report differs from current source packet')
    if author_text!=(review/'AUTHOR_REPRODUCED.json').read_bytes():
        raise SystemExit('complete author DATA report differs from preserved review reproduction')
    checker=runpy.run_path(str(review/'INDEPENDENT_DATA_CHECKER.py'))
    result=checker['verify'](candidate,review)
    out.parent.mkdir(parents=True,exist_ok=True)
    data=encoded(result);out.write_bytes(data)
    print(json.dumps({'status':result['status'],'checks':result['checks'],'failed':result['failed'],
        'author_records':author['checks'],'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}))
    if result['failed']:
        raise SystemExit(1)

if __name__=='__main__':main()
