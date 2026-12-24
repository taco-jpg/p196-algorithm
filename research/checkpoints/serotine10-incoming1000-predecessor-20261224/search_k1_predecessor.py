from pathlib import Path
import hashlib,json

def step(n):
    return n+int(str(n)[::-1])

def pair_word(n):
    d=[int(c) for c in str(n)[::-1]]
    return [a+b for a,b in zip(d,d[::-1])]

def palindrome(n):
    return str(n)==str(n)[::-1]

out=Path(__file__).parent
start,stop,residue=10000,1000000,44
first=start+((residue-start)%99)
found=[]
counts={'tested_predecessors':0,'six_digit_successors':0,'matching_full_post_frame':0,'matching1000_and_first4':0,'first5_from_predecessor':0}
digest=hashlib.sha256()
for m in range(first,stop,99):
    counts['tested_predecessors']+=1
    n=step(m)
    digest.update(f'{m},{n}\n'.encode())
    if not 100000<=n<1000000:
        continue
    counts['six_digit_successors']+=1
    if pair_word(step(n)) != [1,9,15,14,15,9,1]:
        continue
    counts['matching_full_post_frame']+=1
    orbit=[n]
    for _ in range(4):
        orbit.append(step(orbit[-1]))
    growth=[int(len(str(b))>len(str(a))) for a,b in zip(orbit,orbit[1:])]
    if growth != [1,0,0,0] or any(palindrome(x) for x in orbit[:-1]) or not palindrome(orbit[-1]):
        continue
    counts['matching1000_and_first4']+=1
    first5=not palindrome(m)
    counts['first5_from_predecessor']+=int(first5)
    found.append({'predecessor':m,'incoming':n,'predecessor_growth':int(len(str(n))>len(str(m))),
        'trajectory':[m]+orbit,'clock':[int(len(str(n))>len(str(m)))]+growth,
        'incoming_pair_word':pair_word(n),'post_pair_word':pair_word(step(n)),
        'trajectory_mod99':[x%99 for x in [m]+orbit],'first5_from_predecessor':first5})
result={'status':'COMPUTATIONAL_ONLY_NO_LEAN_ACCEPTANCE','purpose':'Test one genuine ordinary predecessor of the surviving original1000 core3 at k1; no actual196 membership claimed',
    'range':{'start_inclusive':start,'stop_exclusive':stop,'modulus':99,'residue':residue},
    'counts':counts,'ordered_input_output_digest':digest.hexdigest(),
    'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'controls':found}
(out/'k1_predecessor_controls.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'counts':counts,'first_controls':found[:3],'result_sha256':hashlib.sha256((out/'k1_predecessor_controls.json').read_bytes()).hexdigest()}))
