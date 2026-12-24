from pathlib import Path
import hashlib,json

def step(n): return n+int(str(n)[::-1])
def pair_word(n):
    d=[int(c) for c in str(n)[::-1]]
    return [a+b for a,b in zip(d,d[::-1])]
half=[9,18,10,7,12,5,14,3,7,10,18,9,0,8,2,6]
q=half+[10]+half[::-1]
d=[max(x-9,0) for x in half]+[5]+[min(x,9) for x in half[::-1]]
m=sum(x*10**i for i,x in enumerate(d))
trajectory=[m]
for _ in range(5): trajectory.append(step(trajectory[-1]))
k=15
expected=[1]+[9]*k+[15,14,15]+[9]*k+[1]
actual=pair_word(trajectory[2])
assert pair_word(m)==q
assert actual==expected
clock=[int(len(str(b))>len(str(a))) for a,b in zip(trajectory,trajectory[1:])]
assert clock==[1,1,0,0,0]
assert all(str(x)!=str(x)[::-1] for x in trajectory[:-1])
assert str(trajectory[-1])==str(trajectory[-1])[::-1]
assert [x%99 for x in trajectory]==[44,88,77,55,11,22]
r={'status':'COMPUTATIONAL_ONLY_PENDING_LEAN','purpose':'One additional genuine growth predecessor does not universally exclude the core3 frame; no actual196 membership',
    'k':k,'predecessor':m,'predecessor_pair_word':q,'trajectory':trajectory,'widths':[len(str(x)) for x in trajectory],
    'clock':clock,'post_frame':actual,'residues99':[x%99 for x in trajectory],
    'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
p=Path(__file__).parent/'k15_growth_predecessor_control.json'
p.write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
