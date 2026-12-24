from pathlib import Path
import ast, hashlib, json, re

SOURCE_ROOT = Path("/workspace/scratch/e8e69f9d0f3e/recovery/native154_exact_intake_control/payload/sources")
OUT = Path("/workspace/scratch/ee28969dc423/completewidth/global_terminal_control")
OUT.mkdir(exist_ok=True)
table_path = SOURCE_ROOT / "P196/N76WidthFourExclusion/WidthFourFrames.lean"
text = table_path.read_text()
body = text.split("def frames : List Frame := [", 1)[1].split("\n]\n", 1)[0]
frames = []
for row in re.findall(r"\{([^{}]+)\}", body):
    f = {}
    for key, value in re.findall(r"(\w+) := (\[[^\]]*\]|true|false|\d+)", row):
        f[key] = True if value == "true" else False if value == "false" else ast.literal_eval(value)
    assert len(f) == 15, f
    frames.append(f)
assert len(frames) == 76
EVEN = [0,16,5,8,3,11,14,9]
ODD = [10,7,12,13,11,5,7,4]
LOW = [[1,0,1,0,0,0,1,1], [0,1,0,1,1,1,0,0]]
HIGH = [[0,1,0,0,0,1,1,0], [1,0,1,1,1,0,0,0]]

def digits(xs, c):
    out = []
    for a in xs:
        out.append((a+c)%10)
        c = (a+c)//10
    return out

def exit_carry(xs, c):
    for a in xs: c = (a+c)//10
    return c

def phase(t): return t % 304
def shift(t): return (10*phase(t)//76)%8
def word(t):
    xs = EVEN if phase(t)%2 == 0 else ODD
    r = shift(t)
    return xs[r:] + xs[:r]
def low_in(t): return LOW[phase(t)%2][shift(t)]
def high_in(t): return HIGH[phase(t)%2][shift(t)]
def right_frame(t):
    f = dict(frames[t%76])
    ha = digits(word(t)[::-1], high_in(t))[0]
    vp = word((t+1)%304)[-1]
    f.update(lowIn=low_in(t), highLeft0=[ha]*len(f["highLeft0"]),
             highLeft1=[ha]*len(f["highLeft0"]), prefix0=True, prefix1=True,
             targetLeft=[vp]*len(f["targetLeft"]))
    return f
def pref(f, xs, b):
    h = f["highLeft0"] if exit_carry(xs[::-1], b)==0 else f["highLeft1"]
    return [a+b for a,b in zip(digits(xs,f["lowIn"]), h+digits(xs[::-1],b)[::-1])]
def full_window(f,xs):
    lo=exit_carry(xs,f["lowIn"])
    hi=exit_carry(xs[::-1],f["highIn"])
    l=f["lowHead0"] if lo==0 else f["lowHead1"]
    h=f["highLeft0"] if hi==0 else f["highLeft1"]
    r=f["highRight0"] if lo==0 else f["highRight1"]
    return [a+b for a,b in zip(digits(xs,f["lowIn"])+l, h+digits(xs[::-1],f["highIn"])[::-1]+r)]
def guards(f,xs):
    hi=exit_carry(xs[::-1],f["highIn"])
    lo=exit_carry(xs,f["lowIn"])
    return (f["prefix0"] if hi==0 else f["prefix1"]) and (f["suffix0"] if lo==0 else f["suffix1"])
def step(t,p,q):
    f=right_frame(t)
    xs=word(t)+p
    return all(a<=18 for a in xs) and guards(f,xs) and pref(f,xs,f["highIn"])==(f["targetLeft"]+word((t+1)%304)+q)[:8+len(p)]

adj = [[[q for q in range(19) if step(t,[p],[q])] for p in range(19)] for t in range(304)]
counts=[sum(map(len,a)) for a in adj]
cycle = None
for start in range(19):
    paths={start:[]}
    for t in range(304):
        nxt={}
        for p,path in paths.items():
            for q in adj[t][p]:
                if q not in nxt: nxt[q]=path+[p]
        paths=nxt
        if not paths: break
    if start in paths and len(paths[start])==304:
        cycle=paths[start]
        break
result={
 "status":"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",
 "scope":"Width-one original Step at every literal physical phase with actual frame highIn, complete bounded rows, both original Boolean guards, and phase303-to0 closure. No terminal equality is assumed.",
 "source_sha256":hashlib.sha256(table_path.read_bytes()).hexdigest(),
 "phase_edge_counts":counts,
 "empty_phases":[t for t,n in enumerate(counts) if n==0],
 "cycle":cycle,
}
if cycle is not None:
    defects=[]
    for t,p in enumerate(cycle):
        q=cycle[(t+1)%304]
        f=right_frame(t); xs=word(t)+[p]; ys=word((t+1)%304)+[q]
        raw=full_window(f,xs); target=f["targetLeft"]+ys+f["targetRight"]
        assert len(raw)==len(target)==10
        assert raw[:9]==target[:9] and step(t,[p],[q])
        defects.append(raw[-1]-target[-1])
    result["terminal_defects"]=defects
    result["nonzero_terminal_phases"]=[t for t,e in enumerate(defects) if e!=0]
(OUT/"width_one_result.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({k:v for k,v in result.items() if k not in ("phase_edge_counts", "terminal_defects", "cycle")},indent=2))
if cycle is not None: print("cycle="+str(cycle))

