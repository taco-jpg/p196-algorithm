import json,pathlib,hashlib,sys
inp=json.loads(pathlib.Path(sys.argv[1]).read_text())
q=inp["prefix"]+inp["interior"]+list(reversed(inp["prefix"]))
def carry(v):
 c=[0]
 for x in v:c.append((x+c[-1])//10)
 return c
def step(v):
 c=carry(v);digits=[(x+c[i])%10 for i,x in enumerate(v)]
 if c[-1]:digits.append(c[-1])
 return [digits[i]+digits[-1-i] for i in range(len(digits))]
rows=[q]
for _ in range(4):rows.append(step(rows[-1]))
out={"scope":"single new physical counterexample candidate, not an orbit196 assertion","input":inp,"rows":[{"name":name,"width":len(v),"word":v,"prefix6":v[:6],"column6":v[6],"carry":carry(v),"terminal":carry(v)[-1],"symmetric":v==list(reversed(v)),"center_even":len(v)%2==0 or v[len(v)//2]%2==0} for name,v in zip(["Q","P","O","N","M"],rows)],"inverse_calls":0,"rank_calls":0,"census_calls":0,"candidate_count":1}
path=pathlib.Path(sys.argv[2])
with path.open("x") as f:f.write(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
