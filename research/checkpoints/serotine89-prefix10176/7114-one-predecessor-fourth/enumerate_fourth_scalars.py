#!/usr/bin/env python3
"""New supplied-Z-to-A fourth-column scalar check; no orbit search."""
from itertools import product
import json
rows=[]
for z2,low,high,targets,tag in [(9,0,1,[9,14],"639-z2=9"),(14,1,1,[9,14],"639-z2=14"),(17,1,0,[14],"6314"),(4,0,1,[9],"689-ng")]:
 for x,d in product(range(19),range(2)):
  a3=(x+low)%10+(x+d)%10
  if (x+d)//10==high and a3 in targets:
   rows.append(dict(branch=tag,z2=z2,z3=x,a3=a3,low3=low,high3=high,high4=d))
growth=[]
for q,l,x,d in product([7,16],[0,1],range(19),range(2)):
 low3=(q+l)//10;high3=(x+d)//10
 a3=(x+low3)%10+(q+high3)%10
 if a3==9:
  assert (x,high3) in [(2,0),(11,1)]
  growth.append(dict(z2=q,low2=l,z3=x,a3=a3,low3=low3,high3=high3,high4=d))
expected={
 "639-z2=9":{(9,9,1),(14,9,1),(17,14,0)},
 "639-z2=14":{(14,9,0),(16,14,1)},
 "6314":{(6,14,1)},
 "689-ng":{(9,9,1),(14,9,1)}
}
for tag,wanted in expected.items():
 assert {(r["z3"],r["a3"],r["high4"]) for r in rows if r["branch"]==tag}==wanted
print(json.dumps({"status":"COMPUTATIONAL_ONLY_NOT_LEAN_ACCEPTED","nongrowth":rows,"growth":growth,"fixed_word_search":False,"candidate_native_invocations":0},indent=2))
