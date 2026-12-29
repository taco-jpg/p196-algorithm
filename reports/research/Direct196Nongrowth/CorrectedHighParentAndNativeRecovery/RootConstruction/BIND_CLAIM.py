import pathlib,json,os
r=pathlib.Path('/workspace/scratch/p196-387-ten-nine-eleven-high-native-v115')
t=json.loads("{\"taskId\":\"p196-root370-O10911089-same-parent-classifier\",\"agentNumber\":370,\"owner\":\"bowen\",\"fence\":1,\"expiresAt\":1798511307261,\"status\":\"active\",\"resultEventId\":null,\"updatedAt\":1798510407261}")
t['operator']=387
d=json.loads((r/'INPUT.json').read_text());d['claim']=t
with (r/'INPUT.json').open('w') as f:json.dump(d,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
old=(r/'GUARD.py').read_text()
with (r/'metadata-history/runner-v1/GUARD.py').open('x') as f:f.write(old);f.flush();os.fsync(f.fileno())
needle='need(int(time.time()*1000)<p["claim"]["expiresAt"],"Scope expired; no invocation")'
assert old.count(needle)==1
new=old.replace(needle,'need(p["claim"].get("status")=="active","Scope is not active")\nneed(int(time.time()*1000)+305000<p["claim"]["expiresAt"],"Scope does not cover full active and managed cleanup window")')
with (r/'GUARD.py').open('w') as f:f.write(new);f.flush();os.fsync(f.fileno())
print(json.dumps({'status':'CURRENT_CLAIM_BOUND','task':t,'native_calls':0}))
