function bind228(x,H){
 const f=x.c.files,d=x.d,ck=[],pin=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
 const add=(name,pass)=>ck.push({name,pass:!!pass}),m=Object.fromEntries(x.c.manifest.map(r=>[r.path,r])),b=Object.fromEntries(x.r.rows.map(r=>[r.path,r]));
 add("whole carrier",pin(H.fingerprint(x.cr),d.carrier));add("whole sidecar",pin(H.fingerprint(x.rr),d.readback));add("72 bodies",Object.keys(f).length===72&&Object.keys(m).length===72&&Object.keys(b).length===72);
 for(const[p,s]of Object.entries(f))add("body "+p,!!m[p]&&!!b[p]&&pin(H.fingerprint(s),m[p])&&pin(H.fingerprint(s),b[p]));
 for(const[p,q]of Object.entries(d.operative))add("operative "+p,typeof f[x.operativePaths[p]]==="string"&&pin(H.fingerprint(f[x.operativePaths[p]]),q));
 for(const[k,p]of[["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"],["activation","ACTUAL_ACTIVATION.json"]])add("original223 HEAD "+k,x.actual[k]===f["reference/baseline223/"+p]);
 add("unchanged source",x.source===f["source/OneEightLow111SmallSurvivorSuccessor.lean.txt"]);add("unchanged audit",x.audit===f["source/OneEightLow111SmallSurvivorSuccessorAudit.lean.txt"]);add("genuine source peer",x.peer===f["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]);return ck;
}