function checkReviewedSnapshotModels(F){
 const T=JSON.parse(F["RUNTIME_TARGETS.json"]).targets,A=JSON.parse(F["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]),clone=x=>JSON.parse(JSON.stringify(x)),checks=[];
 function guard(r,t,a){
  if(r.schema!==t.source_review_schema||r.schema!==a.per_module[t.module])return false;
  const expected=a.reviewed_snapshot_commit_per_module[t.module];if(expected!==t.review_snapshot_commit)return false;
  if(expected===null){if(r.schema!=="p196-root95-oldest-forward-r1-genuine-review-v1"||Object.hasOwn(r,"reviewed_commit"))return false;}
  else if(r.reviewed_commit!==expected)return false;
  for(const role of["source","audit"]){
   const keys=role==="source"?["source_origin_commit","source_snapshot","source_origin"]:["audit_origin_commit","audit_snapshot","audit_origin"],values=keys.filter(k=>Object.hasOwn(r,k)).map(k=>r[k]),e=r[role];if(Object.hasOwn(e,"commit"))values.push(e.commit);
   if(!values.length||values.some(v=>v!==t[role+"_origin_commit"])||e.path!==t[role+"_origin_path"]||e.bytes!==t[role+"_bytes"]||e.sha256!==t[role+"_sha256"])return false;
   const blobs=["git_blob","git_blob_sha1"].filter(k=>Object.hasOwn(e,k)).map(k=>e[k]);if(!blobs.length||blobs.some(v=>v!==t[role+"_git_blob"]))return false;
  }
  return true;
 }
 const add=(name,r,t,expected)=>checks.push({name,expected,observed:guard(r,t,A),passed:guard(r,t,A)===expected});
 for(const t of T)add("current exact authority "+t.module,JSON.parse(F[t.original_source_review.local_file]),t,true);
 const t=T[1],base=JSON.parse(F[t.original_source_review.local_file]);
 const mutations=[
 ["reviewed snapshot cannot collapse to source",r=>{r.reviewed_commit=t.source_origin_commit;},false],
 ["wrong reviewed snapshot",r=>{r.reviewed_commit="0".repeat(40);},false],
 ["source authority cannot collapse to snapshot",r=>{r.source_origin_commit=t.review_snapshot_commit;},false],
 ["conflicting source entry commit",r=>{r.source.commit=t.review_snapshot_commit;},false],
 ["conflicting source alias",r=>{r.source_snapshot="0".repeat(40);},false],
 ["all source origin declarations removed",r=>{for(const k of["source_origin_commit","source_snapshot","source_origin"])delete r[k];delete r.source.commit;},false],
 ["all Git aliases removed",r=>{delete r.source.git_blob;delete r.source.git_blob_sha1;},false],
 ["wrong second Git alias",r=>{r.source.git_blob_sha1="0".repeat(40);},false],
 ["consistent second Git alias",r=>{r.source.git_blob_sha1=t.source_git_blob;},true],
 ["wrong audit origin alias",r=>{r.audit_origin=t.source_origin_commit==="0".repeat(40)?"1".repeat(40):"0".repeat(40);},false],
 ["wrong audit path",r=>{r.audit.path+="-sibling";},false],
 ["wrong source byte count",r=>{r.source.bytes+=1;},false],
 ["wrong source SHA256",r=>{r.source.sha256="0".repeat(64);},false]
 ];
 for(const[name,fn,expected]of mutations){const r=clone(base);fn(r);add(name,r,t,expected);}
 const custom=T[5],cr=JSON.parse(F[custom.original_source_review.local_file]);cr.reviewed_commit=null;add("custom absent snapshot must remain absent",cr,custom,false);
 return{schema:"p196-native117-reviewed-snapshot-boundary-models-v1",status:checks.every(c=>c.passed)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.passed).length,checks_failed:checks.filter(c=>!c.passed).length,checks,qualification:"Pure-JS metadata boundary models for the reviewed-snapshot/origin/Git-alias adaptation, tied to whole inspected Python source. No Python or native program execution and no source-proof rerun."};
}
