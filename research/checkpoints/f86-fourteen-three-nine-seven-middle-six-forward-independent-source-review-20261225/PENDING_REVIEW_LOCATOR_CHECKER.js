function verifyForwardLocatorResolution(I,H){
const F=I.files,G=JSON.parse(F["EXACT_SOURCE_CLOSURE.json"]),M=new Map(I.tree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
const records=[],resolutions=[],add=(id,pass)=>records.push({id,pass});
for(const p of G.pending){
add("source-present/"+p.module,M.has(p.source.file));add("audit-present/"+p.module,M.has(p.audit.file));
if(!p.source_review_file)continue;
const path=M.has(p.source_review_file)?p.source_review_file:"parent/"+p.source_review_file,body=F[path]||I.resolved_files[path],j=JSON.parse(body),pin=H.fingerprint(body),r=M.get(path);
add("whole-review/"+p.module,!!r&&r.sha===pin.git_blob_sha1&&r.size===pin.bytes&&r.mode===pin.mode);
add("review-source-audit/"+p.module,j.status==="PASS_UNCOMPILED"&&j.module===p.module&&["bytes","sha256","git_blob_sha1"].every(k=>j.source[k]===p.source[k]&&j.audit[k]===p.audit[k]));
if(path!==p.source_review_file)resolutions.push(path);
}
const PM=new Set(I.parent_rows.map(r=>r.path));
add("parent-pending-current-paths",I.parent_closure.pending.every(p=>PM.has(p.source.file)&&PM.has(p.audit.file)&&(!p.source_review_file||PM.has(p.source_review_file))));
add("exact-three-locator-resolutions",resolutions.length===3);
return {schema:1,status:records.every(r=>r.pass)?"PASS_BOUNDED_LOCATOR_RESOLUTION":"FAIL",check_count:records.length,failed:records.filter(r=>!r.pass).length,checks:records};
}