function assess(I,pin){
 const checks=[];const need=(v,name)=>checks.push({name,pass:!!v});
 const picked=n=>n.toLowerCase().endsWith(".json")&&n.split("/").pop().toLowerCase().includes("manifest");
 const C=I.checker,P=I.proposal,T=I.transport;
 need(C.includes('paths = [p for p in inventory if p.lower().endswith(".json") and "manifest" in Path(p).name.lower()]'),"exact filename-discovery rule");
 need(C.includes('elif isinstance(value, dict) and isinstance(value.get("files"), list):\n            for row in value["files"]:\n                check(name, row["path"], row.get("sha256"), row.get("bytes"))'),"exact generic missing-key dereference");
 need(P.changes.length===2,"two identified historical inputs");
 for(const r of P.changes){
  const b=I.bodies[r.original_relative_path],j=JSON.parse(b),p=pin(b);
  need(p.bytes===r.bytes&&p.sha256===r.sha256&&p.blob===r.git_blob_sha1,"whole identity "+r.original_relative_path);
  need(picked(r.original_repository_path),"old name selected "+r.original_relative_path);
  need(Array.isArray(j.files)&&j.files.length===r.row_count&&j.files.every(x=>Object.hasOwn(x,"relative_path")&&!Object.hasOwn(x,"path")),"all rows use historical field, not generic path "+r.original_relative_path);
  need(!C.includes(j.schema),"no named checker schema for "+j.schema);
  need(r.proposed_archive_path===r.original_repository_path+".txt"&&!picked(r.proposed_archive_path),"archival name classification "+r.original_relative_path);
  const e=T.entries.find(x=>x.path===r.proposed_archive_path);
  need(e&&e.bytes===p.bytes&&e.sha256===p.sha256&&e.git_blob_sha1===p.blob,"new transport binds unchanged bytes "+r.original_relative_path);
 }
 need(T.schema===1&&T.entries.length===2&&new Set(T.entries.map(x=>x.path)).size===2,"existing noncyclic transport schema");
 need(T.entries.every(x=>!x.path.startsWith("/")&&!x.path.split("/").includes("..")&&!x.path.includes("\\")&&Number.isInteger(x.bytes)&&x.bytes>=0&&/^[a-f0-9]{64}$/.test(x.sha256)&&/^[a-f0-9]{40}$/.test(x.git_blob_sha1)),"all required transport fields valid");
 need(C.includes('role="transported-file"')&&C.includes('expected_git_blob=row["git_blob_sha1"]'),"unchanged handler checks root-relative three-pin identity");
 const a=I.joins.review,b=I.joins.partial;
 need(a.length===147&&a.every(r=>r.matches.length),"147 reviewed inputs join retained current payload identities");
 need(b.length===125&&b.filter(r=>r.matches.length).length===78&&b.filter(r=>!r.matches.length).length===47,"old partial context has 78 retained and 47 historical-only rows");
 need(P.tool_changes.length===0&&P.source_or_audit_changes.length===0&&P.native_actions===0,"no verifier/source/proof change");
 return {schema:"p196.root118.checkpoint-schema.static-design-checks.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,qualification:"Pure JavaScript metadata/schema checks; no Python checker, repository mutation or native execution."};
}
