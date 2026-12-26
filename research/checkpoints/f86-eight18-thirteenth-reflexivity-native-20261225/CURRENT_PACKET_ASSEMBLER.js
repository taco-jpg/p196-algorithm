(function assembleGate(writes, baselineRows, sourceRows, authorityRows, aliasRows, planned, hash) {
  const rows=new Map(baselineRows.map(r=>[r.path,{...r,origin:{kind:"baseline",path:r.path}}]));
  const add=(row,origin)=>{const prev=rows.get(row.path);if(prev&&prev.git_blob_sha1!==row.git_blob_sha1)throw Error("Graft collision "+row.path);rows.set(row.path,{...row,origin});};
  for(const r of sourceRows)add({...r,path:"current_repair/"+r.path},{kind:"current_source_review",path:r.path});
  for(const r of authorityRows){
    const path=r.kind==="admission"?"accepted_seven/admission_packet/"+r.path.slice(10):"original_failure/current_selected/"+r.path.slice(9);
    add({...r,path},{kind:r.kind,path:r.path});
  }
  for(const r of aliasRows)add(r,{kind:"accepted_seven_alias",path:r.origin});
  const preserve=[];
  for(const r of baselineRows){
    const replacement=writes[r.path];
    const overwrite=planned.includes(r.path)||(replacement!==undefined&&hash(replacement).git_blob_sha1!==r.git_blob_sha1);
    const path=overwrite?"prior/five_actual/"+r.path:r.path;
    if(overwrite)add({...r,path},{kind:"overwritten_baseline",path:r.path});
    preserve.push({original_path:r.path,current_path:path,mode:r.mode,bytes:r.bytes,sha256:r.sha256,git_blob_sha1:r.git_blob_sha1});
  }
  for(const [path,s]of Object.entries(writes))rows.set(path,{path,...hash(s),origin:{kind:"whole_current_write",path}});
  return {rows:[...rows.values()].sort((a,b)=>a.path.localeCompare(b.path)),preserve,
    unchanged:preserve.filter(r=>r.original_path===r.current_path).length,
    copied:preserve.filter(r=>r.original_path!==r.current_path).length};
})
