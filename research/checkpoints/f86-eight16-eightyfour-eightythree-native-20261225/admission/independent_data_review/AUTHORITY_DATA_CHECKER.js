/* Supplemental pure DATA checks of exact immutable custody and preparation metadata.
 * No archive inflation, original endpoint or project-code execution.
 */
function verifyEight16AuthorityData(i) {
 const checks=[], ck=(check,passed)=>checks.push({check,passed:!!passed});
 const by=Object.fromEntries(i.custodyFiles.map(r=>[r.filename,r]));
 ck("original custody23 exact additions only",i.custodyFiles.length===23&&i.custodyFiles.every(r=>r.status==="added"&&r.filename.startsWith(i.custodyRoot+"/")));
 for(const family of ["outer","inner"]){
  const tree=i.rawTrees[family],rows=i.chunks[family].chunks;
  ck(family+" raw chunk tree complete",tree.truncated===false&&tree.tree.length===5&&rows.length===5);
  for(const row of rows){
   const leaf=row.path.split("/").pop(),t=tree.tree.find(x=>x.path===leaf),actual=by[i.custodyRoot+"/"+row.path];
   ck(family+" saved raw immutable mode/blob/size "+leaf,!!t&&t.type==="blob"&&t.mode==="100644"&&t.sha===row.git_blob_sha1&&t.size===row.bytes&&!!actual&&actual.sha===row.git_blob_sha1);
  }
 }
 ck("original before-self whole-readback record contains22 bodies",i.originalReadbacks.length===22&&i.originalReadbacks.every(x=>x.full_readback===true));
 for(const row of i.originalReadbacks)ck("authentic original collector whole-readback Git identity "+row.path,by[i.custodyRoot+"/"+row.path]?.sha===row.git_blob_sha1);
 ck("current preparation8 exact additions only",i.preparationFiles.length===8&&i.preparationFiles.every(r=>r.status==="added"&&r.filename.startsWith(i.reviewRoot+"/")));
 ck("preparation8 complete remote readbacks",i.preparationReadbacks.length===8&&i.preparationReadbacks.every(r=>r.full_body_equal===true&&i.preparationFiles.find(f=>f.filename===i.reviewRoot+"/"+r.path)?.sha===r.git_blob_sha1));
 return checks;
}
