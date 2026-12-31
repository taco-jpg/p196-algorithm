return function pathVersionMatrix(H,source,mode){
 if(mode==="encode"){
  const R=source.routes,V=source.versions,keys=Object.keys(V),header={};for(const k of keys)if(k!=="versions")header[k]=V[k];
  const cc=["query_index","tuple","path","subject","logical_subject_path","purpose","disposition","chosen_original_path","version_indexes","source_projection","whole_authenticated_identity"];
  return{schema:"p196.fixed51.lossless-path-version-matrix.v1",original_ledger_identity:H.pin(JSON.stringify(V,null,2)+"\n"),original_ledger_keys:keys,original_ledger_header:header,content_columns:cc,contents:R.contents.map(c=>cc.map(k=>Object.prototype.hasOwnProperty.call(c,k)?c[k]:null)),version_columns:["index","path","query_index","occurrences"],versions:R.versions.map(v=>[v.index,v.path,v.query_index,v.occurrences]),qualification:R.qualification};
 }
 if(mode==="decode"){
  const M=source,contents=M.contents.map(row=>{const c={};M.content_columns.forEach((k,i)=>{if(row[i]!==null)c[k]=row[i];});return c;});
  if(contents.some((c,i)=>c.query_index!==i))throw Error("CONTENT_INDEX");
  const rows=M.versions.map((r,i)=>{if(r[0]!==i)throw Error("VERSION_INDEX");return{path:r[1],tuple:contents[r[2]].tuple,occurrences:r[3],index:r[0]};}),V={};
  for(const k of M.original_ledger_keys)V[k]=k==="versions"?rows:M.original_ledger_header[k];
  if(JSON.stringify(H.pin(JSON.stringify(V,null,2)+"\n"))!==JSON.stringify(M.original_ledger_identity))throw Error("ORIGINAL_LEDGER_BYTE_INVERSE");
  return{contents,original_ledger:V,versions:M.versions.map(r=>({index:r[0],path:r[1],query_index:r[2],occurrences:r[3],current_path:contents[r[2]].path,tuple:contents[r[2]].tuple}))};
 }
 throw Error("MODE");
};
