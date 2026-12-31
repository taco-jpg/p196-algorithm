"use strict";
function reproduceU18Review(M,B) {
  const hraw=B[M.helpers.hash.git_blob];
  if(typeof hraw!=="string")throw Error("Missing exact hash helper");
  const H=Function(hraw)();
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const get=id=>{
    const s=B[id.git_blob];
    if(typeof s!=="string"||!same(H.ident(s),id))throw Error("Missing or changed exact input "+id.git_blob);
    return s;
  };
  for(const id of Object.values(M.helpers))get(id);
  const I={blobs:{...B}};
  for(const [key,id] of Object.entries(M.strings))I[key]=get(id);
  const C=JSON.parse(I.complete);
  for(const m of C.members){
    if(!same(H.ident(m.body),m.identity))throw Error("Changed author member "+m.path);
    I.blobs[m.identity.git_blob]=m.body;
  }
  for(const id of Object.values(M.ownerInputs))get(id);
  I.authorReproduction=get(M.authorReproduction);
  const S=Function(get(M.helpers.scanner))(),P=Function(get(M.helpers.parser))();
  const F=Function(get(M.helpers.fields)+";return fields;")();
  const out=Function(get(M.checker))().reviewU18(I,H,S,P,F);
  const body=JSON.stringify(out,null,2)+"\n";
  if(!same(H.ident(body),M.expected_checks))throw Error("Independent report changed");
  return {body,identity:H.ident(body),totals:out.totals,whole_result_equal:body===get(M.expected_checks)};
}
return {reproduceU18Review};
