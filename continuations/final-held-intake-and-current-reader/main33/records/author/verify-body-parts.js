return function(H,index){
 const current=index.current_parts.map(p=>({kind:"current",index:p.index,identity:p.identity,records:p.records}));
 const historic=index.historical_parts.map((p,i)=>({kind:"historical",index:i,identity:p.identity,records:p.records}));
 const parts=[...current,...historic];
 function verify(part,text){
  const pin=H.pin(text);for(const k of ["git_blob","bytes","sha256"])if(pin[k]!==part.identity[k])throw Error("Complete body carrier identity differs");
  const d=JSON.parse(text);if(!Array.isArray(d.records)||d.records.length!==part.records.length)throw Error("Complete carrier count differs");
  const rows=[];
  for(let i=0;i<d.records.length;i++){
   const r=d.records[i],e=part.records[i],expectedPath=e.path||e.original_path;
   if(r.original_path!==expectedPath||r.mode!==e.mode||typeof r.complete_utf8!=="string")throw Error("Complete body selector differs");
   const p=H.pin(r.complete_utf8);for(const k of ["git_blob","bytes","sha256"])if(p[k]!==r.identity[k]||p[k]!==e.identity[k])throw Error("Complete body bytes differ");
   if(part.kind==="current"&&r.original_commit!=="9b8209e865bf78c5108dc6fa548de3c27adde983")throw Error("Current original cut differs");
   if(part.kind==="historical"&&r.original_commit!==e.original_commit)throw Error("Historical read context differs");
   rows.push({path:r.original_path,mode:r.mode,identity:p,original_commit:r.original_commit});
  }
  return {kind:part.kind,index:part.index,carrier:part.identity,record_count:rows.length,payload_bytes:rows.reduce((a,r)=>a+r.identity.bytes,0),records:rows,complete_literal_identity_checks:3+rows.length*8};
 }
 return {parts,verify};
}