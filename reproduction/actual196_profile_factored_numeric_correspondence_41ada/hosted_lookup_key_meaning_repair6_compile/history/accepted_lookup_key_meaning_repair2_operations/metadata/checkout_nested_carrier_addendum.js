function checkNestedCarriers(requirements,index) {
 const expected={},actual=Object.fromEntries(index.entries.map(r=>[r.sha256,r]));
 for(const row of Object.values(requirements.contents)){
  const r=row.kind==='git_blob'?row:['gzip_decode','zip_member','base64_zip_member'].includes(row.kind)?row.carrier:null;
  if(r){const v={sha256:r.sha256,git_blob:r.blob,bytes:r.bytes};
   if(expected[r.sha256]&&JSON.stringify(expected[r.sha256])!==JSON.stringify(v))throw Error('Conflicting carrier');
   expected[r.sha256]=v;}
 }
 const keys=Object.keys(expected).sort(),actualKeys=Object.keys(actual).sort();
 const pass=JSON.stringify(keys)===JSON.stringify(actualKeys)&&keys.every(k=>JSON.stringify(expected[k])===JSON.stringify(actual[k]));
 return {id:'checkout_exact_set',pass,detail:{expected_payloads:keys.length,actual_payloads:actualKeys.length,nested_carriers_included:true}};
}
return checkNestedCarriers;
