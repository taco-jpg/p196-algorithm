function audit(manifest){
 const errors=[];
 function err(where,message){errors.push({where,message})}
 function pin(v,where,gitRequired=false){if(!v||typeof v!=="object"){err(where,"missing pin object");return false;}if(!Number.isInteger(v.bytes)||v.bytes<0)err(where+".bytes","missing/noninteger byte count");if(typeof v.sha256!=="string"||!/^[0-9a-f]{64}$/.test(v.sha256))err(where+".sha256","missing/invalid SHA256");if(gitRequired&&(typeof v.git_blob!=="string"||!/^[0-9a-f]{40}$/.test(v.git_blob)))err(where+".git_blob","missing/invalid Git blob");return true;}
 for(const row of manifest.providers){
  const where=row.module,pr=row.provider;
  pin(row.source,where+".source",true);pin(row.object,where+".object");
  if(!Array.isArray(row.imports))err(where+".imports","not array");
  if(row.destination!==row.module.replaceAll(".","/")+".olean")err(where+".destination","noncanonical");
  if(!pr){err(where+".provider","missing");continue}
  if(pr.receipt)pin(pr.receipt,where+".receipt",true);
  if(pr.kind==="retained_gzip_carriers"){
   pin(pr.compressed,where+".compressed");
   if(!Array.isArray(pr.parts)||!pr.parts.length){err(where+".parts","empty/nonarray");continue}
   let offset=0;
   pr.parts.forEach((x,i)=>{pin(x.carrier,where+`.parts[${i}].carrier`,true);pin(x.part,where+`.parts[${i}].part`);if(x.index!==i)err(where+`.parts[${i}].index`,"order");if(x.offset!==offset)err(where+`.parts[${i}].offset`,"offset");offset+=x.part?.bytes||0;if(x.payload_key&&!["content","data","canonical_content"].includes(x.payload_key))err(where+`.parts[${i}].payload_key`,"unsupported");});
   if(pr.compressed&&offset!==pr.compressed.bytes)err(where+".parts","length sum differs from compressed");
  }else if(pr.kind==="retained_zlib_base64_chunks"){
   pin(pr.compressed,where+".compressed");
   if(!Array.isArray(pr.parts)||!pr.parts.length)err(where+".parts","empty/nonarray");else pr.parts.forEach((x,i)=>pin(x,where+`.parts[${i}]`,true));
  }else if(pr.kind==="direct_authenticated_git_blob"){pin(pr.object_blob,where+".object_blob",true);}
  else if(pr.kind==="original_partial_archive_member"){if(typeof pr.member!=="string")err(where+".member","missing member");if(!pr.original143)err(where+".original143","missing ledger row");}
  else err(where+".kind","unsupported");
  if(pr.kind!=="original_partial_archive_member"&&!pr.receipt)err(where+".receipt","required");
 }
 return errors;
}
