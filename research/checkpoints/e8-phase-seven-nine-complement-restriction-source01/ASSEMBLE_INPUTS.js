(async function assemble(index,fetchOrdinary,pinText){
 if(index.schema!=="p196.e8-nine-complement.author-verifier-inputs.v1"||index.opaque_inputs.length)throw Error("ordinary input index required");
 const docs={};
 for(const f of index.files){
  if(!/^[a-f0-9]{40}$/.test(f.git_blob))throw Error("full ordinary pin");
  const text=await fetchOrdinary(f.git_blob),p=pinText(text);
  if(p.git_blob!==f.git_blob||p.sha256!==f.sha256||p.bytes!==f.bytes)throw Error("input identity "+f.role);
  docs[f.role]={text,pin:p};
 }
 return docs;
})
