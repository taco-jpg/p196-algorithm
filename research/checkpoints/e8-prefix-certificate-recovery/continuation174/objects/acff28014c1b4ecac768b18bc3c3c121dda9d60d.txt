(function assemblePinnedNativeInputs(index,readFullText,G){
 const out={...(index.literal_inputs||{})};function body(p){const text=readFullText(p.git_blob),got=G.textPin(text);for(const k of ["git_blob","sha256","bytes"])if(got[k]!==p[k])throw Error("Full pinned input mismatch "+p.git_blob);return{pin:p,text};}
 for(const[k,p]of Object.entries(index.body_inputs||{}))out[k]=body(p);
 for(const[k,p]of Object.entries(index.json_inputs||{}))out[k]=JSON.parse(body(p).text);
 for(const[k,p]of Object.entries(index.text_inputs||{}))out[k]=body(p).text;
 return out;
})