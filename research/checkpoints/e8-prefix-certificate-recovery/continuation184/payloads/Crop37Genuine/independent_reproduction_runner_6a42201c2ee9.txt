(function reproduce(index,texts,H,G){
 const get=p=>{const s=texts[p.git_blob];if(typeof s!=="string")throw Error("Missing full ordinary body "+p.git_blob);const a=G.textPin(s);if(a.git_blob!==p.git_blob||a.sha256!==p.sha256||a.bytes!==p.bytes)throw Error("Full identity "+p.git_blob);return s;};
 const inputIndex=JSON.parse(get(index.input_index)),documents=inputIndex.documents.map(r=>({...r,text:get(r.pin)})),input={documents},canonical=JSON.parse(get(index.canonical_input));
 const results=[
 eval(get(index.interface_verifier))(input,G.textPin),
 eval(get(index.math_verifier))(input,G.textPin),
 eval(get(index.canonical_verifier))(canonical,documents,G.textPin,G.treeHash,G.objectHash,H.utf8)
 ];
 for(let j=0;j<results.length;j++)if(JSON.stringify(results[j],null,2)+"\n"!==get(index.outputs[j]))throw Error("Independent output differs "+j);
 return{passed:results.map(r=>r.check_count),total:results.reduce((n,r)=>n+r.check_count,0),finite_census_repeated:false,author_finite_evaluator_executed:false,compiler_executed:false};
})
