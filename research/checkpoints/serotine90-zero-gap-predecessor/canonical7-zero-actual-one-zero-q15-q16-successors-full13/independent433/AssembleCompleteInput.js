function assembleActualQ15Q16IndependentInput433(manifestWrapper,templateWrapper,orderedAuthorParts,U){
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 if(!manifestWrapper||typeof manifestWrapper.body!=="string"||!same(id(manifestWrapper.body),manifestWrapper.record))throw Error("independent manifest identity");
 const M=JSON.parse(manifestWrapper.body);
 if(M.schema!=="p196-433-actual13-q15-q16-independent-recovery-v1")throw Error("independent manifest schema");
 if(!templateWrapper||!same(id(templateWrapper.body),templateWrapper.record)||!same(templateWrapper.record,M.template))throw Error("independent template identity");
 for(const w of [M.author_manifest,M.author_loader])if(!w||typeof w.body!=="string"||!same(id(w.body),w.record))throw Error("author DATA source identity");
 const T=JSON.parse(templateWrapper.body);
 const assemble=Function(M.author_loader.body+";return assembleActualQ15Q16SourceInput436;")();
 const A=assemble(M.author_manifest,orderedAuthorParts,U);
 if(!same(A.record,T.author_input_record)||A.part_count!==23)throw Error("author input binding");
 const value={...T,author_input:A.value};
 const body=JSON.stringify(value,null,2)+"\n",record=id(body);
 if(!same(record,M.whole_input))throw Error("independent complete input identity");
 return{body,record,value,qualification:"DATA-only reconstruction of complete independent review input from unchanged23 authored parts; no source checker, Lean or native call."};
}
