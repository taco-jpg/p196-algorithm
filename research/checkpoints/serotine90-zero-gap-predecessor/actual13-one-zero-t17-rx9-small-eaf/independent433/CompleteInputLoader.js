function assembleActualRX9EAFIndependentInput433(templateWrapper,authorInputWrapper,U){
 const expectedTemplate={bytes:266948,computed_git_blob:"0158aee278586e45d1069423138690bfd0dbf9f8",sha256:"543164a912463a64163c5c4bc8cc04546cb70ab0924981ab962d20d39be2a1eb"};
 const expectedAuthor={bytes:10157242,computed_git_blob:"ec886f21cc68496d159e2b86351f2e5e185d0474",sha256:"643b0e7da032b03e1df4906a663713a7a5220258db9402b38a9874efa365c49b"};
 const eq=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 for(const [w,e] of [[templateWrapper,expectedTemplate],[authorInputWrapper,expectedAuthor]]){
  if(typeof w.body!=="string"||!eq(w.record,e)||!eq(U.rawIdentity(U.utf8Encode(w.body,33554432)),e))throw Error("complete input recovery identity mismatch");
 }
 const t=JSON.parse(templateWrapper.body),a=JSON.parse(authorInputWrapper.body);
 if(t.schema!=="p196-currentgaps433-actual-rx9-eaf-independent-input-template-v1"||!eq(t.complete_author_input,expectedAuthor)||a.whole_body_count!==197)throw Error("complete input recovery shape");
 const value={...t.payload,author_input:a},body=JSON.stringify(value,null,2)+"\n";
 return {body,record:U.rawIdentity(U.utf8Encode(body,33554432)),value,qualification:"ASSEMBLY_ONLY_COMPLETE_BYTES_AUTHENTICATED; no source comparison, Lean, native, or fixture invocation"};
}
