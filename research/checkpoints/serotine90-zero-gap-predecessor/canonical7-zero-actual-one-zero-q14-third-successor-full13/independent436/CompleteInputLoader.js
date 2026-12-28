function assembleActualQ14ThirdIndependentInput436(manifestWrapper,templateWrapper,authorInputWrapper,U){
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432)),same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const auth=(w,name)=>{if(!w||typeof w.body!=="string"||!same(id(w.body),w.record))throw Error(name+" identity");return w.body;};
 const M=JSON.parse(auth(manifestWrapper,"peer recovery")),T=JSON.parse(auth(templateWrapper,"peer template"));
 if(M.schema!=="p196-actual13-q14-third-independent436-recovery-v1"||T.schema!=="p196-actual13-q14-third-independent436-input-template-v1"||!same(templateWrapper.record,M.template))throw Error("peer recovery shape");
 const A=JSON.parse(auth(authorInputWrapper,"whole author input"));
 if(!same(authorInputWrapper.record,M.author_input)||A.schema!=="p196-actual13-q14-third-complete-source-input-v1"||Object.keys(A.pool).length!==341)throw Error("author input join");
 const value={...T.fields,author_input:A},body=JSON.stringify(value,null,2)+"\n",record=id(body);
 if(!same(record,M.complete_input))throw Error("complete peer input identity");
 return{value,body,record,qualification:"DATA assembly only. No source checker, Lean/native, fixture, decoder or provider-original invocation."};
}
function assembleActualQ14ThirdIndependentFromParent436(manifestWrapper,templateWrapper,authorTemplateWrapper,parentInputWrapper,U){
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432)),same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 if(!same(id(manifestWrapper.body),manifestWrapper.record))throw Error("peer manifest identity");
 const M=JSON.parse(manifestWrapper.body);
 if(!same(id(M.author_recovery.body),M.author_recovery.record)||!same(id(M.author_loader.body),M.author_loader.record)||M.author_loader.record.computed_git_blob!=="4d013ac158dbfcc355a8fbbe47201da7132f98f2")throw Error("author DATA recovery join");
 const A=Function(M.author_loader.body+";return assembleActualQ14ThirdSourceInput433;")()(M.author_recovery,authorTemplateWrapper,parentInputWrapper,U);
 return assembleActualQ14ThirdIndependentInput436(manifestWrapper,templateWrapper,{body:A.body,record:A.record},U);
}
function assembleActualQ14ThirdIndependentFromBaseline436(manifestWrapper,templateWrapper,authorTemplateWrapper,parentTemplateWrapper,baselineParts,U){
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432)),same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 if(!same(id(manifestWrapper.body),manifestWrapper.record))throw Error("peer manifest identity");
 const M=JSON.parse(manifestWrapper.body);
 if(!same(id(M.author_recovery.body),M.author_recovery.record)||!same(id(M.author_loader.body),M.author_loader.record)||M.author_loader.record.computed_git_blob!=="4d013ac158dbfcc355a8fbbe47201da7132f98f2")throw Error("author DATA recovery join");
 const A=Function(M.author_loader.body+";return assembleActualQ14ThirdFromBaseline433;")()(M.author_recovery,authorTemplateWrapper,parentTemplateWrapper,baselineParts,U);
 return assembleActualQ14ThirdIndependentInput436(manifestWrapper,templateWrapper,{body:A.body,record:A.record},U);
}
