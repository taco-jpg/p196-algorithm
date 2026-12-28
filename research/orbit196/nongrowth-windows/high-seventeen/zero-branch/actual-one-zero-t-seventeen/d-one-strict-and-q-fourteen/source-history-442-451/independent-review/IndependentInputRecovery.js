function assembleActualD1Q14IndependentInput437(manifestWrapper,templateWrapper,parts,U){
 const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const auth=w=>{if(!w||typeof w.body!=="string"||!same(identity(w.body),w.record))throw Error("whole wrapper identity");return w;};
 auth(manifestWrapper);auth(templateWrapper);
 const M=JSON.parse(manifestWrapper.body),T=JSON.parse(templateWrapper.body);
 if(M.schema!=="p196-r179-zero-gap437-actual13-d1-q14-independent-recovery-v1"||!same(templateWrapper.record,M.template)||templateWrapper.record.computed_git_blob!=="8b94d6820bc76cc09bd30e8af09fc19360cf11e7")throw Error("recovery template");
 if(T.schema!=="p196-r179-zero-gap437-actual13-d1-q14-independent-input-v1"||T.author_input!==null)throw Error("template shape");
 const sourceManifest=auth(T.whole.author_manifest),sourceLoader=auth(T.whole.author_loader),utility=auth(T.tools.utility);
 if(sourceManifest.record.computed_git_blob!=="e04d800c8e573c6c7b26dea039ff8b9e7a54f21d"||sourceLoader.record.computed_git_blob!=="b28ac057b46ac3536b6640e69fd9c591a4dad3e4"||utility.record.computed_git_blob!=="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa")throw Error("fixed DATA helpers");
 if(!same(sourceManifest.record,M.author_manifest)||!same(sourceLoader.record,M.author_loader)||parts.length!==18)throw Error("recovery roles");
 const assemble=Function(sourceLoader.body+";return assembleActualD1Q14SourceInput433;")();
 const A=assemble(sourceManifest,parts,U);
 if(A.record.computed_git_blob!=="6990ba718241cc8ed038c9999fd89e20962686e0"||!same(A.record,M.author_input))throw Error("author complete input");
 T.author_input={body:A.body,record:A.record};
 const body=JSON.stringify(T,null,2)+"\n",record=identity(body);
 if(!same(record,M.whole_record)||record.computed_git_blob!=="8a8938f97cb9879920148928d1b8319b6eab1b25")throw Error("independent complete input");
 return {body,record,value:T,part_count:18,assembly_only:true,qualification:"DATA-only recovery of complete independent source input; no source checker, Lean, native, original or decoder invocation."};
}
