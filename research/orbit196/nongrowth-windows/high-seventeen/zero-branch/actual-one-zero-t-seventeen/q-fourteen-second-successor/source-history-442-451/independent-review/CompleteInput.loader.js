function assembleActualQ14SecondPeer436(recoveryWrapper,peerTemplateWrapper,authorRecoveryWrapper,authorTemplateWrapper,baselineParts,U){
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 function read(w,label){if(!w||typeof w.body!=="string"||!same(id(w.body),w.record))throw Error(label+" identity");return JSON.parse(w.body);}
 const M=read(recoveryWrapper,"peer recovery"),T=read(peerTemplateWrapper,"peer template");
 if(M.schema!=="p196-436-q14second-peer-input-recovery-v1"||T.schema!=="p196-436-q14second-independent-template-v1"||!same(peerTemplateWrapper.record,M.peer_template))throw Error("peer recovery shape");
 if(!same(authorRecoveryWrapper.record,M.author_recovery)||!same(authorTemplateWrapper.record,M.author_template))throw Error("author recovery bindings");
 if(!same(id(M.author_loader.body),M.author_loader.record))throw Error("author DATA loader identity");
 const author=Function(M.author_loader.body+";return assembleActualQ14SecondSourceInput433;")()(authorRecoveryWrapper,authorTemplateWrapper,baselineParts,U);
 if(!same(author.record,T.author_input_record)||!same(author.record,M.author_input))throw Error("exact original author input");
 const value={...T.fields,author_input:{body:author.body,record:author.record}},body=JSON.stringify(value,null,2)+"\n",record=id(body);
 if(!same(record,M.complete_input))throw Error("complete independent input");
 return{body,record,value,qualification:"Exact DATA recovery only; no source checker, Lean, native, actual reader, decoder, fixture or provider-original action."};
}
