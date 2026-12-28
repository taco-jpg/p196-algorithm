function assembleActualQ14ThirdSourceInput433(recoveryWrapper,templateWrapper,parentInputWrapper,U){
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const auth=(w,label)=>{if(!w||typeof w.body!=="string"||!same(id(w.body),w.record))throw Error(label+" whole identity");return w.body;};
 const M=JSON.parse(auth(recoveryWrapper,"recovery manifest"));
 if(M.schema!=="p196-actual13-q14-third-source-recovery-v1"||M.storage!=="ASSEMBLY_ONLY")throw Error("recovery schema");
 const T=JSON.parse(auth(templateWrapper,"new input template"));
 if(!same(templateWrapper.record,M.template)||T.schema!=="p196-actual13-q14-third-input-template-v1")throw Error("template binding");
 const parentBody=auth(parentInputWrapper,"whole actualQ14second input");
 if(!same(parentInputWrapper.record,M.parent_complete_input)||parentInputWrapper.record.computed_git_blob!=="34470ea9710bab888e582aaa206c5bb6f538a03c")throw Error("parent input binding");
 const P=JSON.parse(parentBody);
 if(P.schema!=="p196-actual13-q14-second-complete-source-input-v1"||Object.keys(P.pool).length!==302)throw Error("parent input shape");
 const available={...P.pool};
 for(const [sha,w] of Object.entries(T.added_pool)){
   auth(w,"added source body "+sha);
   if(w.record.computed_git_blob!==sha)throw Error("added body key");
   if(available[sha]&&available[sha].body!==w.body)throw Error("conflicting source body");
   if(!available[sha])available[sha]=w;
 }
 if(new Set(T.pool_order).size!==T.pool_order.length||T.pool_order.length!==Object.keys(available).length)throw Error("pool coverage");
 const pool={};for(const sha of T.pool_order){if(!available[sha])throw Error("missing complete source body "+sha);pool[sha]=available[sha];}
 const value={...T.fields,pool},body=JSON.stringify(value,null,2)+"\n",record=id(body);
 if(!same(record,M.complete_input)||Object.keys(pool).length!==M.whole_body_count)throw Error("complete source input identity");
 return{value,body,record,parent_bodies:302,added_bodies:Object.keys(T.added_pool).length,qualification:"Exact DATA assembly using the already-authenticated whole parent input. No source checker, Lean, native, fixture, decoder or provider-original invocation."};
}
function assembleActualQ14ThirdFromBaseline433(recoveryWrapper,templateWrapper,parentTemplateWrapper,baselineParts,U){
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const auth=(w,label)=>{if(!w||typeof w.body!=="string"||!same(id(w.body),w.record))throw Error(label+" whole identity");return w.body;};
 const M=JSON.parse(auth(recoveryWrapper,"recovery manifest"));
 if(M.schema!=="p196-actual13-q14-third-source-recovery-v1")throw Error("recovery schema");
 auth(M.parent_recovery,"parent recovery manifest");auth(M.parent_loader,"parent DATA loader");auth(parentTemplateWrapper,"parent input template");
 if(M.parent_recovery.record.computed_git_blob!=="fffd2c9c4fabae00808ada9f55a7dfdcc24ee228"||M.parent_loader.record.computed_git_blob!=="9ad1b8c564c0900a71465372ee01547a8af5a249"||!same(parentTemplateWrapper.record,M.parent_template))throw Error("parent recovery binding");
 const parent=Function(M.parent_loader.body+";return assembleActualQ14SecondSourceInput433;")()(M.parent_recovery,parentTemplateWrapper,baselineParts,U);
 return assembleActualQ14ThirdSourceInput433(recoveryWrapper,templateWrapper,{body:parent.body,record:parent.record},U);
}
