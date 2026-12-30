function assembleActualQ14SecondSourceInput433(recoveryWrapper,templateWrapper,baselineParts,U){
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const authenticate=(w,label)=>{if(!w||typeof w.body!=="string"||!same(id(w.body),w.record))throw Error(label+" whole identity");return w.body;};
 const M=JSON.parse(authenticate(recoveryWrapper,"recovery manifest"));
 if(M.schema!=="p196-actual13-q14-second-source-recovery-v1"||M.storage!=="ASSEMBLY_ONLY")throw Error("recovery schema");
 const T=JSON.parse(authenticate(templateWrapper,"new input template"));
 if(!same(templateWrapper.record,M.template)||T.schema!=="p196-actual13-q14-second-input-template-v1")throw Error("template binding");
 const baselineManifestBody=authenticate(M.baseline_manifest,"baseline manifest");
 const baselineLoaderBody=authenticate(M.baseline_loader,"baseline DATA loader");
 if(M.baseline_manifest.record.computed_git_blob!=="e04d800c8e573c6c7b26dea039ff8b9e7a54f21d"||M.baseline_loader.record.computed_git_blob!=="b28ac057b46ac3536b6640e69fd9c591a4dad3e4")throw Error("baseline recovery identities");
 const base=Function(baselineLoaderBody+";return assembleActualD1Q14SourceInput433;")()(M.baseline_manifest,baselineParts,U);
 if(!same(base.record,M.baseline_whole)||base.record.computed_git_blob!=="6990ba718241cc8ed038c9999fd89e20962686e0")throw Error("baseline whole input binding");
 const available={...base.value.pool};
 for(const [sha,w] of Object.entries(T.added_pool)){
   authenticate(w,"added source body "+sha);
   if(w.record.computed_git_blob!==sha)throw Error("added body key");
   if(available[sha]&&available[sha].body!==w.body)throw Error("conflicting source body");
   if(!available[sha])available[sha]=w;
 }
 if(new Set(T.pool_order).size!==T.pool_order.length||T.pool_order.length!==Object.keys(available).length)throw Error("pool coverage");
 const pool={};
 for(const sha of T.pool_order){if(!available[sha])throw Error("missing complete source body "+sha);pool[sha]=available[sha];}
 const value={...T.fields,pool},body=JSON.stringify(value,null,2)+"\n",record=id(body);
 if(!same(record,M.complete_input)||Object.keys(pool).length!==M.whole_body_count)throw Error("complete source input identity");
 return{value,body,record,baseline_parts:baselineParts.length,added_bodies:Object.keys(T.added_pool).length,
 qualification:"Exact DATA reassembly from the18 unchanged authored-input parts plus a complete new template. No source checker, Lean, native reader, fixture or provider original is invoked."};
}
