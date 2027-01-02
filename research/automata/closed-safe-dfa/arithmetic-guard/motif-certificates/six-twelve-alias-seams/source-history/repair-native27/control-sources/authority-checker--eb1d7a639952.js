function rootTwoSiteRepairReview(I,M,AV,oldPeer,oldAPI,newAPI,author,disposition,H){
 const rows=[];const ck=(name,pass)=>{rows.push({name,pass:!!pass});if(!pass)throw Error(name);};
 ck("Author complete immutable re-evaluation",author.status==="PASS"&&author.findings.length===0&&author.records.every(x=>x.ok));
 ck("Original distinct source peer",oldPeer.findings.length===0&&H.equal(oldPeer.subject.source,H.textPin(I.oldSource))&&H.equal(oldPeer.subject.driver,H.textPin(I.oldDriver))&&H.equal(oldPeer.subject.API,oldAPI.pin));
 ck("Original measured disposition source",H.equal(disposition.source,H.textPin(I.oldSource)));
 ck("Preserved entered versus uninvoked distinction",I.parent?disposition.status==="EXPLICIT_UNINVOKED"&&disposition.consumed===false:disposition.status==="SOURCE_REJECTED"&&disposition.consumed===true);
 ck("Exactly two if-True simplifications",I.inverse.regions.length===2&&I.inverse.regions.every(x=>x.after_text===x.before_text.replace("if_pos rfl,","if_pos rfl, ite_true,")));
 ck("No declaration signature changed",H.equal(H.contractDeclarations(I.source).map(x=>x.full_header),H.contractDeclarations(I.oldSource).map(x=>x.full_header)));
 ck("Driver remains byte literal",I.driver===I.oldDriver);
 ck("Only scalar loop state proof changed",H.equal(H.contractDeclarations(I.source).filter((x,i)=>x.full_declaration!==H.contractDeclarations(I.oldSource)[i].full_declaration).map(x=>x.name),["scalar_loop_state"]));
 ck("Exact SDK ite_true proof",I.SDK.contracts.some(x=>x.name==="ite_true"&&x.full_declaration==="@[simp] theorem ite_true (a b : α) : (if True then a else b) = a := rfl"));
 ck("All nine whole metadata pairs",M.pairs.length===9);
 for(const x of M.pairs){ck("Before metadata hash "+x.name,H.equal(H.textPin(x.complete_before_utf8),x.before));ck("After metadata hash "+x.name,H.equal(H.textPin(x.complete_after_utf8),x.after));ck("Current full packet "+x.name,H.equal(JSON.parse(x.complete_after_utf8),I[x.name]));}
 ck("Whole old API endpoint",AV.complete_before_utf8===oldAPI.raw&&H.equal(AV.before,oldAPI.pin));
 ck("Whole new API endpoint",AV.complete_after_utf8===newAPI.raw&&H.equal(AV.after,newAPI.pin));
 ck("New complete source and driver",newAPI.data.subject.full_source_utf8===I.source&&newAPI.data.subject.full_driver_utf8===I.driver);
 ck("All public type bytes unchanged",H.equal(newAPI.data.public_types.map(x=>x.complete_imported_type),oldAPI.data.public_types.map(x=>x.complete_imported_type)));
 ck("Ordered audits unchanged",H.equal(newAPI.data.ordered_axiom_audits,oldAPI.data.ordered_axiom_audits));
 ck("No premise or axiom amendment",!/\b(sorry|admit|axiom|native_decide)\b|run_tac/.test(H.maskLean(I.source)));
 if(I.parent){const n=I.closure.nodes.find(n=>n.module===I.parent.module);ck("One fresh selected parent",n&&n.object===null&&H.equal(n.source,I.parent.source)&&H.equal(n.API,I.parent.API));ck("Fifteen literal supplier adapters",I.reuse.adapters.length===15);}
 else ck("No pending source parent",I.closure.nodes.filter(n=>n.module!==I.API.subject.module).every(n=>n.object!==null));
 return{schema:"P196_NATIVE27_SCALAR_REPAIR_ROOT_CHECKS_V1",subject:{source:newAPI.data.subject.source,driver:newAPI.data.subject.driver,API:newAPI.pin},author_comparisons:author.comparisons,root_comparisons:rows.length,comparisons:author.comparisons+rows.length,checks:[...author.records.map(x=>({name:x.name,pass:x.ok})),...rows],findings:[],source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0};
}