
function checkZeroEntryNative16Repair(I,H,P,T){
 const checks=[],C=(name,ok)=>checks.push({name,pass:!!ok}),eq=H.equal,old=I.before_source,cur=I.source,inv=I.inverse;
 C("old source pin",eq(H.textPin(old),inv.before));C("current source pin",eq(H.textPin(cur),inv.after));C("whole before and after",inv.before_utf8===old&&inv.after_utf8===cur);
 let f=old;for(const [i,e] of inv.ordered_edits.entries()){C("region before "+i,f.slice(e.at_utf16,e.at_utf16+e.before.length)===e.before);C("only explicit unfold "+i,e.after===e.before.replace("(by decide)","(by\n      unfold Agent107.FoldedDFA.DFA.accepts\n      decide)"));f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}
 C("two regions",inv.ordered_edits.length===2);C("whole forward",f===cur);
 let b=cur;for(const e of [...inv.ordered_edits].reverse())b=b.slice(0,e.at_utf16)+e.before+b.slice(e.at_utf16+e.after.length);C("whole inverse",b===old);
 const bd=P.contractDeclarations(old),ad=P.contractDeclarations(cur);C("nine declarations",bd.length===9&&ad.length===9);
 for(let k=0;k<ad.length;k++){C("literal header "+k,bd[k].full_header===ad[k].full_header);if(ad[k].private)C("literal private declaration "+k,bd[k].full_declaration===ad[k].full_declaration);const d=I.declarations.declarations[k];C("current complete declaration "+k,d.full_declaration===ad[k].full_declaration&&cur.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);C("current declaration owner "+k,eq(d.source,inv.after)&&eq(d.header_identity,H.textPin(d.full_header))&&eq(d.declaration_identity,H.textPin(d.full_declaration)));}
 C("driver remains literal",eq(H.textPin(I.driver),inv.driver)&&I.driver===I.old_types.whole_driver_utf8);
 C("one public type literal",I.types.types.length===1&&I.types.types[0].full_source_header===I.old_types.types[0].full_source_header&&I.types.types[0].full_public_type===I.old_types.types[0].full_public_type&&I.types.types[0].full_imported_example===I.old_types.types[0].full_imported_example);
 C("full type exact header",I.types.types[0].full_public_type===T.typeFromHeader(ad.find(x=>!x.private).full_header));
 const audits=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);C("one ordered audit literal",eq(audits(cur),audits(old))&&eq(audits(cur),audits(I.driver)));
 C("diagnostic pin",eq(H.textPin(I.stdout),inv.compiler_evidence));C("two original Decidable failures",(I.stdout.match(/failed to synthesize/g)||[]).length===2&&I.stdout.includes("zeroInput.word 0")&&I.stdout.includes("zeroOutput.word 0")&&I.stdout.includes("sorryAx"));
 C("exact original acceptance definition",I.accepts.full_declaration==="def accepts {N : Nat} (M : DFA N) (w : Word) : Prop :=\n  M.final (M.run M.start w.pairs) w.center = true");
 C("40 original contracts retained",eq(I.contracts.contracts,I.old_contracts.contracts)&&I.contracts.contracts.length===40);
 for(let j=0;j<I.contracts.contracts.length;j++)C("literal supplier contract "+j,eq(I.contracts.contracts[j],I.old_contracts.contracts[j]));
 C("all whole supplier sources retained",eq(I.contracts.whole_suppliers,I.old_contracts.whole_suppliers));
 C("six SDK contracts retained",I.standard.contracts.length===6);
 C("current140 authority",I.providers.providers.length===140&&I.context.count===1048);
 C("16-node closure",I.closure.nodes.length===16&&I.closure.nodes.filter(n=>n.object).length===14);
 for(const n of I.closure.nodes){C("whole source "+n.module,eq(H.textPin(n.full_source_utf8),n.source));const previous=I.old_closure.nodes.find(x=>x.module===n.module);if(n.module!=="P196.OriginalMotifZeroDefectEntry")C("literal imported source/object "+n.module,eq(n.source,previous.source)&&eq(n.object,previous.object));if(n.object){const row=I.providers.providers[n.qualification.path[1]];C("current full provider row "+n.module,eq(row,n.qualification.complete_original_scope)&&eq(row.source,n.source)&&eq(row.object,n.object));}else C("no pending-source consumption "+n.module,!I.context.excluded_source_ids.includes(n.source.git_blob));}
 C("whole addition source",I.addition.documents[0].after.utf8===cur&&eq(I.addition.documents[0].after.pin,inv.after));C("whole addition driver",I.addition.documents[1].after.utf8===I.driver);
 C("no forbidden token",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(cur+"\n"+I.driver));
 return{schema:"P196_ZERO_ENTRY_NATIVE16_REPAIR_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS":"FINDING",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,retained_prior_complete_review:I.prior_peer,execution:{native:0,compiler:0,original_endpoint_requests:0},limits:"Narrow static repair and exact metadata review. No successful elaboration or kernel result is inferred."};
}