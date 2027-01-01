function verify(d,textPin){
 const checks=[],failures=[];const add=(id,ok,detail=null)=>{const r={id,ok:!!ok};if(!ok){r.detail=detail;failures.push(r);}checks.push(r);};
 const same=(a,b)=>a?.git_blob===b?.git_blob&&a?.bytes===b?.bytes&&a?.sha256===b?.sha256;
 const imports=s=>[...s.matchAll(/^import[ \t]+([^\n\r]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 for(const [k,w] of Object.entries(d))add("document."+k+".identity",same(textPin(w.raw),w.pin));
 const S=d.source.raw,D=d.driver.raw,decl=JSON.parse(d.declarations.raw),T=JSON.parse(d.types.raw),C=JSON.parse(d.contracts.raw),SDK=JSON.parse(d.sdk.raw),G=JSON.parse(d.closure.raw),A=JSON.parse(d.addition.raw),P=JSON.parse(d.providers.raw),peer=JSON.parse(d.parent_peer.raw);
 const clean=S.replace(/\/-[\s\S]*?-\//g," ").replace(/--[^\n]*/g," ");
 add("source.no_unproved_tokens",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(clean));
 add("source.only_pending_public_parent_import",JSON.stringify(imports(S))===JSON.stringify(["P196.OriginalMotifPotentialLoss"]));
 add("driver.only_own_import",JSON.stringify(imports(D))===JSON.stringify(["P196.OriginalMotifOuterLoss"]));
 add("source.declaration_count",decl.declarations.length===13);
 add("source.private_count",decl.declarations.filter(x=>x.private).length===5);
 add("types.complete_count",T.types.length===8);
 const ordered=decl.declarations.filter(x=>!x.private).map(x=>x.qualified_name);
 const audit=s=>[...s.matchAll(/^#print axioms (\S+)[ \t]*$/gm)].map(x=>x[1]);
 add("source.audit_order",JSON.stringify(audit(S))===JSON.stringify(ordered));
 add("driver.audit_order",JSON.stringify(audit(D))===JSON.stringify(ordered));
 add("types.audit_names",JSON.stringify(T.ordered_axiom_audits)===JSON.stringify(ordered));
 for(const r of decl.declarations){const k="declaration."+r.name;add(k+".owner",same(r.source,d.source.pin));add(k+".whole_extent",S.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);add(k+".header",r.full_declaration.startsWith(r.full_header));add(k+".header_identity",same(textPin(r.full_header),r.header_identity));add(k+".declaration_identity",same(textPin(r.full_declaration),r.declaration_identity));}
 for(const r of T.types){const k="type."+r.name,x=decl.declarations.find(a=>a.name===r.name);add(k+".source_owner",same(r.source,d.source.pin));add(k+".driver_owner",same(r.driver,d.driver.pin));add(k+".header",r.full_header===x?.full_header);add(k+".whole_source_declaration",r.full_declaration===x?.full_declaration);add(k+".source_extent",r.source_declaration_start_utf16===x?.source_start_utf16&&r.source_declaration_end_utf16===x?.source_end_utf16);add(k+".whole_driver_extent",D.slice(r.driver_start_utf16,r.driver_end_utf16)===r.full_imported_example);add(k+".forall",r.full_imported_example.startsWith("example : ∀ "));add(k+".exact_endpoint",r.full_imported_example.endsWith("@"+r.qualified_name));add(k+".example_identity",same(textPin(r.full_imported_example),r.example_identity));}
 const whole=new Map(C.whole_suppliers.map(w=>[w.source.git_blob,w]));
 for(const w of C.whole_suppliers)add("supplier."+w.module+".whole_identity",same(textPin(w.full_source_utf8),w.source));
 for(const r of C.contracts){const k="contract."+r.qualified_name,w=whole.get(r.source.git_blob);add(k+".whole_source",!!w);add(k+".exact_extent",!!w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);add(k+".header",r.full_declaration.startsWith(r.full_header));add(k+".header_identity",same(textPin(r.full_header),r.header_identity));add(k+".declaration_identity",same(textPin(r.full_declaration),r.declaration_identity));}
 const std=new Map(SDK.whole_sources.map(w=>[w.source.git_blob,w]));
 for(const w of SDK.whole_sources)add("SDK.whole."+w.module,same(textPin(w.full_source_utf8),w.source));
 for(const r of SDK.contracts){const k="SDK."+r.qualified_name,w=std.get(r.source.git_blob);add(k+".extent",!!w&&w.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);add(k+".header",r.full_declaration.startsWith(r.full_header));add(k+".identity",same(textPin(r.full_declaration),r.declaration_identity));}
 const byName=new Map(G.nodes.map(n=>[n.module,n])),position=new Map(G.topological_order.map((m,i)=>[m,i]));let qualified=0,pending=0;
 add("closure.module_count",G.nodes.length===30);add("closure.unique_names",byName.size===30);add("closure.root",G.root==="P196.OriginalMotifOuterLoss");add("closure.no_UpperClock",!G.nodes.some(n=>/UpperClock/.test(n.module)));
 for(const n of G.nodes){const k="closure."+n.module;add(k+".source_identity",same(textPin(n.full_source_utf8),n.source));add(k+".imports",JSON.stringify(imports(n.full_source_utf8))===JSON.stringify(n.imports));if(n.module===G.root){add(k+".own_uncompiled",n.object===null&&n.status==="OWN_SOURCE_ONLY_NATIVE_UNINVOKED");continue;}if(n.module==="P196.OriginalMotifPotentialLoss"){pending++;add(k+".pending_exact_source",same(n.source,d.parent_source.pin));add(k+".pending_API",same(n.API,d.parent_API.pin));add(k+".pending_peer",same(n.peer,d.parent_peer.pin));add(k+".no_object",n.object===null);continue;}qualified++;const p=n.qualification?.path;const row=p?.[0]==="providers"?P.providers[p[1]]:undefined;add(k+".current_authority",same(n.qualification?.document,d.providers.pin));add(k+".actual_source",!!row&&same(row.source,n.source));add(k+".actual_object",!!row&&same(row.object,n.object));}
 add("closure.qualified28",qualified===28);add("closure.pending1",pending===1);
 for(const e of G.edges){add("edge."+e.from+"->"+e.to+".literal",byName.get(e.from)?.imports.includes(e.to));add("edge."+e.from+"->"+e.to+".ordered",position.get(e.to)<position.get(e.from));}
 add("parent.peer_findings",Array.isArray(peer.findings)&&peer.findings.length===0);
 add("parent.peer_source",same(peer.subject?.source,d.parent_source.pin));
 add("parent.peer_driver",same(peer.subject?.driver,d.parent_driver.pin));
 add("parent.peer_API",same(peer.subject?.API,d.parent_API.pin));
 for(const [i,r] of A.files.entries()){const own=i===0?d.source:d.driver;add("addition."+i+".after",r.after===own.raw&&same(r.after_identity,own.pin));add("addition."+i+".before",r.before==="");add("addition."+i+".inverse",r.inverse.before===own.raw&&r.inverse.after==="");add("addition."+i+".forward",r.forward.before===""&&r.forward.after===own.raw);}
 const B=JSON.parse(d.boundary.raw);const potential=n=>n===1?4:n===2?3:n>=3&&n<=5?2:n>=6&&n<=10?1:0;
 for(const r of B.sharp_original_numeric_examples){const key="boundary."+r.input;const digits=String(r.input).split("").map(Number),next=String(r.next).split("").map(Number);const rev=Number([...digits].reverse().join(""));const oldOuter=digits[0]+digits.at(-1),newOuter=next[0]+next.at(-1),loss=potential(oldOuter)+4*next.length-(potential(newOuter)+1+4*digits.length);add(key+".original_reverse_add",rev===r.reversed&&r.input+rev===r.next);add(key+".actual_width",digits.length===r.oldWidth&&next.length===r.nextWidth);add(key+".actual_outer",oldOuter===r.oldOuter&&newOuter===r.nextOuter);add(key+".loss",loss===r.loss);}
 add("composition.strict_endpoint",S.includes("apply motif_period_strict_of_step_loss C i t ht hphase x hx j hj"));
 add("composition.tight_endpoint",S.includes("have htight := motif_upper_equality_steps_tight C i t ht hphase x hx hequality j hj"));
 add("composition.no_new_telescope",!/\binduction\b/.test(clean));
 return{schema:"P196_ORIGINAL_MOTIF_OUTER_LOSS_STATIC_CHECKS_V1",status:failures.length?"FINDINGS":"PASS",scope:"Pure text/identity/extent/current-qualification checks and four explicit boundary computations; not Lean or kernel execution.",comparisons:checks.length,findings:failures,checks,execution:{native:0,source:0,driver:0,original_endpoints:0,refs:0}};
}
