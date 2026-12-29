"use strict";
function canonical(x){if(Array.isArray(x))return"["+x.map(canonical).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";return JSON.stringify(x);}
function declarations(s){const starts=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_']+)/gm)];return Object.fromEntries(starts.map((m,i)=>{let end=starts[i+1]?.index??s.length;const close=s.indexOf("\nend ",m.index);if(close>=0&&close<end)end=close;return[m[3],{name:m[3],kind:m[2],private:!!m[1],start:m.index,name_end:m.index+m[0].length,text:s.slice(m.index,end).trimEnd()}];}));}
function explicitArguments(raw){let i=0,out=[];while(i<raw.length){while(/\s/.test(raw[i]||"")&&i<raw.length)i++;if(raw[i]!=="(")break;let depth=1,j=i+1;for(;j<raw.length&&depth;j++){if(raw[j]==="(")depth++;if(raw[j]===")")depth--;}if(depth)throw Error("Unbalanced binder");const group=raw.slice(i+1,j-1),head=group.slice(0,group.indexOf(":")).trim();out.push(...head.split(/\s+/));i=j;}return out;}
function checkSource(I,H){
 const rows=[],C=(id,pass)=>rows.push({id,pass:pass===true}),eq=(a,b)=>canonical(a)===canonical(b),J=JSON.parse;
 const pin=(s,p)=>typeof s==="string"&&p&&eq(H(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const hex=(s,n)=>typeof s==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(s);
 const cfg=I.identity,R=I.refs,S=R["core:sources/NineThreeTwoEvenFourthReturnFrontier.lean.txt"],T=R["core:sources/ImportedAudit.lean.txt"];
 const A=J(R["binding:API_BINDINGS.json"]),B=J(R["binding:ACTUAL_SOURCE_BINDING.json"]),D=J(R["core:DEPENDENCY_BINDINGS.json"]),P=J(R["core:PROVENANCE.json"]),M=J(I.manifest);
 const meta=Object.fromEntries(Object.entries(I.metadata).filter(([k,v])=>typeof v==="string").map(([k,v])=>[k,J(v)]));
 C("identity/core",meta.core.sha===cfg.core&&meta.core.tree.sha===cfg.source_tree&&eq(meta.core.parents.map(p=>p.sha),[B.source_parent]));
 for(const[k,parent]of[["binding",cfg.core],["author",cfg.binding],["final",cfg.author]])C("identity/"+k,meta[k].sha===cfg[k]&&eq(meta[k].parents.map(p=>p.sha),[parent]));
 C("identity/final-tree",meta.final.tree.sha===cfg.final_tree);
 C("identity/source-subtree",meta.source_tree.sha===B.source_subtree&&meta.source_tree.truncated===false);
 C("identity/final-subtree",meta.final_tree.sha===cfg.final_subtree&&meta.final_tree.truncated===false);
 for(const[name,chain]of Object.entries(I.metadata.chains)){let tr=name==="source"?cfg.source_tree:cfg.final_tree;for(const[x,e]of chain.entries()){const raw=J(I.metadata.path_trees[tr]),leaf=raw.tree.find(p=>p.path===cfg.prefix.split("/")[x]);C("paths/"+name+"/"+x,raw.sha===tr&&e.parent_tree===tr&&e.sha===leaf?.sha&&leaf.mode==="040000"&&leaf.type==="tree");tr=e.sha;}C("paths/"+name+"/terminal",tr===(name==="source"?B.source_subtree:cfg.final_subtree));}
 C("references/count",M.references.length===27&&Object.keys(R).length===27);
 for(const r of M.references)C("references/"+r.id,pin(R[r.id],r)&&r.complete===true&&hex(r.ref,40));
 for(const r of M.references.filter(r=>r.id.startsWith("core:"))){const path=r.id.slice(5),leaf=meta.source_tree.tree.find(p=>p.path===path),h=H(R[r.id]);C("files/source/"+path,leaf?.sha===h.git_blob&&leaf.size===h.bytes&&leaf.mode==="100644");}
 C("files/source-count",meta.source_tree.tree.filter(e=>e.type==="blob").length===9);
 for(const[path,text]of[["sources/NineThreeTwoEvenFourthReturnFrontier.lean.txt",S],["sources/ImportedAudit.lean.txt",T],["API_BINDINGS.json",R["binding:API_BINDINGS.json"]],["ACTUAL_SOURCE_BINDING.json",R["binding:ACTUAL_SOURCE_BINDING.json"]]]){const leaf=meta.final_tree.tree.find(p=>p.path===path),h=H(text);C("files/final/"+path,leaf?.sha===h.git_blob&&leaf.size===h.bytes);}
 C("api/source-origin",A.source_origin===cfg.core&&A.source_origin_commit===cfg.core&&A.source.commit===cfg.core&&A.source.path===cfg.prefix+"/sources/NineThreeTwoEvenFourthReturnFrontier.lean.txt"&&pin(S,A.source));
 C("api/audit-origin",A.audit_origin===cfg.core&&A.audit_origin_commit===cfg.core&&A.audit.commit===cfg.core&&A.audit.path===cfg.prefix+"/sources/ImportedAudit.lean.txt"&&pin(T,A.audit));
 C("api/numeric-counts",A.explicit_imported_types===2&&A.full_type_count===2&&A.endpoints.length===2&&A.native_acceptance===false);
 C("binding/source",B.source_origin===cfg.core&&B.audit_origin===cfg.core&&pin(S,B.source)&&pin(T,B.audit));
 C("binding/identity",B.module===cfg.module&&B.source_tree===cfg.source_tree&&B.native_acceptance===false&&B.fixed_next_eight_changed===false);
 const blocks=declarations(S),pub=Object.values(blocks).filter(b=>!b.private),auditStarts=[...T.matchAll(/^example\b/gm)];
 C("source/25-declarations",Object.keys(blocks).length===25&&P.whole_declarations===25);
 C("source/two-public-endpoints",eq(pub.map(b=>cfg.module+"."+b.name),A.endpoints)&&auditStarts.length===2);
 for(const field of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"]){C("api/complete/"+field,eq(Object.keys(A[field]).sort(),[...A.endpoints].sort()));C("binding/map/"+field,eq(B[field],A[field]));}
 const expectedSizes=[1487,2203],expectedArgs=["k","W","d","b","hcanon","hW","hb","h0","h1","h2","h3"];
 for(const[i,ep]of A.endpoints.entries()){const b=blocks[ep.split(".").at(-1)],raw=S.slice(b.name_end,S.indexOf(":=",b.name_end));const ax=auditStarts[i].index+7,araw=T.slice(ax,T.indexOf(":=",ax));const bodyEnd=auditStarts[i+1]?.index??T.indexOf("#print",ax);const body=T.slice(T.indexOf(":=",ax),bodyEnd),m=body.match(/\bexact\s+([A-Za-z0-9_.]+)\s+([^\n]+)/);
 C("api/"+i+"/public",A.full_public_types[ep]===raw.trim());
 C("api/"+i+"/expanded",A.full_expanded_types[ep]===raw.trim());
 C("api/"+i+"/raw",A.raw_public_types[ep]===raw);
 C("api/"+i+"/raw-expanded",A.raw_expanded_types[ep]===raw);
 C("api/"+i+"/pin",pin(raw,A.raw_type_pins[ep])&&H(raw).bytes===expectedSizes[i]);
 C("api/"+i+"/full-audit",araw===raw);
 C("api/"+i+"/call-name",m?.[1]===ep&&A.calls[ep].name===ep);
 C("api/"+i+"/call-arguments",m&&eq(m[2].trim().split(/\s+/),expectedArgs)&&eq(A.calls[ep].args,expectedArgs));
 C("api/"+i+"/binder-order",eq(explicitArguments(raw),expectedArgs)&&eq(A.argument_order[ep],expectedArgs)&&A.explicit_argument_counts[ep]===11);
 }
 const sourcePrints=[...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),auditPrints=[...T.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 C("api/source-prints",eq(sourcePrints,A.endpoints));C("api/audit-prints",eq(auditPrints,A.endpoints));
 const imports=[...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 C("imports/exact",eq(imports,["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.TwoFiveThirdUpperBound"])&&eq(imports,D.direct_imports.map(x=>x.module)));
 C("imports/audit",T.startsWith("import "+cfg.module+"\n"));
 C("source/no-unproved-command",!/^\s*(?:axiom|opaque|unsafe)\b|:=\s*(?:sorry|admit)\b|\bby_contra\b/m.test(S));
 C("source/settings",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"));
 const accepted=declarations(R["accepted-donor-source"]),reviewed=declarations(R["reviewed-donor-source"]);
 C("donors/fifteen",P.literal_helpers.length===15&&P.literal_helpers.filter(x=>x.donor_role==="accepted-helper-donor").length===12&&P.literal_helpers.filter(x=>x.donor_role==="reviewed-nine-three-donor").length===3);
 for(const x of P.literal_helpers){const donor=x.donor_role==="accepted-helper-donor"?accepted:reviewed;C("donors/"+x.name+"/current-pin",pin(blocks[x.name].text,x.pin));C("donors/"+x.name+"/literal",blocks[x.name].text===donor[x.name]?.text&&x.literal===true);}
 C("new/five-scalars",P.new_scalar_lemmas.length===5&&P.new_profiles===3&&P.new_public_theorems===2);
 for(const x of P.new_scalar_lemmas){C("new/"+x.name+"/pin",pin(blocks[x.name].text,x));C("new/"+x.name+"/explicit-parameters",blocks[x.name].private&&!/\blet\s+/.test(blocks[x.name].text));}
 C("compatibility/no-let-rfl",Object.values(blocks).every(b=>!(/\blet\s+/.test(b.text)&&/rcases[^\n]+with rfl/.test(b.text))));
 C("compatibility/zero-zero-arity",[...S.matchAll(/:= ng_zero_zero([^\n]+)/g)].length===3&&[...S.matchAll(/:= ng_zero_zero([^\n]+)/g)].every(m=>m[1].trim().split(/\s+/).length===4));

 const aa=J(R["accepted-donor-authority"]),ar=aa.accepted.find(x=>x.module===D.private_helper_donors[0].module);
 C("authority/accepted-donor",aa.status==="NATIVE_ACCEPTANCE_VERIFIED_RECEIVED_CUSTODY_PENDING"&&pin(R["accepted-donor-source"],ar.source_origin)&&ar.source_origin.commit==="51b318898955a6b7dc3fa2120e7524733304c152");
 C("authority/accepted-alias",D.private_helper_donors[0].source.commit==="fb3da5520d9d97bf9b6c118e121e19a103a9b8e8"&&pin(R["accepted-donor-source"],D.private_helper_donors[0].source)&&D.private_helper_donors[0].module_imported===false);
 const rg=J(R["reviewed-donor-genuine"]),bg=J(R["bound-genuine"]),cg=J(R["context-genuine"]),BA=J(R["bound-api"]);
 C("authority/reviewed-donor",rg.status==="SOURCE_API_PASS_NATIVE_PENDING"&&rg.source_origin==="c5f997f1fab4ce91ec0000e69490f4cc7671ef66"&&pin(R["reviewed-donor-source"],rg.source)&&pin(R["reviewed-donor-audit"],rg.audit));
 C("authority/reviewed-alias",D.private_helper_donors[1].source.commit==="7f2974ef5643e852f9657061299d83f0612ab9c5"&&pin(R["reviewed-donor-source"],D.private_helper_donors[1].source)&&D.private_helper_donors[1].module_imported===false);
 C("authority/bound-genuine",bg.status==="SOURCE_API_PASS_NATIVE_PENDING"&&bg.source_origin==="b2a33c833001024d73ed3b51118825250b59c345"&&pin(R["bound-source"],bg.source)&&pin(R["bound-audit"],bg.audit));
 C("authority/bound-api",BA.source_origin===bg.source_origin&&BA.audit_origin===bg.audit_origin&&eq(BA.full_public_types,bg.full_public_types)&&eq(BA.raw_public_types,bg.raw_public_types));
 const bd=D.direct_imports[1];C("authority/bound-interface",bd.endpoint===BA.endpoints[0]&&bd.full_type===BA.full_public_types[bd.endpoint]&&bd.raw_type===BA.raw_public_types[bd.endpoint]&&eq(bd.callers,BA.argument_order[bd.endpoint])&&bd.callers.length===7);
 C("authority/bound-pending",bd.status==="SOURCE_API_PASS_NATIVE_PENDING"&&bd.native_acceptance===false&&bd.review_replayed===false);
 const union=J(R["selected-union"]),foundation=union.providers.find(x=>x.module===D.direct_imports[0].module),fh=H(R["foundation-source"]);
 C("authority/foundation-provider",foundation.source.bytes===fh.bytes&&foundation.source.sha256===fh.sha256&&fh.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 C("authority/context-genuine",cg.status==="SOURCE_API_PASS_NATIVE_PENDING"&&pin(R["context-source"],cg.source)&&pin(R["context-audit"],cg.audit)&&D.application_context.module_imported===false);
 C("authority/no-outer-attachment",D.application_context.full_parent_attachment_written===false&&D.fixed_next_eight_changed===false);
 const completion=I.supplier_completion,cr=J(completion.receipt);C("authority/bound-receipt-completion",completion.core===bg.source_origin&&completion.binding==="3cebc9caf2c3825e951b8ec5fdda47f271c7ca47"&&completion.author==="07177b6159eb928489df1b964318d6a6bb599a93"&&completion.final==="21631d0b42814bea3c981cedd32c8803c27ba8db"&&cr.source_core===bg.source_origin&&cr.source_changes_after_core===0);
 const norm=s=>s.replace(/\s+/g," ").trim(),anchors={
 "incoming_nine_three_two_even_fourth_nongrowing":["[4,11,10,10+2*b]","[0,0,1,1,1]","[0,1,1,1,1]","ng_one_one_two_plus_four _ 0 _ _ (by decide)","ng_one_one_two_plus_four _ b _ _ hb"],
 "incoming_four_eleven_ten_even_fourth_nongrowing":["[2,5,15,4+b]","[0,0,0,1,0]","[0,0,1,0,1]","ng_zero_one_ten _ _ _","ng_one_zero_ten_plus_two _ b _ _ hb"],
 "growing_four_eleven_ten_third":["x = 3+9*v ∧ (x+u)/10 = v","v = (x+t)/10","10 = (x+u)%10+(7+9*u+v)%10"],
 "growing_four_eleven_ten_fourth":["x = 7+2*b+9*t ∧ (x+v)/10 = t","b+v ≤ 1+t ∧ b+s ≤ 1+t","t = (x+s)/10","10+2*b = (x+v)%10+(3+9*v+t)%10"],
 "incoming_four_eleven_ten_even_fourth_growing":["5 ≤ L ∧ L ≠ 6","let u := carry p (L-1)","let v := carry p (L-2)","let t := carry p (L-3)","let s := carry p (L-4)","[13,7+9*u,3+9*v,7+2*b+9*t]","[0,1,u,v,t]","[1,u,v,t,s]","(b = 1 → v ≤ t ∧ s ≤ t)","(L = 5 → b = 0 ∧ v = 1 ∧ t = u ∧ s = 1)","(L = 7 → t = 1 ∧ s = v)","(L = 8 → s = t)","ha.2.2.2.1 0","ha.2.2.2.1 2","ha.2.2.2.2 2","ha.2.2.2.2 3","rw [hp2] at hparity","rw [hp3] at hparity"],
 "actual196_four_eleven_ten_even_fourth_growing_incoming":["6 ≤ W ∧ W ≠ 7 ∧ k-1 < k","Canonical (orbit 196 (k-1)) p L","carry (columnSum p L) L = 1 ∧ L+1 = W ∧ L < W","have hLW : L = W","have hL5 : 5 ≤ L","TwoFiveThirdUpperBound.actual196_two_five_third_le_thirteen (k-1) L p hp hL5 hp0 hp1","nextColumns (columnSum p L) L i = columnSum d W i","hpnext,hpjoin","u,v,t,s,hu,hv,ht,hs,hur,hvr,htr,hsr,hpcols,hplow,hphigh,hport,h5,h7,h8"],
 "actual196_nine_three_two_even_fourth_return_frontier":["k-1 < k ∧ (k-1)-1 < k-1","Canonical (orbit 196 (k-1)) p W","Canonical (orbit 196 ((k-1)-1)) q M","M+1 = W ∧ M < W","nextColumns (columnSum q M) M i = columnSum p W i","nextColumns (columnSum p W) W i = columnSum d W i","actual196_four_eleven_ten_even_fourth_growing_incoming (k-1) W p b hp hW hb hp0 hp1 hp2 hp3","hpcols,hplow,hphigh,hq,hqa,hM5,hM6,hqg,hMW,hMlt,hqnext,hqjoin"]
 };
 for(const[name,patterns]of Object.entries(anchors))for(const[n,p]of patterns.entries())C("mathematics/"+name+"/"+n,norm(blocks[name].text).includes(norm(p)));
 C("mathematics/foundation-reflection",R["foundation-source"].includes("(∀ i, i < L → q i = q (L - 1 - i))")&&R["foundation-source"].includes("(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
 C("mathematics/width-definition",R["foundation-source"].includes("if carry q L = 0 then L else L + 1"));
 C("mathematics/findings-count",I.findings.length===19);
 const coverage=new Set();for(const f of I.findings){C("findings/"+f.id+"/assessment",f.assessment.length>40&&f.review_basis.includes("no scalar enumeration"));for(const b of f.declarations){coverage.add(b.name);C("findings/"+f.id+"/"+b.name,pin(blocks[b.name].text,b));}}
 C("mathematics/whole-declaration-coverage",coverage.size===25&&Object.keys(blocks).every(n=>coverage.has(n)));
 C("consultation/root-disclosed",P.root_consultation.includes("Root proposed")&&P.root_consultation.includes("V1 rederived"));
 C("consultation/no-diagnostics",P.direct_new_scalar_diagnostics===0&&P.old_scalar_or_proof_suite_replays===0&&P.lean_invocations===0&&P.native_acceptance===false);
 const author=J(I.author.report),receipt=J(I.author.receipt);
 for(const[key,path]of[["report","author_checks/AUTHOR_REPORT.json"],["corrections","author_checks/AUTHOR_CORRECTIONS.json"],["receipt","author_checks/PUBLICATION_READBACK.json"]]){const h=H(I.author[key]),e=meta.final_tree.tree.find(x=>x.path===path);C("author/actual/"+key,e?.sha===h.git_blob&&e.size===h.bytes);}
 const manifestLeaf=meta.final_tree.tree.find(x=>x.path==="author_checks/INPUTS.json");C("author/input-manifest",manifestLeaf?.sha===H(I.manifest).git_blob&&manifestLeaf.size===H(I.manifest).bytes);
 C("author/source-status",author.status==="AUTHOR_SOURCE_ONLY_NATIVE_PENDING"&&author.source_origin===cfg.core&&author.audit_origin===cfg.core);
 C("author/attributed290",author.current_checks.passed===290&&author.current_checks.failed===0);
 C("author/receipt",receipt.source_origin===cfg.core&&receipt.audit_origin===cfg.core&&receipt.binding_commit===cfg.binding&&receipt.author_commit===cfg.author);
 C("author/returned380",receipt.returned_reproduction.passed===380&&receipt.returned_reproduction.failed===0&&receipt.returned_reproduction.current_source_checks===290&&receipt.returned_reproduction.artifact_checks===90);
 C("author/zero-operations",Object.values(receipt.operations).every(v=>v===0));
 const groups={};for(const r of rows){const k=r.id.split("/")[0];groups[k]??={passed:0,failed:0};groups[k][r.pass?"passed":"failed"]++;}
 return{schema:"p196-r134-nine-three-two-even-fourth-source-checks-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,groups,checks:rows,mathematical_findings:I.findings.length,lean_invocations:0,scalar_enumerations:0,old_suite_replays:0};
}
module.exports={checkSource,canonical,declarations,explicitArguments};
