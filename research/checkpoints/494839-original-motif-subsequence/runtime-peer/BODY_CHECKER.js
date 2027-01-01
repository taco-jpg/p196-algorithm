function reviewSublistBody(I,H){
const Q=[],eq=(a,b)=>H.equal(a,b),ck=(name,pass)=>Q.push({name,pass:!!pass});
for(const[k,v]of Object.entries(I))ck("whole bytes "+k,eq(H.textPin(v.raw),v.pin));
const S=I.source.raw,N=I.current_source.raw,V=I.driver.raw,D=JSON.parse(I.declarations.raw),T=JSON.parse(I.types.raw),C=JSON.parse(I.contracts.raw),A=JSON.parse(I.addition.raw),X=JSON.parse(I.correction.raw),K=JSON.parse(I.sdk_import.raw);
ck("whole original addition",A.source.before_utf8===""&&A.source.after_utf8===S&&A.driver.before_utf8===""&&A.driver.after_utf8===V);
ck("two precise correction regions",X.regions.length===2&&X.regions[0].name==="omit_redundant_standard_import"&&X.regions[1].name==="append_exact_source_audits");
let f=S;for(const[r,e]of X.regions.entries()){ck("forward region "+r,f.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);f=f.slice(0,e.offset_utf16)+e.after+f.slice(e.offset_utf16+e.before.length);}ck("whole forward",f===N&&X.before_full_utf8===S&&X.after_full_utf8===N);
let b=N;for(const e of [...X.regions].reverse()){ck("reverse "+e.name,b.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);b=b.slice(0,e.offset_utf16)+e.before+b.slice(e.offset_utf16+e.after.length);}ck("whole reverse",b===S);
ck("correction pins",eq(X.before,I.source.pin)&&eq(X.after,I.current_source.pin)&&eq(X.unchanged_driver,I.driver.pin));
ck("five declarations one private",D.declarations.length===5&&D.declarations.filter(x=>x.private).length===1);
for(const d of D.declarations){ck("original declaration "+d.name,S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration&&eq(H.textPin(d.full_declaration),d.declaration_identity));ck("unchanged current body "+d.name,N.split(d.full_declaration).length===2);ck("header "+d.name,d.full_declaration.startsWith(d.full_header)&&eq(H.textPin(d.full_header),d.header_identity));}
ck("four complete types",T.types.length===4&&T.full_driver_utf8===V);
for(const t of T.types){const d=D.declarations.find(x=>x.qualified_name===t.qualified_name);ck("full public header "+t.name,!!d&&!d.private&&t.complete_header===d.full_header);ck("full example "+t.name,V.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_example&&t.full_example==="example : "+t.complete_type+" :=\n  "+t.qualified_name&&eq(H.textPin(t.full_example),t.example_identity));}
const audits=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);ck("two source audits",eq(audits(N),T.ordered_audits)&&T.ordered_audits.length===2);ck("two driver audits",eq(audits(V),T.ordered_audits));ck("historical omission retained",audits(S).length===0);
ck("seven exact suppliers",C.suppliers.length===7);for(const s of C.suppliers)ck("whole supplier "+s.module,eq(H.textPin(s.full_source_utf8),s.source));
ck("ten exact contracts",C.contracts.length===10);for(const r of C.contracts){const s=C.suppliers.find(s=>eq(s.source,r.source));ck("contract "+r.qualified_name,!!s&&s.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration&&r.full_declaration.startsWith(r.full_header)&&eq(H.textPin(r.full_declaration),r.declaration_identity)&&eq(H.textPin(r.full_header),r.header_identity));}
ck("ordinary implicit Init",!/^prelude\b/m.test(N)&&eq([...N.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.OriginalMotifInsertion"]));
ck("official import chain",eq(K.chain,["Init","Init.Data","Init.Data.List","Init.Data.List.Sublist"])&&eq(K.source,I.current_source.pin)&&K.owners.length===3);
for(const o of K.owners)ck("official umbrella "+o.url,eq(H.textPin(o.full_source_utf8),o.source));
ck("Init imports Data",K.owners.find(x=>x.url.endsWith("/Init.lean")).full_source_utf8.includes("\nimport Init.Data\n"));
ck("Data imports List",K.owners.find(x=>x.url.endsWith("/Data.lean")).full_source_utf8.includes("\nimport Init.Data.List\n"));
ck("List imports Sublist",K.owners.find(x=>x.url.endsWith("/List.lean")).full_source_utf8.includes("\nimport Init.Data.List.Sublist\n"));
ck("same Sublist supplier",eq(K.Sublist_source,C.suppliers.find(x=>x.module==="Init.Data.List.Sublist").source));
ck("nonnegative slot gains",N.includes("(copies added : Nat → Nat)")&&N.includes("(fun i => copies i + added i)"));
ck("same original row function",N.includes("(h0 : actualHalfWord q L n =")&&N.includes("(h1 : actualHalfWord q L (n + period) =")&&N.includes("(h2 : actualHalfWord q L ((n + period) + period) ="));
ck("true-center relation exact",N.includes("u.center = v.center ∧ List.Sublist u.pairs v.pairs"));
ck("both return implications",N.includes("slotsWord_sublist_add blocks copies first m")&&N.includes("slotsWord_sublist_add blocks (fun i => copies i + first i) second m"));
ck("no finite grid as proof",!/\bnative_decide\b|\bsorry\b|\baxiom\b|\badmit\b/.test(N.replace(/\/-[\s\S]*?-\//g," ")));
return{schema:"P196_MOTIF_SUBSEQUENCE_BODY_CHECKS_V1",comparisons:Q.length,findings:Q.filter(x=>!x.pass),checks:Q,source_invocations:0,driver_invocations:0,provider_invocations:0,native_invocations:0,original_endpoints:0};
}