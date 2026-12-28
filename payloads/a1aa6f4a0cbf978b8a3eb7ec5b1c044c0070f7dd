function check(A){
const I=A.build_input,O=A.outputs,H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,compact};")(),checks=[];
function ok(name,v,detail){if(!v)throw Error("FAILED "+name+(detail===undefined?"":" "+JSON.stringify(detail)));checks.push({name,pass:true,...(detail===undefined?{}:{detail})});}
function pin(raw){const b=H.utf8(raw);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function verify(name,x){const p=pin(x.raw);for(const k of["git_blob","bytes","sha256"])ok("whole-"+name+"-"+k,p[k]===x.pin[k]);}
for(const[k,x]of Object.entries(O))verify(k,x);
for(const[k,x]of Object.entries({parent:I.parent.source,parentAudit:I.parent.audit,supplier:I.supplier.source,supplierAudit:I.supplier.audit,admission:I.supplier.admission}))verify(k,x);
const parent=P.decl(I.parent.source.raw,"theorem "+I.parent.endpoint),d=P.decl(O.source.raw,"theorem "+I.endpoint),a=P.decl(O.audit.raw,"example"),s=P.decl(I.supplier.source.raw,"theorem "+I.supplier.endpoint),adm=JSON.parse(I.supplier.admission.raw);
ok("whole-original24-domain",d.domain===parent.domain&&d.names.length===24&&JSON.stringify(d.names)===JSON.stringify(parent.names));
ok("whole-header-inverse",d.header.replace("theorem "+I.endpoint,"theorem "+I.parent.endpoint).replace(I.sourceNewPal,I.sourceOldPal)===parent.header);
const oldfq=I.parent.module+"."+I.parent.endpoint,newfq=I.module+"."+I.endpoint;
ok("whole-expanded-audit-inverse",O.audit.raw.replace("import "+I.module+"\n","import "+I.parent.module+"\n").split(newfq).join(oldfq).replace(I.auditNewPal,I.auditOldPal)===I.parent.audit.raw);
const old=P.prop(I.sourceOldPal),now=P.prop(I.sourceNewPal),ao=P.prop(I.auditOldPal),an=P.prop(I.auditNewPal);
ok("same-Pal-antecedent",old.kind==="arrow"&&now.kind==="arrow"&&P.compact(old.left.raw)===P.compact(now.left.raw));
ok("entire-parent-retained",now.right.kind==="and"&&P.compact(now.right.left.raw)===P.compact(old.right.raw));
ok("only-width27-added",P.compact(now.right.right.raw)==="27≤N");
ok("entire-audit-parent-retained",an.right.kind==="and"&&P.compact(an.right.left.raw)===P.compact(ao.right.raw)&&P.compact(an.right.right.raw)==="27≤N");
ok("single-public-theorem",(O.source.raw.match(/^theorem /gm)||[]).length===1);
ok("no-new-private-lemma",!O.source.raw.includes("private theorem"));
ok("literal-short-proof",d.body.trimEnd()===I.proof.trimEnd());
ok("no-new-arithmetic-or-transport",!/(by omega|by decide|have hTime|canonical_exists|canonical_columns_agree|back_column_equation)/.test(d.body));
ok("no-proof-hole-or-linter-suppression",!/(\bsorry\b|\badmit\b|^axiom |native_decide|by_contra|set_option linter|warningAsError false)/m.test(O.source.raw+O.audit.raw));
ok("original24-parent-call",d.body.includes(I.parent.module.split(".").at(-1)+"."+I.parent.endpoint+"\n      "+d.names.join(" ")));
ok("top-level-parent-preserved",d.body.includes("refine ⟨hParent.1,?_⟩"));
ok("same-outer-branch-guards",d.body.includes("intro hr6 hD5 hThird")&&d.body.includes("hParent.2 hr6 hD5 hThird"));
ok("same-eight-witness-construction",d.body.includes("obtain ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,")&&d.body.includes("refine ⟨j,k,m,w,J,K,N,Q,hj,hk,hm,hw,"));
ok("same-six-width-and-prefix-fields",d.body.includes("hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,hExtra")&&d.body.includes("hJN,hKN,hCN,hBN,hUN,hLN,hFPrefix,?_"));
ok("same-old-M-group-F-guards",d.body.includes("intro hM11 hGroup hF6")&&d.body.includes("hExtra hM11 hGroup hF6"));
ok("same-matchedStop-construction",d.body.includes("obtain ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,")&&d.body.includes("refine ⟨matchedStop,hRich,hMid,hAdmF,hPrefixSix,"));
ok("old-nine-room-selected-fields-preserved",d.body.includes("hNine,hRoomF,hSelected,hCut")&&d.body.includes("hNine,hRoomF,hSelected,?_"));
ok("same-hPal-and-whole-cut-result",d.body.includes("intro hPal\n  refine ⟨hCut hPal,?_⟩"));
const canonical=P.compact(parent.result);
ok("same-M-time-contract-in-parent",canonical.includes("Canonical(orbit196(t-8))mN"));
ok("same-Pal-time-contract",P.compact(now.left.raw)==="Palindrome(orbit196(t+7))");
ok("supplier-full5",JSON.stringify(s.names)===JSON.stringify(["t","N","m","hm","hpal"]));
const types=s.names.map(n=>s.groups.find(g=>g.names.includes(n)).type);
ok("supplier-t-N-Nat",P.compact(types[0])==="Nat"&&P.compact(types[1])==="Nat");
ok("supplier-m-function",P.compact(types[2])==="Nat→Nat");
ok("supplier-canonical-exact-clock",P.compact(types[3])==="Canonical(orbit196(t-8))mN");
ok("supplier-Pal-exact-clock",P.compact(types[4])==="Palindrome(orbit196(t+7))");
ok("supplier-exact-width-conclusion",P.compact(s.result)==="27≤N");
ok("supplier-exact-public-namespace",I.supplier.source.raw.includes("namespace "+I.supplier.namespace));
ok("full5-application",d.body.trimEnd().endsWith("exact "+I.supplier.namespace+"."+I.supplier.endpoint+"\n    t N m hm hPal"));
for(const[n,arg]of [["t","t"],["N","N"],["m","m"],["hm","hm"],["hpal","hPal"]])ok("supplier-argument-"+n,d.body.includes("t N m hm hPal"),{parameter:n,argument:arg,type:types[s.names.indexOf(n)]});
ok("no-new-time-or-width-caller",!d.domain.includes("27")&&!d.domain.includes("104")&&!d.domain.includes("111")&&!d.domain.includes("hpal")&&!d.domain.includes("Palindrome"));
ok("audit-introduces-original24",a.body.includes("intro "+d.names.join(" ")));
ok("audit-applies-original24",a.body.includes("exact "+newfq+" "+d.names.join(" ")));
ok("admission-exact-source",adm.source.git_blob===I.supplier.source.pin.git_blob&&adm.source.sha256===I.supplier.source.pin.sha256);
ok("admission-exact-audit",adm.audit.git_blob===I.supplier.audit.pin.git_blob&&adm.audit.sha256===I.supplier.audit.pin.sha256);
ok("admission-full5-present",adm.claims.some(x=>x.name===I.supplier.namespace+"."+I.supplier.endpoint&&x.arity===5));
ok("admission-decision-scope",adm.decision==="ADMITTED_THREE_EXACT_WIDTH_AND_ROOM_THEOREMS"&&adm.actual24_attachment_admitted===false);
ok("admission-independence",adm.source_author_executor===365&&adm.independent_reviewer===390&&adm.checks===280&&adm.groups===23);
ok("admission-axioms-scope",JSON.stringify(adm.actual_axioms[I.supplier.namespace+"."+I.supplier.endpoint])===JSON.stringify(["propext","Quot.sound"]));
ok("accepted-object-pair-retained",adm.admitted_pair.length===2&&adm.admitted_pair[0].git_blob==="6892f2cacceaa388e73417c5e458353b2026db48"&&adm.admitted_pair[1].git_blob==="10ae0228db2d304c44b9b82a05e8221bf2ec215b");
ok("adapter-source-only",I.native===0&&I.status==="SOURCE_ONLY_UNCOMPILED");
const findings=[
"The complete original twenty-four-argument domain and expanded audit are unchanged.",
"The whole current aee57 parent remains available on the SAME canonical witnesses and matchedStop.",
"The added width bound is under the existing future-palindrome implication and adds no caller premise.",
"The SAME m/N witness is canonical at orbit196(t-8); the existing palindrome is at orbit196(t+7).",
"All five arguments of the admitted exact-clock width theorem are passed directly.",
"No local room, time-subtraction, finite110, width, or canonical transport proof is duplicated.",
"The exact source and audit match the three-theorem native admission, including its full5 endpoint.",
"The accepted theorem uses only propext and Quot.sound in its scoped native receipt.",
"The new actual24 composition remains source-only; the supplier admission does not promote this wrapper or its parents.",
"The entire new source, audit, caller ledger and inverse are reproducible from saved complete inputs without native execution."
];
return{schema:"p196-pre-palindrome-width27-actual24-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,arity:24,source:pin(O.source.raw),audit:pin(O.audit.raw),check_count:checks.length,findings_count:findings.length,checks,findings,application:{endpoint:I.supplier.namespace+"."+I.supplier.endpoint,arguments:["t","N","m","hm","hPal"],result:"27≤N"},dependencyStatus:{parent:I.parent.authority,widthSupplier:I.supplier.authority,admission:I.supplier.admission.pin},native_calls:0,parent_or_supplier_replays:0,source_corrections:[],checker_corrections:["2cce2d3629c34aa7d51d874b0f2a84429663d8d1"]};
}
