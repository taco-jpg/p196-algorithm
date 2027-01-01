function checkContactRank(X,H){
const checks=[];const ok=(n,v)=>checks.push({name:n,pass:!!v}),eq=H.equal;
ok("source whole identity",eq(H.textPin(X.source),X.sourcePin));
ok("driver whole identity",eq(H.textPin(X.driver),X.driverPin));
ok("nine complete declarations",X.declarations.length===9);
ok("eight public types",X.types.length===8&&X.declarations.filter(d=>d.visibility==="public").length===8);
for(const d of X.declarations){
ok(d.name+" exact whole span",X.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
ok(d.name+" complete header",d.full_declaration.startsWith(d.full_header+" :="));
ok(d.name+" header identity",eq(H.textPin(d.full_header),d.header_identity));
ok(d.name+" declaration identity",eq(H.textPin(d.full_declaration),d.declaration_identity));
ok(d.name+" source owner",eq(d.source,X.sourcePin));
}
for(const t of X.types){
const d=X.declarations.find(d=>d.name===t.declaration_name),expected=d.full_header.replace(/^(?:abbrev|def|theorem) [A-Za-z0-9_]+/,"example")+" := by\n  exact "+d.qualified_name+(d.explicit_arguments.length?" "+d.explicit_arguments.join(" "):"");
ok(t.declaration_name+" exact full type",t.complete_source_header===d.full_header&&t.complete_source_type===d.full_type&&eq(t.source_header_identity,d.header_identity));
ok(t.declaration_name+" exact full imported example",t.complete_imported_example===expected&&eq(t.imported_example_identity,H.textPin(expected)));
ok(t.declaration_name+" exact driver span",X.driver.slice(t.driver_example_start_utf16,t.driver_example_end_utf16)===expected);
ok(t.declaration_name+" current source and driver",eq(t.source,X.sourcePin)&&eq(t.driver,X.driverPin));
}
const srcAudit=[...X.source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),drvAudit=[...X.driver.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
ok("seven literal source audits",eq(srcAudit,X.audits)&&X.audits.length===7);
ok("same driver audit order",eq(drvAudit,X.audits));
ok("own namespace opened in driver",X.driver.includes("open N152CarrySeparation.CarrySwitchOriginalContactRank\n"));
ok("no proof bypass",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/u.test(X.source));
const by=new Map(X.closure.modules.map(r=>[r.module,r])),order=new Map(X.closure.topological_order.map((m,j)=>[m,j]));
ok("64 exact unique modules",by.size===64&&order.size===64);
ok("49 artifacts and15 source-only rows",X.closure.modules.filter(r=>r.object).length===49&&X.closure.modules.filter(r=>!r.object).length===15);
for(const r of X.closure.modules){
ok(r.module+" dependency order",r.imports.every(m=>!by.has(m)||order.get(m)<order.get(r.module)));
if(r.object){const p=X.providers.providers.find(p=>p.module===r.module);ok(r.module+" existing source/object",!!p&&eq(p.source,r.source)&&eq(p.object,r.object));}
}
ok("two exact direct imports",eq(by.get(X.closure.root).imports,["P196.CarrySwitchOriginalContactCandidate","P196.CarrySwitchGlobalRankTransport"]));
ok("31 complete defining contracts",X.contracts.contracts.length===31);
for(const c of X.contracts.contracts){
ok(c.qualified_name+" current whole owner",eq(c.source,by.get(c.module).source));
ok(c.qualified_name+" exact header hash",eq(H.textPin(c.full_header),c.header_identity));
ok(c.qualified_name+" exact defining hash",eq(H.textPin(c.full_declaration),c.declaration_identity));
const old=X.parentContracts.find(d=>d.qualified_name===c.qualified_name);
if(old)ok(c.qualified_name+" literal inherited definition",old.full_header===c.full_header&&old.full_declaration===c.full_declaration);
else ok(c.qualified_name+" full exact owner extent",X.supplierSources[c.source.git_blob].slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
}
const get=n=>X.declarations.find(d=>d.name===n);
ok("strict proof reuses accepted reverse-mask theorem",get("contact_rank_strict").full_declaration.includes("extends_reverse_of_rank_le")&&get("contact_rank_strict").full_declaration.includes("contact_candidate_stock_slot"));
ok("positive proof reuses accepted iff",get("contact_rank_positive").full_declaration.includes("infiniteRank_positive_iff")&&get("contact_rank_positive").full_declaration.includes("hNew.trans hPositive"));
ok("unconditional successor bound exact original supplier",get("profile_successor_rank_le").full_declaration.includes("original_successor_rank d.1.1 d.1.2 d.2"));
ok("periodic phase uses return and iterate addition",get("periodic_phase_rank").full_declaration.includes("iterate_add profileSuccessor r (p-r) c")&&get("periodic_phase_rank").full_declaration.includes("Nat.le_antisymm hForward hBack"));
const inserted="      0<candidateRank (contactCandidate c r profile) ∧\n      candidateRank (contactCandidate c r profile)<candidateRank c ∧\n";
let expected=X.originalHeader.replace("theorem original_cofinal_contact_candidate","theorem original_contact_candidate_rank_bounds");
expected=expected.replace("      ∀ H T Q K : Nat,",inserted+"      ∀ H T Q K : Nat,");
ok("whole original statement plus only rank bounds",get("original_contact_candidate_rank_bounds").full_header===expected);
const wrapper=get("original_contact_candidate_rank_bounds").full_declaration;
ok("exact same selected Candidate",wrapper.includes("original_cofinal_contact_candidate q L B threshold ha hLow")&&wrapper.includes("hPositiveTags ⟨g,hgRank⟩ hPositive")&&wrapper.includes("hContactTag hiRank"));
ok("complete actual witness carried literally",wrapper.includes("hBounds.1,hBounds.2,hJoint"));
ok("no new extraction or forward-window proof",!X.source.includes("live_vector_profile")&&!X.source.includes("theorem arbitrary_actual")&&!X.source.includes("def ContactRenewal"));
ok("complete core history",X.history.before_utf8===X.core&&X.history.after_utf8===X.source&&eq(H.textPin(X.core),X.history.before)&&eq(X.history.after,X.sourcePin));
return{schema:"P196_CONTACT_RANK_AUTHOR_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,execution:{javascript_text_checks:1,lean:0,providers:0,types:0,endpoints:0,refs:0}};
}
