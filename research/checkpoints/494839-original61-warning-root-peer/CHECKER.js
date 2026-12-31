function inspectWarningDelta(c,H){
const checks=[],canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),same=(a,b)=>canon(a)===canon(b),check=(name,pass)=>checks.push({name,pass:!!pass});
const inv=c.inverse,api=c.api;check("parent.whole_source",inv.parent_full_source===c.parent);check("parent.pin",same(H.textPin(c.parent),api.parent));check("current.pin",same(H.textPin(inv.current_full_source),api.source));check("delta.two_regions",inv.operations.length===2);
let f=c.parent;for(let i=0;i<inv.operations.length;i++){const e=inv.operations[i];check("delta.forward_"+i,f.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);f=f.slice(0,e.offset_utf16)+e.after+f.slice(e.offset_utf16+e.before.length)}check("delta.forward_whole",f===inv.current_full_source);
for(let i=inv.operations.length-1;i>=0;i--){const e=inv.operations[i];check("delta.reverse_"+i,f.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);f=f.slice(0,e.offset_utf16)+e.before+f.slice(e.offset_utf16+e.after.length)}check("delta.reverse_whole",f===c.parent);
check("evidence.exact_indices",same(c.evidence.rows.map(r=>r.index),[6,35]));
const reviews=[];
for(const r of c.evidence.rows){const o=r.originals,sel=c.selection.subjects[r.index];
for(const[path,item]of Object.entries(o)){check(r.index+".pin_"+path,same(H.textPin(item.raw),item.identity))}
check(r.index+".selected_source",same(r.source,sel.source)&&same(o["SOURCE.lean.txt"].identity,sel.source));check(r.index+".expected_audits",same(r.ordered_expected_audits,sel.audits));
const receipt=JSON.parse(o["RECEIPT.json"].raw),installed=JSON.parse(o["INSTALLED_SUPPLIER.json"].raw),out=o["STDOUT.txt"];
check(r.index+".receipt_exit",receipt.status==="PASS"&&receipt.exit_code===0&&receipt.adoptable_object===true&&receipt.original_invocations===1&&receipt.accepted_provider_invocations===0);check(r.index+".stderr_empty",o["STDERR.txt"].raw==="");
check(r.index+".receipt_source",same(receipt.source,r.source));check(r.index+".receipt_stdout",same(receipt.stdout,{bytes:out.identity.bytes,sha256:out.identity.sha256}));
const pattern=/'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g;
const audits=[...out.raw.matchAll(pattern)].map(x=>({declaration:x[1],axioms:x[2]===undefined?[]:x[2].split(",").map(t=>t.trim()).filter(Boolean)}));
const residual=out.raw.replace(pattern,"").split(/\r?\n/).map(x=>x.trim()).filter(Boolean);
check(r.index+".whole_residual",same(residual,r.residual)&&residual.length===2);
check(r.index+".ordered_names",same(audits.map(a=>a.declaration),sel.audits));check(r.index+".receipt_audits",same(audits,receipt.printed_axioms));check(r.index+".standard_axioms",audits.every(a=>a.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
check(r.index+".installed",same(installed.audits,audits)&&same(installed.source,r.source)&&same(installed.object,receipt.candidate_object));check(r.index+".no_error",!/\bsorryAx\b|\berror:|\bpanic\b/i.test(out.raw));
if(r.index===6){check("warning6.exact_text",same(residual,["P196/W20ScalarT240/Terminal56SixSixteenTwelveSixteenFourClosedAlgebra.lean:127:35: warning: unused variable \u0060hl\u0060","note: this linter can be disabled with \u0060set_option linter.unusedVariables false\u0060"]));}
if(r.index===35){check("warning35.exact_text",same(residual,api.new_allowed_review.lines));check("warning35.exact_source",same(r.source,api.new_allowed_review.source));check("warning35.exact_stdout",same(out.identity,api.new_allowed_review.stdout));}
reviews.push({schema:"P196_NATIVE61_EXACT_NON_AUDIT_STDOUT_REVIEW_V1",status:r.index===6?"ROOT_REVIEWED_EXACT_UNUSED_VARIABLE_WARNINGS":"ROOT_REVIEWED_EXACT_UNNECESSARY_SIMPA_WARNING",index:r.index,source:r.source,stdout:out.identity,lines:residual,axiom_parser_or_expected_audits_changed:false,original_receipt:o["RECEIPT.json"].identity,qualification:"Only these two exact linter lines are reviewed. Compiler exit, ordered audit identities, allowed axioms, error exclusion and complete original custody remain mandatory."});
}
const special=api.new_allowed_review;check("special.inner_exact_source",inv.operations[0].after.includes("i===35")&&inv.operations[0].after.includes(JSON.stringify(special.source))&&inv.operations[0].after.includes(JSON.stringify(special.stdout))&&inv.operations[0].after.includes(JSON.stringify(special.lines))&&inv.operations[0].after.includes('reviewed[0].status==="ROOT_REVIEWED_EXACT_UNNECESSARY_SIMPA_WARNING"'));
check("special.outer_exact_scope",inv.operations[1].after.includes("r.index===35")&&inv.operations[1].after.includes(JSON.stringify(special.source))&&inv.operations[1].after.includes(JSON.stringify(special.stdout))&&inv.operations[1].after.includes(JSON.stringify(special.lines)));
check("special.still_one_bound_review",inv.operations[0].after.includes('reviewed.length===1&&same(reviewed[0].source,s.source)&&same(reviewed[0].stdout,stdout.identity)&&same(reviewed[0].lines,residual)'));
return{schema:"P196_ORIGINAL61_WARNING_DELTA_ROOT_CHECKS_V1",status:checks.every(x=>x.pass)?"CLOSED_EXACT_WARNING_ONLY":"OPEN_FINDINGS",checks,count:checks.length,findings:checks.filter(x=>!x.pass),reviews,reviewed_helper_evaluations:0,source_or_provider_invocations:0};
}