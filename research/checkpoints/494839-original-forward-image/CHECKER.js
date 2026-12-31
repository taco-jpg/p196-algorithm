(function(input,H){
const checks=[];
function check(name,ok){checks.push({name,ok:!!ok});}
const all=[...input.providers,...input.units];
const byModule=new Map(all.map(u=>[u.module,u]));
for(const u of all){
 check("source_pin:"+u.module,H.equal(H.textPin(u.source_text),u.source));
 check("imports:"+u.module,JSON.stringify((u.source_text.match(/^import .+$/gm)||[]).map(x=>x.slice(7)))===JSON.stringify(u.imports));
}
for(const u of input.units){
 check("no_admission:"+u.module,!/\\b(?:sorry|admit|native_decide|axiom)\\b/.test(u.source_text));
 check("no_W20_import:"+u.module,!u.imports.some(x=>x.includes("W20")));
 check("no_graph_checks_import:"+u.module,!u.imports.some(x=>/Graph|TablesChecks/.test(x)));
 check("async_false:"+u.module,u.source_text.includes("set_option Elab.async false"));
}
for(const d of [...input.own,...input.direct]){
 const u=byModule.get(d.module);
 check("declaration_extent:"+d.qualified_name,!!u&&u.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 check("declaration_pin:"+d.qualified_name,H.equal(H.textPin(d.full_declaration),d.declaration_identity));
 check("header_pin:"+d.qualified_name,H.equal(H.textPin(d.full_header),d.header_identity));
 check("header_prefix:"+d.qualified_name,d.full_declaration.startsWith(d.full_header));
 check("source_binding:"+d.qualified_name,!!u&&H.equal(d.source,u.source));
}
for(const a of input.audits){
 const u=byModule.get(a.module);
 check("ordered_audit_literal:"+a.expected_stdout_name,!!u&&u.source_text.split(a.command).length===2);
 check("audited_whole_declaration:"+a.expected_stdout_name,input.own.some(d=>d.qualified_name===a.expected_stdout_name&&d.module===a.module));
}
for(const e of input.graph.edges)check("import_resolved:"+e.from+"->"+e.to,byModule.has(e.to)||e.to==="Std");
for(const op of input.inverse.operations){
 const u=all.find(x=>H.equal(x.source,op.after));
 check("addition_exact:"+op.path,op.before===null&&!!u&&op.complete_after===u.source_text);
 check("inverse_exact:"+op.path,op.inverse==="delete_exact_added_file");
}
check("subjects_three",input.units.length===3);
check("own_67",input.own.length===67);
check("audits_27",input.audits.length===27);
check("direct_36",input.direct.length===36);
check("cone_12",input.graph.nodes.length===12);
check("project_edges_14",input.graph.edges.filter(e=>e.kind==="project").length===14);
check("provider_current_pass_8",input.providers.filter(p=>/GUARD[12]_FRESH_PASS/.test(p.status)).length===8);
check("numeric_successor_exact",input.providers.some(p=>p.module==="P196.OriginalArithmeticGuard.Numeric"&&p.source.git_blob==="fc28b55eeba930a908f10acdf017c1641eb97929"&&p.object===null));
check("terminal_extra_center_rule",input.units.some(u=>u.source_text.includes("terminalExtra_some_center")));
check("saturated_masks_explicit",input.units.some(u=>u.source_text.includes("(hu : M.Saturated u)")));
return {schema:"P196_STATIC_SOURCE_CHECKS_V1",scope:"Text identity, source/API boundaries, import closure; no Lean or certificate execution.",count:checks.length,checks,findings:checks.filter(c=>!c.ok)};
})
