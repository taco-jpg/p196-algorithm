function checkEvenPeer(api,closure,source,driver,adoption,cache,H){
const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),id=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),eq=H.equal,pin=H.textPin;
C("whole_source",source===api.subject.source_text&&eq(pin(source),api.subject.source));
C("whole_driver",driver===api.imported_type_driver.source_text&&eq(pin(driver),api.imported_type_driver.source));
C("17_own_declarations",api.own_declarations.length===17);
const pub=api.own_declarations.filter(d=>d.visibility!=="private");
C("16_public_types",pub.length===16&&api.public_types.length===16);
const ex=[...driver.matchAll(/example\s*:\s*([\s\S]*?)\s*:=\s*\n\s*(P196\.[A-Za-z0-9_.]+)\s*(?=\n)/g)].map(m=>({type:m[1].trim(),target:m[2]}));
C("16_complete_examples",ex.length===16);
for(const d of api.own_declarations){
 C(d.name+".source_binding",eq(id(d.source),pin(source)));
 C(d.name+".literal_header",source.startsWith(d.full_header,d.source_start_utf16));
 C(d.name+".literal_declaration",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 C(d.name+".header_identity",eq(pin(d.full_header),d.header_identity));
 C(d.name+".body_identity",eq(pin(d.full_declaration),d.declaration_identity));
}
pub.forEach((d,i)=>{
 C(d.name+".driver_target",ex[i]?.target===d.qualified_name);
 C(d.name+".complete_type",ex[i]?.type===d.full_type);
 C(d.name+".public_catalogue",api.public_types[i]?.qualified_name===d.qualified_name&&api.public_types[i]?.full_type===d.full_type);
});
const labels=r=>[...r.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
C("13_source_audits",eq(labels(source).map(n=>api.subject.module+"."+n),api.ordered_audits)&&api.ordered_audits.length===13);
C("13_driver_audits",eq(labels(driver),api.ordered_audits));
C("child_namespace_driver",driver.includes("namespace "+api.subject.module+".ImportedPublicTypes\n"));
C("no_admission_or_evaluation",!/\b(sorry|admit|native_decide|unsafe)\b|#eval/.test(source));
C("equation_defs_exact",api.own_declarations.find(d=>d.name==="endBit")?.return_type==="List (Bool × Bool) → Bool"&&api.own_declarations.find(d=>d.name==="tail")?.return_type==="List (Bool × Bool) → List Nat");
const ms=new Map(closure.modules.map(m=>[m.module,m])),edges=[];
C("39_whole_sources",ms.size===39);
let providers=0;
for(const m of closure.modules){
 C(m.module+".source_identity",eq(pin(m.source_text),id(m.source)));
 const imports=[...m.source_text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
 C(m.module+".literal_imports",eq(imports,m.imports));
 for(const to of imports){
  const kind=to.startsWith("P196.")?"project":"sdk";edges.push({from:m.module,to,kind});
  C(m.module+".import."+to,kind==="sdk"||ms.has(to));
 }
 if(m.module!==api.subject.module){
  providers++;
  const r=adoption.accepted.find(r=>r.module===m.module)||cache.restored_rows.find(r=>r.module===m.module);
  C(m.module+".actual_source",!!r&&eq(id(r.source),id(m.source)));
  C(m.module+".actual_object",!!r&&eq(r.object,m.object));
 }
}
C("38_actual_providers",providers===38);
C("exact_import_graph",eq(edges,closure.edges));
C("53_project_edges",edges.filter(e=>e.kind==="project").length===53);
C("one_sdk_edge",edges.filter(e=>e.kind==="sdk").length===1);
const active=new Set(),done=new Set();
function visit(n){if(active.has(n))return false;if(done.has(n))return true;active.add(n);for(const e of edges.filter(e=>e.from===n&&e.kind==="project"))if(!visit(e.to))return false;active.delete(n);done.add(n);return true;}
C("acyclic",visit(api.subject.module));C("full_reachable_cone",done.size===39);
C("30_direct_contracts",api.direct_defining_contracts.length===30);
for(const d of api.direct_defining_contracts){
 const m=ms.get(d.module);
 C(d.qualified_name+".source",!!m&&eq(id(m.source),id(d.source)));
 C(d.qualified_name+".whole_header",!!m&&m.source_text.startsWith(d.full_header,d.source_start_utf16));
 C(d.qualified_name+".whole_declaration",!!m&&m.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 const newline=d.qualified_name==="P196.OriginalArithmeticGuard.GrowingCollarFamily.alternating"?"\n":"";
 C(d.qualified_name+".historical_header_identity",eq(pin(d.full_header+newline),d.header_identity));
 C(d.qualified_name+".declaration_identity",eq(pin(d.full_declaration),d.declaration_identity));
 C(d.qualified_name+".provider_object",!!m&&eq(m.object,d.provider_object));
}
C("stored_end_bit_retained",source.includes("endBit s rest")&&source.includes("terminalState h (endBit v blocks)"));
C("both_free_block_bits_retained",source.includes("(9 - a + 9 * bit v) :: (a + 9 * bit r) :: tail a h s rest"));
C("exact_accepted_edge_reuse",source.includes("nine_edge (9 - a) u v r hx0 hx8")&&source.includes("nine_edge a v r s ha0 ha8")&&source.includes("final_edge (9 - a) h u v hx0 hx8 hh0 hh8"));
C("current_safe_head11_case",source.includes("have ha : a = 2")&&source.includes("change 7 = 0 ∨ 7 = 11 at hv"));
C("canonical_acceptance_is_premise",api.own_declarations.find(d=>d.name==="saturated_even_caps").full_header.includes("(hw : C.accepts (EvenCollarFamily.sourceWord a (c / 2) blocks.length))"));
return {schema:"p196-even-binary-distinct-static-peer-v1",scope:"Immutable text/type/identity/graph comparisons only; no original source/provider/certificate/trajectory execution.",comparison_count:checks.length,findings:checks.filter(x=>!x.pass),checks};
}