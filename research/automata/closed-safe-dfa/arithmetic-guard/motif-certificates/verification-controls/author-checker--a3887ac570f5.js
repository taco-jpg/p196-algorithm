"use strict";
function check(input,hash){
 const checks=[],add=(label,ok)=>checks.push({label,pass:!!ok}),same=(a,b)=>["git_blob","bytes","sha256"].every(k=>a?.[k]===b?.[k]);
 const {source,driver,declarations,types,contracts,closure,early,second}=input;
 add("source identity",same(hash(source),declarations.source));
 add("driver identity",same(hash(driver),types.driver));
 add("five declarations / four public / one private",declarations.declarations.length===5&&declarations.counts.public===4&&declarations.counts.private===1);
 for(const d of declarations.declarations){
  add("complete source declaration "+d.name,source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  add("declaration identity "+d.name,same(hash(d.full_declaration),d.declaration_identity));
  add("header identity "+d.name,same(hash(d.full_header),d.header_identity));
 }
 add("four full types",types.types.length===4);
 for(const t of types.types){
  const d=declarations.declarations.find(x=>x.name===t.name);
  add("source owner/extent "+t.name,!!d&&same(t.source,d.source)&&t.source_start_utf16===d.source_start_utf16&&t.source_end_utf16===d.source_end_utf16);
  add("complete header "+t.name,t.complete_header===d.full_header);
  add("full imported example "+t.name,driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_example&&t.full_example.endsWith(t.qualified_name));
  add("example identity "+t.name,same(hash(t.full_example),t.example_identity));
 }
 add("two ordered audits",JSON.stringify(types.ordered_audits)===JSON.stringify(Array.from(driver.matchAll(/^#print axioms (.+)$/gm),m=>m[1]))&&types.ordered_audits.length===2);
 for(const c of contracts.contracts){
  const o=contracts.suppliers.find(x=>x.module===c.module);
  add("complete contract slice "+c.qualified_name,!!o&&o.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
  add("contract owner "+c.qualified_name,!!o&&same(o.source,c.source));
  add("contract identity "+c.qualified_name,same(hash(c.full_declaration),c.declaration_identity));
 }
 for(const s of contracts.suppliers)add("complete supplier "+s.module,same(hash(s.full_source_utf8),s.source));
 add("closure exact counts",closure.modules.length===15&&closure.counts.qualified_parents===12&&closure.counts.pending_parent_sources===2);
 for(const n of closure.modules)add("closure source "+n.module,same(hash(n.full_source_utf8),n.source));
 for(const e of closure.edges)add("dependency order "+e.from+" -> "+e.to,closure.topological_order.indexOf(e.to)>=0&&closure.topological_order.indexOf(e.to)<closure.topological_order.indexOf(e.from));
 add("same original q/L/n retained",source.includes("actualHalfWord q L n")&&source.includes("actualHalfWord q L (n + period)")&&source.includes("actualHalfWord q L ((n + period) + period)"));
 add("same true center",source.includes("u.center = v.center")&&source.includes("(center : Option Nat)"));
 add("arbitrary natural per-slot increments",source.includes("copies i + first i")&&source.includes("(copies i + first i) + second i"));
 add("existing Sublist facts used",source.includes("List.nil_sublist")&&source.includes("List.Sublist.refl")&&source.includes("ih.append"));
 add("source and driver ordered audits agree",JSON.stringify(Array.from(source.matchAll(/^#print axioms (.+)$/gm),m=>m[1]))===JSON.stringify(types.ordered_audits));
 add("no extra explicit SDK import",JSON.stringify(Array.from(source.matchAll(/^import (.+)$/gm),m=>m[1]))===JSON.stringify(["P196.OriginalMotifInsertion"]));
 let rebuilt=input.sourceInverse.before_full_utf8;
 for(const r of input.sourceInverse.regions){add("source correction region "+r.name,rebuilt.slice(r.offset_utf16,r.offset_utf16+r.before.length)===r.before);rebuilt=rebuilt.slice(0,r.offset_utf16)+r.after+rebuilt.slice(r.offset_utf16+r.before.length);}
 add("complete corrected source",rebuilt===source);
 for(const r of input.sourceInverse.regions.slice().reverse()){add("source inverse region "+r.name,rebuilt.slice(r.offset_utf16,r.offset_utf16+r.after.length)===r.after);rebuilt=rebuilt.slice(0,r.offset_utf16)+r.before+rebuilt.slice(r.offset_utf16+r.after.length);}
 add("complete source inverse",rebuilt===input.sourceInverse.before_full_utf8);
 add("finite grid partition retained",early.counts.pairs===131136&&early.counts.subsequenceMatches===17&&early.counts.subsequenceFailure+early.counts.subsequenceMatches===early.counts.sameCenter);
 add("all seventeen second returns fail",second.first_matches===17&&second.second_matches===0&&second.checked.length===17&&second.checked.every(x=>!x.second_subsequence));
 add("no kernel grid evaluation claimed",second.proof_status==="CLOUD_FINITE_TEST_NOT_KERNEL_EVALUATION");
 return{schema:"P196_ORIGINAL_MOTIF_SUBSEQUENCE_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,scope:"Pure static source/type/contract/graph/data joins. No Lean, provider, original endpoint, ref or native execution."};
}
