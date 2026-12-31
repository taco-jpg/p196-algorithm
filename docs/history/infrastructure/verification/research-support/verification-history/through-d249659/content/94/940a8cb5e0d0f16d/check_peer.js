"use strict";
const H=new Function(I.hash_library)(), L=new Function(I.parser)();
const checks=[];
function need(id,ok,detail=null){checks.push({id,ok:!!ok,...(detail===null?{}:{detail})});}
const json=x=>JSON.stringify(x);
const eq=(a,b)=>json(a)===json(b);
const nEq=(a,b)=>L.norm(a)===L.norm(b);
const tuple=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
function pinned(id,row){const p=H.pin(row.content);need(id,eq(p,tuple(row.pin)),{actual:p,expected:tuple(row.pin)});}
function get(k){return I.selected[k].content;}
function original(k){return I.original_selected[k].content;}
for(const [k,v]of Object.entries(I.selected))pinned("selected.pin."+k,v);
for(const [k,v]of Object.entries(I.original_selected))pinned("original.pin."+k,v);
pinned("original.frozen_W_plan",I.frozen_W_plan);
for(const [k,v]of Object.entries(I.official_tactics))pinned("official.pin."+k,v);
pinned("parser.pin",{content:I.parser,pin:I.parser_pin});
const P=JSON.parse(get("plan")),B=JSON.parse(I.frozen_W_plan.content);
const C=get("coreSource"),T=get("thinSource");
const all={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(t=>[t.module,t]))};
need("graph.counts",Object.keys(P.providers).length===124&&Object.keys(P.pending_providers).length===2&&P.targets.length===2&&Object.keys(P.graph).length===128);
need("graph.declared_counts",P.node_count===128&&P.reachable_node_count===128&&P.project_import_edges===197&&P.inherited_provider_count===124&&P.pending_provider_count===2&&P.target_count===2);
need("graph.standard_roots",eq(P.standard_roots,["Lean","Std"]));
need("graph.all_nodes_named_once",eq(Object.keys(all).sort(),Object.keys(P.graph).sort()));
for(const [m,row]of Object.entries(P.providers)){
 need("provider.literal."+m,eq(row,B.providers[m]));
 need("provider.imports."+m,eq(row.imports,P.graph[m]));
 need("provider.source_object_tuple."+m,Number.isInteger(row.source.bytes)&&row.source.bytes>0&&/^[0-9a-f]{64}$/.test(row.source.sha256)&&/^[0-9a-f]{40}$/.test(row.source.git_blob)&&Number.isInteger(row.object.bytes)&&row.object.bytes>0&&/^[0-9a-f]{64}$/.test(row.object.sha256)&&/^[0-9a-f]{40}$/.test(row.object.git_blob));
}
need("provider.original_key_set",eq(Object.keys(P.providers).sort(),Object.keys(B.providers).sort()));
const older="P196.Direct196Overflow.BThirteenFiveNineFifteenReturn",wmod="P196.Direct196Overflow.BTwelveSecondThirteenNineAncestry";
need("pending.old135915.literal",eq(P.pending_providers[older],B.pending_providers[older]));
need("pending.W.original_target_literal",eq(P.pending_providers[wmod].original_target_row,B.targets.find(t=>t.module===wmod)));
for(const [m,r]of Object.entries(P.pending_providers)){
 need("pending.status."+m,r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null);
 need("pending.header_graph."+m,eq(r.imports,P.graph[m]));
}
for(const t of P.targets){
 need("target.status."+t.module,t.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
 need("target.header_graph."+t.module,eq(t.imports,P.graph[t.module]));
}
for(const [m,deps]of Object.entries(B.graph))need("inherited.graph.literal."+m,eq(deps,P.graph[m]));
const order=P.topological_order,pos=new Map(order.map((x,i)=>[x,i]));
need("graph.topological_exact_set",order.length===128&&pos.size===128&&eq([...pos.keys()].sort(),Object.keys(P.graph).sort()));
let edges=0;
for(const [m,deps]of Object.entries(P.graph)){
 need("graph.dependencies_unique."+m,new Set(deps).size===deps.length);
 for(const d of deps){if(P.standard_roots.includes(d))continue;edges++;need("graph.edge."+m+" -> "+d,pos.has(d)&&pos.get(d)<pos.get(m));}
}
need("graph.project_edge_count",edges===197);
function reach(m){const done=new Set(),active=new Set();function f(v){if(P.standard_roots.includes(v)||done.has(v))return;if(active.has(v)||!P.graph[v])throw Error("Invalid graph "+v);active.add(v);for(const d of P.graph[v])f(d);active.delete(v);done.add(v);}f(m);return [...done].sort();}
for(const t of P.targets){
 const actual=reach(t.module),r=P.minimal_target_closures[t.module],p=actual.filter(m=>P.providers[m]).length,q=actual.filter(m=>P.pending_providers[m]).length;
 need("graph.minimal."+t.module,eq(actual,[...r.modules].sort())&&actual.length===r.node_count&&p===r.provider_count&&q===r.pending_count&&actual.length-p-q===r.target_count);
}
need("graph.core_minimal",reach(P.targets[0].module).length===125&&P.minimal_target_closures[P.targets[0].module].pending_count===0);
need("graph.thin_minimal",reach(P.targets[1].module).length===128&&P.minimal_target_closures[P.targets[1].module].pending_count===2);
need("source.core.imports",eq(L.imports(C),P.targets[0].imports));
need("source.thin.imports",eq(L.imports(T),P.targets[1].imports));
for(const api of I.api_refs){
 pinned("API.full_source."+api.key,api);
 need("API.source_plan."+api.key,eq(tuple(api.pin),tuple(all[api.module].source)));
 need("API.imports."+api.key,eq(L.imports(api.content),P.graph[api.module]));
 for(const a of api.apis){
  const candidates=L.declarations(api.content).filter(d=>d.name===a.name);
  need("API.actual_header."+api.key+"."+a.name,candidates.some(d=>nEq(d.header.replace(/^(?:(?:private|protected)\s+)+/,""),a.header)));
  need("API.private_status."+api.key+"."+a.name,candidates.some(d=>d.modifiers.includes("private")===a.private));
 }
}


const fixture="def P (n : Nat) : Prop := n=0\n\nprivate theorem hidden (n : Nat) : n=n := by rfl\n\nprotected theorem visible : True := by trivial\n";
need("parser.private_boundary_fixture",L.decl(fixture,"P").body==="n=0"&&L.decl(fixture,"hidden").modifiers.includes("private")&&L.decl(fixture,"visible").modifiers.includes("protected"));
const expectedModules=[
 {key:"core",module:"P196.Direct196Overflow.BThreeZeroEighteenSixTenReturn",theorems:["previous_three_zero_eighteen_six_ten","actual_three_zero_eighteen_six_ten_sixth_le_nine"],definitions:["ThreeZeroEighteenSixTenEarlierAt"]},
 {key:"thin",module:"P196.Direct196Overflow.BThirteenFiveNineFifteenAZeroReturn",theorems:["refine_thirteen_five_nine_fifteen_a_zero","previous_thirteen_five_nine_fifteen_a_zero"],definitions:["TwelveSecondThirteenNineThreeZeroAt","ThirteenFiveNineFifteenAZeroAt"]}
];
const contract_summary=[];
for(const m of expectedModules){
 const source=get(m.key+"Source"),audit=get(m.key+"Audit"),imp=get(m.key+"ImportedAudit"),contracts=JSON.parse(get(m.key+"Contracts")),target=P.targets.find(x=>x.module===m.module),ds=L.declarations(source);
 const publicTh=ds.filter(d=>d.kind==="theorem"&&!d.modifiers.includes("private")),publicDef=ds.filter(d=>d.kind==="def"&&!d.modifiers.includes("private"));
 need("contracts.public_theorems."+m.key,eq(publicTh.map(x=>x.name),m.theorems));
 need("contracts.public_definitions."+m.key,eq(publicDef.map(x=>x.name),m.definitions));
 need("contracts.counts."+m.key,contracts.full_theorems===m.theorems.length&&contracts.predicate_bodies===m.definitions.length&&target.full_theorems===m.theorems.length&&target.predicate_bodies===m.definitions.length);
 need("contracts.module."+m.key,contracts.module===m.module);
 for(const [k,field]of [["Source","source"],["Audit","audit"],["ImportedAudit","imported_audit"]]){
  need("contracts.pin."+m.key+"."+field,eq(tuple(contracts[field]),H.pin(get(m.key+k))));
  need("plan.target_pin."+m.key+"."+field,eq(tuple(target[field]),H.pin(get(m.key+k))));
 }
 need("audit.no_embedded_declarations."+m.key,!/^(?:(?:private|protected)\s+)*(?:theorem|def|lemma|axiom)\s/m.test(L.mask(audit)));
 need("audit.example_count."+m.key,(L.mask(audit).match(/^example\b/gm)||[]).length===m.theorems.length+m.definitions.length);
 need("audit.import."+m.key,eq(L.imports(audit),[m.module])&&eq(L.imports(imp),[m.module]));
 const fullNames=[...target.theorem_endpoints,...target.definition_endpoints];
 need("audit.exact_queries."+m.key,eq(L.prints(source),fullNames)&&eq(L.prints(audit),fullNames)&&eq(L.prints(imp),fullNames));
 need("source.no_holes_or_added_axioms."+m.key,!/\b(?:sorry|admit|native_decide|sorryAx)\b|^axiom\b|^unsafe\b|^#eval\b/m.test(L.mask(source)));
 need("source.strict_names."+m.key,/^set_option autoImplicit false$/m.test(source));
 for(const name of m.theorems){
  const d=L.decl(source,name),ct=contracts.theorems.find(x=>x.name===name),old=L.decl(original(m.key+"Source"),name);
  need("type.source_contract."+name,nEq(d.signature,ct.type));
  need("type.original_preserved."+name,nEq(d.signature,old.signature));
  need("type.audit_complete."+name,L.norm(audit).includes(L.norm("example "+d.signature+" := _root_."+ct.qualified_name+" "+ct.args)));
  need("type.endpoint."+name,ct.qualified_name===m.module.replace(/^P196\./,"")+"."+name&&target.theorem_endpoints.includes(ct.qualified_name));
  contract_summary.push({name,signature:d.signature,args:ct.args});
 }
 for(const name of m.definitions){
  const d=L.decl(source,name),ct=contracts.definitions.find(x=>x.name===name),old=L.decl(original(m.key+"Source"),name),colon=L.outerIndex(d.signature,":"),params=d.signature.slice(0,colon);
  need("predicate.source_is_Prop."+name,L.norm(d.signature.slice(colon+1))==="Prop");
  need("predicate.parameters."+name,nEq(params,ct.parameters));
  need("predicate.source_contract."+name,nEq(d.body,ct.body));
  need("predicate.original_preserved."+name,d.body===old.body&&d.signature===old.signature);
  need("predicate.audit_complete."+name,L.norm(audit).includes(L.norm("example "+params+" : "+name+" "+ct.args+" = ("+d.body+") := rfl")));
  need("predicate.endpoint."+name,ct.qualified_name===m.module.replace(/^P196\./,"")+"."+name&&target.definition_endpoints.includes(ct.qualified_name));
 }
}
const repairPairs=[
 ["core","    by_contra small","    apply Classical.byContradiction\n    intro small"],
 ["thin","    by_contra nonzero","    apply Classical.byContradiction\n    intro nonzero"]
];
for(const [k,old,newText]of repairPairs){
 need("A0-TACTIC-01.forward."+k,original(k+"Source").split(old).length===2&&original(k+"Source").replace(old,newText)===get(k+"Source"));
 need("A0-TACTIC-01.inverse."+k,get(k+"Source").replace(newText,old)===original(k+"Source"));
 need("A0-TACTIC-01.no_bare_tactic."+k,!/\bby_contra\b/.test(L.mask(get(k+"Source"))));
}
need("A0-TACTIC-01.official_supported_form",I.official_tactics.FalseOrByContra.content.includes("(tactic| false_or_by_contra)")&&!/syntax[^\n]*"by_contra"/.test(I.official_tactics.InitTactics.content));
need("A0-AUDIT-02.historical_defect_preserved",/^private theorem refine_twelve_same_rows/m.test(original("thinAudit"))&&JSON.parse(original("thinContracts")).definitions[0].body.includes("private theorem refine_twelve_same_rows"));
need("A0-AUDIT-02.selected_private_helper_excluded",!/^private theorem refine_twelve_same_rows/m.test(get("thinAudit"))&&!JSON.parse(get("thinContracts")).definitions[0].body.includes("private theorem"));
need("A0-AUDIT-02.inverse_metadata_uncontaminated",!get("inverse").includes("private theorem refine_twelve_same_rows"));


const refs=Object.fromEntries(I.api_refs.map(x=>[x.key,x]));
const inv=JSON.parse(get("inverse"));
const corePred=L.decl(C,"ThreeZeroEighteenSixTenEarlierAt");
const coreE=L.existential(corePred.body),coreFields=L.splitTop(coreE.body,"∧").map(L.trimMasked);
const coreProof=L.decl(C,"previous_three_zero_eighteen_six_ten").body;
const tupleStart=coreProof.lastIndexOf("exact ⟨can,head,");
const tupleText=coreProof.slice(tupleStart+"exact ".length).trim();
const tupleFields=L.splitTop(tupleText.slice(1,-1),",").map(L.trimMasked);
need("core.constructor_field_count",coreFields.length===71&&tupleFields.length===84&&I.core_constructor_fields.length===71);
for(let j=0;j<71;j++){
 need("core.field."+j,nEq(coreFields[j],I.core_constructor_fields[j].type));
 need("core.constructor."+j,nEq(tupleFields[j+13],I.core_constructor_fields[j].proof));
}
const parentTen=L.decl(refs.ten.content,"TenEighteenEarlierAt"),tenE=L.existential(parentTen.body);
function substitute(s,values){return s.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,x=>Object.prototype.hasOwnProperty.call(values,x)?values[x]:x);}
const alpha=substitute(tenE.body,{r:"cRow",R:"H",d:"bRow",n:"J",t:"(t-2)",z:"1"}).replace(/\bFiveNineEarlierAt\b/g,"_root_.Direct196Overflow.BTenEighteenZeroNineReturn.FiveNineEarlierAt");
const preservedC=coreFields.find(x=>L.norm(x).startsWith("(Canonical(orbit196((t-2)-1))cRowH"));
need("core.accepted_C_whole",!!preservedC&&nEq(L.unparen(preservedC),alpha));
need("core.inverse_original_C",nEq(tenE.body,inv.accepted_ten_inner.original));
need("core.inverse_selected_C",!!preservedC&&nEq(L.unparen(preservedC),inv.accepted_ten_inner.selected));
need("core.accepted_C_same_witness",/have originalC := bodyC/.test(C)&&/rcases bodyC with ⟨canC,adC,sameC,_roomH5,nextC,mapsC,zeroC,_headC3,_restC⟩/.test(C)&&tupleFields.includes("originalC"));
const W1=L.decl(refs.frozenW.content,"TwelveSecondThirteenNineEarlierAt"),W2=L.decl(refs.frozenW.content,"ThirteenFiveNineFifteenTwoPredecessorsAt"),old135=L.decl(refs.old135915.content,"ThirteenFiveNineFifteenEarlierAt");
const oldWE=L.existential(W1.body),oldW2E=L.existential(W2.body),old135E=L.existential(old135.body);
const newW=L.existential(L.decl(T,"TwelveSecondThirteenNineThreeZeroAt").body);
const newMain=L.existential(L.decl(T,"ThirteenFiveNineFifteenAZeroAt").body);
const nwParts=L.splitTop(newW.body,"∧"),nmParts=L.splitTop(newMain.body,"∧"),oldOuterParts=L.splitTop(oldW2E.body,"∧");
need("thin.W_outer_literal",newW.prefix===oldWE.prefix&&newW.binders===oldWE.binders);
need("thin.W_entire_inner_literal",L.unparen(nwParts[0])===L.trimMasked(oldWE.body)&&nwParts.length===2);
need("thin.W_appended_same_rR",nEq(nwParts[1],"(a=0 → _root_.Direct196Overflow.BThreeZeroEighteenSixTenReturn.ThreeZeroEighteenSixTenEarlierAt (t-2) R z)"));
need("thin.main_outer_literal",newMain.prefix===oldW2E.prefix&&newMain.binders===oldW2E.binders);
need("thin.main_original_body_literal",L.unparen(nmParts[0])===L.unparen(oldOuterParts[0])&&L.unparen(nmParts[0])===L.trimMasked(old135E.body));
need("thin.main_appended_same_W",nmParts.length===3&&nEq(nmParts[1],"TwelveSecondThirteenNineThreeZeroAt (t-3) W a u w")&&nEq(nmParts[2],"(a=0 → u=0)"));
const oldFields=L.splitTop(old135E.body,"∧").map(L.trimMasked);
need("thin.86_original_fields",oldFields.length===86&&I.binding_names.oldNames.length===86);
for(let j=0;j<86;j++)need("thin.original_field."+j,nEq(oldFields[j],inv.original135915_inner.fields[j]));
need("thin.inverse.W_literal",nEq(inv.frozen_W_inner.original,oldWE.body)&&inv.frozen_W_inner.original===inv.frozen_W_inner.selected);
need("thin.inverse.old135915_literal",nEq(inv.original135915_inner.body,old135E.body));
need("thin.inverse.outer_selected",nEq(inv.thin_definition_inverse.selected,L.decl(T,"ThirteenFiveNineFifteenAZeroAt").text));
const thinProof=L.decl(T,"refine_thirteen_five_nine_fifteen_a_zero").body;
const oldObtain=/obtain ⟨([^⟩]+)⟩ := oldBody/.exec(thinProof);
const oldNames=oldObtain?oldObtain[1].split(",").map(x=>x.trim()):[];
need("thin.86_unpack_exact",eq(oldNames,I.binding_names.oldNames));
for(const [name,expected]of Object.entries(I.expected_old_bindings))need("thin.named_old_field."+name,nEq(oldFields[oldNames.indexOf(name)],expected));
const wFields=L.splitTop(oldWE.body,"∧").map(L.trimMasked);
const helper=L.decl(T,"refine_twelve_same_rows").body;
const helperNames=/obtain ⟨([^⟩]+)⟩ := body/.exec(helper)[1].split(",").map(x=>x.trim());
need("thin.W_shared_unpack",helperNames.length===37&&eq(helperNames.slice(0,-1),I.binding_names.sharedNames)&&helperNames.at(-1)==="modes");
const modeArms=L.splitTop(L.unparen(wFields.at(-1)),"∨");
const ngFields=L.splitTop(L.unparen(modeArms[0]),"∧").map(L.trimMasked);
need("thin.W_modes_both_retained",modeArms.length===2&&ngFields.length===22&&L.norm(modeArms[1]).startsWith("(a=1∧"));
const helperNg=/obtain ⟨([^⟩]+)⟩ := ng/.exec(helper)[1].split(",").map(x=>x.trim());
need("thin.W_ng_unpack",eq(helperNg,I.binding_names.ngNames)&&helperNg.length===ngFields.length);
need("thin.W_private_call_room",nEq(wFields[helperNames.indexOf("roomR")],"9≤R")&&nEq(wFields[helperNames.indexOf("canR")],"Canonical (orbit 196 (t-2)) z R")&&nEq(ngFields[helperNg.indexOf("headR")],"wordPrefix (columnSum z R) 5=[3,3*a,18-15*a,6+3*a*b-2*a,10+5*a-10*a*b]"));
const secondNames=/obtain ⟨([^⟩]+)⟩ := body/.exec(thinProof)[1].split(",").map(x=>x.trim());
const secondNg=/obtain ⟨([^⟩]+)⟩ := ng/.exec(thinProof)[1].split(",").map(x=>x.trim());
need("thin.second_unpack_shared",eq(secondNames.slice(0,-1),I.binding_names.shared2)&&secondNames.at(-1)==="modes");
need("thin.second_unpack_ng",eq(secondNg,I.binding_names.ng2));
need("thin.same_q_sixth",nEq(wFields[secondNames.indexOf("sixthQ")],"columnSum d n 5=(columnSum y K 5+a)%10+(columnSum y K 5+carry (columnSum y K) (K-6))%10"));
need("thin.same_r_sixth",nEq(ngFields[secondNg.indexOf("sixthR")],"columnSum y K 5=(columnSum z R 5+(1-a*b))%10+(columnSum z R 5+carry (columnSum z R) (R-6))%10"));
need("thin.same_r_reverse",nEq(ngFields[secondNg.indexOf("reverseR6")],"SevenColumn.carry (columnSum z R 5) (carry (columnSum z R) (R-6))=u"));
need("thin.same_original_w_refinement",thinProof.includes("refine_twelve_same_rows (t-3) W a u w continuation"));
need("thin.retained_constructors",helper.includes("y,K,b,z,R,retained,?_")&&thinProof.includes("exact ⟨can,head,ubit,width,clock,y,K,z,R,w,W,a,k,retained,refined,selected⟩"));


const repair=JSON.parse(I.audit_repair.content),removed=repair.audit_change.exact_deleted_suffix;
need("A0-AUDIT-02.exact_deletion",original("thinAudit").split(removed).length===2&&original("thinAudit").replace(removed,"")===get("thinAudit")&&H.utf8(removed).length===1229);
need("A0-AUDIT-02.exact_inverse",get("thinAudit").replace(repair.audit_change.selected_body,repair.audit_change.original_body)===original("thinAudit"));
const expectedCoreContract=JSON.parse(original("coreContracts"));expectedCoreContract.source=H.pin(C);
const expectedThinContract=JSON.parse(original("thinContracts"));expectedThinContract.source=H.pin(T);expectedThinContract.audit=H.pin(get("thinAudit"));expectedThinContract.definitions[0].body=L.decl(T,"TwelveSecondThirteenNineThreeZeroAt").body;
need("contracts.core_change_only_source",eq(expectedCoreContract,JSON.parse(get("coreContracts"))));
need("contracts.thin_change_only_declared",eq(expectedThinContract,JSON.parse(get("thinContracts"))));
const expectedPlan=JSON.parse(original("plan"));expectedPlan.targets[0].source=H.pin(C);expectedPlan.targets[1].source=H.pin(T);expectedPlan.targets[1].audit=H.pin(get("thinAudit"));
need("plan.exact_repair_only",eq(expectedPlan,P));
need("inverse.entire_body_unchanged",get("inverse")===original("inverse"));
const selectedPins={coreSource:"3c9a58a9b06971dcd8228fa4a5c798704f44dbde",thinSource:"7ba96a479c1d4178632f7a5fba9222a56cdbe78e",coreAudit:"942bdfa9713fee7737aa48dfbc1cfca6d661ba2a",thinAudit:"ce0d0b65beacc652bcd4dc11fd24a2aebf70d363",plan:"094a857edf8bf664f1e303d773836c9d798ae499"};
for(const[k,p]of Object.entries(selectedPins))need("selection.exact."+k,H.pin(get(k)).git_blob===p);
const keySnippets=[
 ["width5_reflection","have width5 : n=5 := by omega\n    have reflected := ad.2.2.2.1 0 (by omega)\n    rw [show n-1-0=4 by omega,current0,current4] at reflected"],
 ["own_clock","actual_width_four_positive t n d (by omega) can"],
 ["same_first_row","ZeroGapASecondActual.previous_columns t n d positive can"],
 ["first_NG_mode","short_forward_nongrowing 3 [0,18,6,10] (by decide) (by decide)\n      growing_three_zero_impossible qa K adA (by simpa using roomK) imageA"],
 ["same_second_row","actual_head_one_growing_predecessor (t-1) K aRow\n      (by omega) (by omega) canA firstA"],
 ["same_second_time","have timeB : (t-1)-1=t-2 := by omega"],
 ["accepted_third_row","_root_.Direct196Overflow.BTenEighteenZeroNineReturn.previous_ten_eighteen_zero_or_nine\n    (t-2) J 1 bRow (by decide) canB headB3"],
 ["derived_J_width","have roomJ6 : 6≤J := conditionalRoom rfl"],
 ["real_A_reverse","(folded_carry_transition qa K 5 (by omega) adA.2.2.2.1).2"],
 ["real_B_reverse","(folded_carry_transition qb J 5 (by omega) adB.2.2.2.1).2"],
 ["real_C_reverse","(folded_carry_transition qc H 5 (by omega) adC.2.2.2.1).2"],
 ["bound_only_same_rows","sixth_bound_scalar (qa 5) (qb 5) v h (carry qa (K-6)) (current 5)\n      vbit hbit af6bit sixthB reverseA6 sixthA"]
];
for(const[id,s]of keySnippets)need("physical."+id,L.norm(C).includes(L.norm(s)));
const terminalFields=[
 "SevenColumn.carry 4 1=0",
 "SevenColumn.carry (1+9*v) h=v",
 "SevenColumn.carry (10+4*v) v=1",
 "columnSum d n 5=(columnSum aRow K 5)%10+(columnSum aRow K 5+carry (columnSum aRow K) (K-6))%10",
 "SevenColumn.carry (columnSum aRow K 5) (carry (columnSum aRow K) (K-6))=1",
 "columnSum aRow K 5=(columnSum bRow J 5+v)%10+(1+9*v+h)%10",
 "SevenColumn.carry (columnSum bRow J 5) (carry (columnSum bRow J) (J-6))=h",
 "columnSum bRow J 5=(columnSum cRow H 5+1)%10+(columnSum cRow H 5+carry (columnSum cRow H) (H-6))%10",
 "SevenColumn.carry (columnSum cRow H 5) (carry (columnSum cRow H) (H-6))=v"
];
for(let j=0;j<terminalFields.length;j++)need("physical.retained_boundary."+j,coreFields.some(f=>nEq(f,terminalFields[j])));
const aliasLists={Ten:[...new Set([...C.matchAll(/reuseR3018Ten\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]))],Last:[...new Set([...C.matchAll(/reuseR3018Last\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]))]};
for(const [which,key]of [["Ten","ten"],["Last","lastRows"]])for(const name of aliasLists[which])need("API.private_alias."+which+"."+name,refs[key].apis.some(a=>a.name===name&&a.private));
need("API.private_alias_modules",C.includes("let supplier := \u0060P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&C.includes("let space := \u0060Direct196Overflow.BTenEighteenZeroNineReturn")&&C.includes("let supplier := \u0060P196.Actual196TwoFourteenOuterLastRows")&&C.includes("let space := \u0060Actual196TwoFourteenOuterAncestry"));
need("source.first_18_cell_local",L.norm(C).includes(L.norm("have cell2 := reuseR3018Ten[ng_cell] q K 2 1 0 18"))&&L.norm(C).includes(L.norm("have special : q 2=8 ∧ carry q 3=0 ∧ carry q (K-3)=1")));
need("source.neutral_nine_accepted",L.norm(C).includes(L.norm("reuseR3018Ten[nongrowing_ten_eighteen_ports] q K 1 ad")));
need("source.both_v_branches",L.decl(C,"ten_last_two_ports").body.includes("rcases (show v=0 ∨ v=1 by omega) with rfl | rfl"));
need("thin.growing_a1_guard",helper.includes("obtain ⟨aOne,_rest⟩ := growing")&&thinProof.includes("obtain ⟨aOne,_rest⟩ := growing"));
need("thin.same_sixth_contradiction",thinProof.includes("incoming.2.2.2.2.1")&&thinProof.includes("have rNine : columnSum rRow S 5=9")&&thinProof.includes("have rFarOne : carry (columnSum rRow S) (S-6)=1")&&thinProof.includes("have qZero : columnSum qRow Q 5=0")&&thinProof.includes("have wSmall : columnSum w W 5≤1")&&thinProof.includes("have zSmall : columnSum z R 5≤5")&&thinProof.includes("simpa only [SevenColumn.carry,uOne] using oldReverseZ"));
need("scope.no_new_public_time_guard",contract_summary.every(x=>!/\((?:clock|late|time)\s*:/.test(x.signature)));
need("scope.no_local_diagnostic_execution",I.operations.native_actions===0&&I.operations.provider_replays===0&&I.operations.local_enumerations===0);
return {
 schema:"p196.a0.distinct-source-review-results.v1",
 status:checks.every(x=>x.ok)?"SOURCE_API_CHECKS_PASS_NOT_NATIVE":"SOURCE_API_CHECKS_HAVE_FINDINGS",
 passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,
 selected:Object.fromEntries(Object.entries(selectedPins).map(([k])=>[k,H.pin(get(k))])),
 scope:{public_theorems:4,predicate_bodies:3,actual_API_sources:I.api_refs.length,consulted_API_headers:I.api_refs.reduce((n,a)=>n+a.apis.length,0),providers:124,pending_parents:2,targets:2,nodes:128,project_edges:197,old_fields:oldFields.length,core_constructor_fields:coreFields.length},
 contracts:contract_summary,
 qualifications:[
  "JavaScript source, exact-byte, full-type, predicate, binding and graph checks only; no Lean elaboration or official checker was executed.",
  "Original A0-TACTIC-01 and A0-AUDIT-02 findings are preserved and checked against the selected exact successors.",
  "Existing accepted authority remains literal at its original per-record scope; pending parents and new targets remain uncompiled.",
  "Prior W whole-source review is reused with reviewer-role disclosure; no old provider proof, graph search or 96-profile enumeration was replayed."
 ],
 operations:I.operations
};
