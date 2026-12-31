// Independent JavaScript DATA/type/argument checks only. No Lean or Python execution.
function thirdCoreChecks(I,H){
 const out=[],ck=(name,pass)=>out.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g," ").trim();
 const C=I.complete,D=I.delta,A=I.api,J=I.additive;
 const files=Object.fromEntries(C.records.map(r=>[r.path,r]));
 for(const r of C.records)ck("carrier_member:"+r.path,eq(H.ident(r.body),r.identity));
 for(const p of D.operations){
  const s=p.span;ck(p.path+":before_identity",eq(H.ident(p.before_body),p.before));ck(p.path+":after_identity",eq(H.ident(p.after_body),p.after));
  ck(p.path+":precise_old_span",p.before_body.slice(s.offset,s.offset+s.before.length)===s.before);
  ck(p.path+":forward",p.before_body.slice(0,s.offset)+s.after+p.before_body.slice(s.offset+s.before.length)===p.after_body);
  ck(p.path+":inverse",p.after_body.slice(0,s.offset)+s.before+p.after_body.slice(s.offset+s.after.length)===p.before_body);
  ck(p.path+":namespace_only",s.after===s.before+" SevenColumnProjection"&&p.after.bytes-p.before.bytes===22);
  ck(p.path+":selected_body",files[p.path].body===p.after_body);
 }
 for(const p of J.files){ck(p.path+":additive_before_empty",p.before==="");ck(p.path+":additive_after_identity",eq(H.ident(p.after),p.after_identity));ck(p.path+":additive_body",files[p.path].body===p.after);}
 const entries=[...A.imported,...A.public];
 for(const e of entries){
  const owner=e.source?I.owners[e.source.git_blob]:I.source;
  ck(e.name+":literal_owner_declaration",owner.includes(e.declaration));
  ck(e.name+":literal_audit_assertion",I.audit.includes(e.assertion));
  ck(e.name+":single_query",(I.audit.match(new RegExp("^#print axioms "+e.name.replaceAll(".","\\.")+"$","gm"))||[]).length===1);
 }
 ck("source:full_public_inventory",eq([...I.source.matchAll(/^(?:def|theorem) (\S+)/gm)].map(x=>x[1]),A.public.map(x=>x.name.split(".").at(-1))));
 ck("audit:full_query_order",eq([...I.audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),entries.map(x=>x.name)));
 ck("audit:full23_examples",(I.audit.match(/^example\b/gm)||[]).length===23);
 ck("audit:total129_declared_arguments",entries.reduce((n,e)=>n+e.arity,0)===129);
 ck("public:total20",A.public.reduce((n,e)=>n+e.arity,0)===20);
 ck("imported:total109",A.imported.reduce((n,e)=>n+e.arity,0)===109);
 for(const pin of I.ownerPins)ck("owner_pin:"+pin.git_blob,eq(H.ident(I.owners[pin.git_blob]),pin));
 ck("projection:complete_old_contraction_literal",I.source.includes(J.old_contraction_result));
 ck("projection:complete_old_cover_literal",I.source.includes(J.old_cover_result));
 const c=A.imported.find(x=>x.name.endsWith(".retain_existing_one_next")),v=A.imported.find(x=>x.name.endsWith(".retain_same_actual_third_cover"));
 ck("projection:old_contraction_owner_conclusion",c.header.includes(J.old_contraction_result));
 ck("projection:old_cover_owner_conclusion",v.header.includes(J.old_cover_result));
 ck("join:one_extractor_call",(I.source.match(/retain_existing_one_next t P d p g ht old coupledStart/g)||[]).length===1);
 ck("join:no_second_actual_cover_call",!I.source.includes("retain_same_actual_third_cover"));
 ck("join:no_canonical_replacement",!I.source.includes("previous_columns")&&!I.source.includes("numeric196_width_bounds")&&!I.source.includes("canonical_unique"));
 ck("join:internal_width","have hP : 5 ≤ P := fourth.2.2.1"&&I.source.includes("have hP : 5 ≤ P := fourth.2.2.1")&&I.source.includes("have width : P = W + 1 := coupled.1")&&I.source.includes("have hW : 4 ≤ W := by omega"));
 ck("join:same_history_call",I.source.includes("actual_12117117_ancestry (t - 5) W w (by omega) hw hPrefix hq (oneNext hq).1"));
 ck("join:full_parent_first",I.source.includes("refine ⟨retained, fourth, start, coupledStart,\n    w, W, hw, stepw, map, surviving, membership, digits, coupled, oneNext, ?_⟩"));
 ck("join:five_branches",I.source.includes("rcases branches with h1 | h10 | h6 | h15 | h18"));
 ck("join:direct_imports",eq([...I.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryActualOneNextContraction","P196.Direct196Nongrowth.TwoEntryGrowingThirdCoverActual","P196.Direct196Nongrowth.TwoEntryActualSeventeenAncestry"]));
 ck("join:no_unsafe_proof_escape",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bnative_decide\b/.test(I.source));
 return out;
}

function thirdApiChecks(I){
 const out=[],ck=(name,pass)=>out.push({name,pass:!!pass}),ws=s=>s.replace(/\s+/g," ").trim();
 function assign(s){let d=0;for(let i=0;i<s.length-1;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(d===0&&s.slice(i,i+2)===":=")return i;}return -1;}
 function params(s,example=false){const m=example?s.match(/^example\b/):s.match(/^(?:def|theorem|structure) \S+/);if(!m)throw Error("declaration prefix");let i=m[0].length,names=[],groups=[];while(i<s.length){while(/\s/.test(s[i]||""))i++;if(s[i]===":")return{names,groups,tail:s.slice(i+1,assign(s)>=0?assign(s):undefined).trim()};if(!"({[".includes(s[i]))throw Error("binder prefix at "+s.slice(i,i+40));const begin=i;let d=0;do{if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;i++;}while(d>0&&i<s.length);const group=s.slice(begin+1,i-1);let j=0,depth=0;for(;j<group.length;j++){if("([{".includes(group[j]))depth++;if(")]}".includes(group[j]))depth--;if(group[j]===":"&&depth===0)break;}if(j===group.length)throw Error("binder colon");names.push(...group.slice(0,j).trim().split(/\s+/));groups.push(group);}throw Error("No declaration result");}
 const es=[...I.api.imported,...I.api.public];
 for(const e of es){
  const p=params(e.declaration),a=params(e.assertion,true);
  ck(e.name+":arity_from_declaration",p.names.length===e.arity);
  ck(e.name+":all_binders_in_audit",JSON.stringify(p.groups.map(ws))===JSON.stringify(a.groups.map(ws)));
  if(e.kind==="theorem_full_type"||e.header){
   ck(e.name+":full_conclusion",ws(p.tail)===ws(a.tail));
   ck(e.name+":ordered_arguments",e.args===p.names.join(" "));
   ck(e.name+":direct_public_application",ws(e.assertion.slice(assign(e.assertion)+2))===e.name+" "+e.args);
   ck(e.name+":literal_complete_header",e.declaration.slice(0,assign(e.declaration)).trim()===e.header);
  } else if(e.name.endsWith(".SameIncomingDigits")){
   ck(e.name+":structure_all_four_fields",["h.width","h.columns","h.carry_bounds","h.digits"].every(x=>e.assertion.includes(x))&&e.assertion.includes("exact ⟨hw, hc, hb, hd⟩"));
  } else if(e.name==="SevenColumnProjection.wordPrefix"){
   ck(e.name+":complete_function_body",ws(e.declaration.slice(assign(e.declaration)+2))==="segment q 0 k"&&ws(a.tail)==="SevenColumnProjection.wordPrefix q k = SevenColumnProjection.segment q 0 k");
  } else {
   const b=e.declaration.slice(assign(e.declaration)+2).trim(),rhs=a.tail.slice(a.tail.indexOf("↔")+1).trim();
   ck(e.name+":entire_definition_body",rhs.startsWith("(")&&rhs.endsWith(")")&&ws(rhs.slice(1,-1))===ws(b));
   ck(e.name+":Iff_rfl",ws(e.assertion.slice(assign(e.assertion)+2))==="Iff.rfl");
  }
 }
 const t=I.api.public.find(x=>x.name.endsWith(".retain_same_actual_branch_history"));
 ck("new_public:exact_nine_names",params(t.declaration).names.join(" ")==="t P d p g ht old fourth start");
 return out;
}

function thirdScopeChecks(I,refs){
 const out=[],ck=(name,pass)=>out.push({name,pass:!!pass}),M=Object.fromEntries(I.complete.records.map(x=>[x.path,x])),A=I.api;
 const supply=JSON.parse(M["review/ORIGINAL7_SAME_SUPPLY.json"].body),oldSupply=refs.originalSupply,orig=refs.original7;
 ck("original7:full_header_literal",orig.includes(supply.original_full7_header+" := by"));
 ck("original7:full_header_same_baseline",supply.original_full7_header===oldSupply.original7.full_header);
 ck("original7:retained_input_names",JSON.stringify(supply.pointwise_inputs)===JSON.stringify(["t","P","d","p","g","ht:110<=t","old:ActualGrowingCoupledPredecessor t P d p g","fourth:Next349FourthData P P (columnSum d P) p g","start:NineBandAt P g 3"]));
 ck("original7:literal_retained_ancestry",orig.includes(oldSupply.same_conditional_chain[1].literal_record));
 ck("original7:branch_conditions_retained",JSON.stringify(supply.unchanged_branch_conditions)===JSON.stringify(["existing k=2","incoming head13","oldest paired prefix[3,4,9]","existing lower reflected port of g at3 equals0","existing g3=9"]));
 const pub=M["audits/ActualThirdBranchHistory.full3-20.lean"].body,used=M["audits/ActualThirdBranchHistory.used20-109.lean"].body,full=I.audit;
 ck("audit:literal_imported_then_public_assembly",full===used+pub.slice(pub.indexOf("example")));
 ck("audit:public3_full",(pub.match(/^example\b/gm)||[]).length===3&&(pub.match(/^#print axioms /gm)||[]).length===3);
 ck("audit:imported20_full",(used.match(/^example\b/gm)||[]).length===20&&(used.match(/^#print axioms /gm)||[]).length===20);
 ck("audit:16_definition_structure_function_checks",A.imported.filter(x=>x.kind==="definition_or_structure_full_body").length+A.public.filter(x=>x.kind==="definition_full_body").length===16);
 ck("namespace:all_six_only_open_insertion",I.delta.operations.length===6&&I.delta.operations.every(x=>x.after_body.replace("open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection","open Lychrel196 DecimalDigits FoldedDecimal")===x.before_body));
 ck("peer:contraction_exact",refs.contractionPeer.selected.actual.git_blob==="3b29029097f37e4267aa3e3d0829469277e4aff3");
 ck("peer:cover_exact",refs.coverPeer.candidate.git_blob==="23d997d38d3bbdcb28fd9db4d5b79ac1c4091673");
 return out;
}
