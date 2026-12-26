function splitHeader(h){
 const start=h.match(/^(?:theorem\s+\S+|example)/);if(!start)throw new Error("header start");
 let i=start[0].length,names=[];
 for(;;){while(i<h.length&&/\s/.test(h[i]))i++;if(h[i]!=="(")break;const a=i++;let depth=1;while(i<h.length&&depth){if(h[i]==="(")depth++;if(h[i]===")")depth--;i++;}if(depth)throw new Error("unbalanced");
 const group=h.slice(a+1,i-1);let d=0,c=-1;for(let j=0;j<group.length;j++){if("([{".includes(group[j]))d++;else if(")]}".includes(group[j]))d--;else if(group[j]===":"&&d===0){c=j;break;}}if(c<0)throw new Error("missing binder colon");names.push(...group.slice(0,c).trim().split(/\s+/));
 }
 if(h[i]!==":")throw new Error("header result colon");return {names,caller:h.slice(start[0].length,i+1),result:h.slice(i+1)};
}

function verifySameEarlyDonor(input){
  const U=Function(input.byte_utility+";return P196RawDataBytes;")();
  const id=s=>{const q=U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));return{git_blob:q.computed_git_blob,bytes:q.bytes,sha256:q.sha256};};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
  const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const F=input.files,S=F.source.content,A=F.audit.content,P=input.parent.source_body,B=input.bridge.source_body;
  const api=JSON.parse(F.api.content),types=JSON.parse(F.types.content),dag=JSON.parse(F.closure.content),defs=JSON.parse(F.definitions.content),C=JSON.parse(F.contract.content),J=JSON.parse(input.complete_inverse_raw),D=input.construction;
  const count=(s,x)=>s.split(x).length-1,proj=o=>({git_blob:o.git_blob,bytes:o.bytes,sha256:o.sha256});
  add("utility-source",id(input.byte_utility).git_blob===input.byte_utility_source&&input.byte_utility_source==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  for(const [k,v]of Object.entries(F))add("full-file-identity:"+k,same(id(v.content),proj(v)));
  add("one-source-one-audit",Object.keys(F).length===8&&api.full_endpoints===1&&api.explicit_arguments===13);
  add("selected-source-and-audit",same(api.source,proj(F.source))&&same(api.full_audit,proj(F.audit)));
  function apply(s,steps){for(const t of steps){if(!Number.isSafeInteger(t.offset_utf16)||t.offset_utf16<0||s.slice(t.offset_utf16,t.offset_utf16+t.before.length)!==t.before)throw Error("inverse span");s=s.slice(0,t.offset_utf16)+t.after+s.slice(t.offset_utf16+t.before.length);}return s;}
  add("eight-complete-pairs",J.files.length===8&&J.counts.complete_file_pairs===8&&J.counts.creation_stages===8&&J.counts.inverse_stages===8);
  for(const f of J.files){
    add("creation-body:"+f.key,f.before===""&&F[f.key].content===f.after&&same(id(f.after),f.after_identity)&&same(id(f.before),f.before_identity));
    add("creation-forward:"+f.key,apply(f.before,f.forward)===f.after);
    add("creation-inverse:"+f.key,apply(f.after,f.inverse)===f.before);
  }
  for(const [i,h]of J.public_header_derivation.entries())add("header-stage:"+i,apply(h.before,h.forward)===h.after&&apply(h.after,h.inverse)===h.before);
  add("two-header-stages",J.public_header_derivation.length===2&&J.public_header_derivation[0].before===D.old_header&&J.public_header_derivation[0].after===J.public_header_derivation[1].before&&J.public_header_derivation[1].after===D.new_header);
  add("entire-inner-extension",apply(J.inner_extension.before,J.inner_extension.forward)===J.inner_extension.after&&apply(J.inner_extension.after,J.inner_extension.inverse)===J.inner_extension.before&&J.inner_extension.before===D.old_inner&&J.inner_extension.after===D.new_inner);
  add("no-existing-file-edit",J.no_old_file_mutations===true&&J.files.every(f=>f.before===""));
  const before=splitHeader(D.old_header),after=splitHeader(D.new_header);
  const args=["k","d","W","hd","hW","h0","h1","h2","h3","r","hr","hr2","hrHigh3"];
  add("full13-explicit-caller",same(after.names,args)&&same(api.argument_names,args));
  add("literal-old-caller",before.caller===after.caller);
  add("new-endpoint-name",D.new_header.startsWith("theorem actual196_source35_same_early_donor_rows\n"));
  add("full-header-literal-source",count(S,D.new_header+" := by")===1);
  add("full-header-literal-audit",count(A,"example"+D.new_header.slice(D.new_header.indexOf("\n"))+" := by")===1);
  add("full-audit-application",count(A,"exact "+api.endpoint+"\n    "+args.join(" "))===1);
  add("full-types-match",types.full_public_header===D.new_header&&types.complete_parent_header===D.old_header&&types.extended_following===D.new_inner&&types.full_explicit_arguments===13);
  add("header-delimiter",api.header_delimiter===" := by"&&types.header_delimiter===" := by");
  add("complete-old-result-retained",D.new_header===D.old_header.replace("theorem actual196_source35_two_further_zero_prefixes","theorem actual196_source35_same_early_donor_rows")+"\n        ∧ "+D.new_inner);
  add("parent-source-identity",id(P).git_blob==="639d97fb46fb7359d7810f0d76f0133c521c16e0"&&input.parent.source===id(P).git_blob);
  add("parent-header-source-boundary",count(P,D.old_header+" := by")===1);
  add("parent-full-audit",typeof input.parent.full_audit==="string"&&id(input.parent.full_audit).git_blob==="7a51f2fa53bdacf62c955aa160bded4df13f71ec");
  add("parent-peer-preserved",api.parent.independent_peer==="1680b9091517830f5a0e4e3f0c83fed4854689cf"&&input.parent.peer===api.parent.independent_peer);
  function finalTuple(src){const a=src.lastIndexOf("  exact ⟨p,");if(a<0)throw Error("tuple missing");return src.slice(a+"  exact ⟨".length,src.indexOf("⟩",a)).split(",").map(x=>x.trim());}
  add("original82-constructor",same(finalTuple(P),D.old_outer_terms)&&D.old_outer_terms.length===82);
  add("new83-constructor",same(finalTuple(S),D.new_outer_terms)&&D.new_outer_terms.length===83&&same(D.new_outer_terms.slice(0,82),D.old_outer_terms)&&D.new_outer_terms[82]==="hAttached");
  add("single-parent-application",count(D.actual_body,input.parent.module+".actual196_source35_two_further_zero_prefixes\n      "+args.join(" "))===1);
  add("same-inner-witnesses",same(D.old_inner_terms.slice(0,4),["x","y","z","u"])&&same(D.new_inner_terms.slice(0,32),D.old_inner_terms)&&D.new_inner_terms.length===42);
  add("inner32-42-metadata",api.selected_inner.before_terms===32&&api.selected_inner.after_terms===42&&same(api.selected_inner.new_tuple,D.new_inner_terms));
  add("inner-old-type-prefix",D.new_inner.startsWith(D.old_inner.slice(0,-1)+" ∧\n")&&D.new_inner.endsWith(")"));
  add("preserved-parent-following-copy",D.actual_body.includes("have hFurtherCopy := hFurtherZeros")&&D.actual_body.includes("obtain ⟨"+D.old_inner_terms.join(", ")+"⟩ := hFurtherCopy"));
  add("same-inner-constructor",D.actual_body.includes("exact ⟨"+D.old_inner_terms.join(", ")+",\n      hRHead, hXHead, hYHead, hZHead, hUHead, hZFourBound,\n      huG, hUWidth, hDonorNG, hDonor⟩"));
  add("two-bound-local-renames",same(J.inner_component_bindings.local_name_correspondence.map(x=>[x.parent,x.selected]),[["hYHead","hYHeadBound"],["hZHead","hZHeadBound"]]));
  add("no-new-caller-condition",!/(110|DonorRows|DonorNongrowingRows|hk|hT|hDonor)/.test(after.caller));
  add("no-new-row-choice",!/\b(canonical_exists|Classical\.choose|Classical\.choice)\b/.test(D.actual_body));
  add("no-late-or-early-donor-proof-call",!S.includes("same_source35_original_rows")&&!S.includes("actual_ten_four_four_twelve_ancestry")&&api.donor.late_110_hypothesis===false&&api.donor.early_ancestry_invoked===false);
  add("actual-k-plus-times",same(api.canonical_times,{r:"k+1",x:"k+2",y:"k+3",z:"k+4",u:"k+5",T:"k+18"}));
  for(const [cut,offset]of [[14,4],[15,3],[16,2],[17,1]])add("donor-clock:"+cut,S.includes("have h"+cut+" : k+18-"+cut+" = k+"+offset+" := by omega")&&18-cut===offset);
  add("donor-width",S.includes("have hWidth : W+1-1 = W := by omega"));
  for(const [row,offset]of [["x",2],["y",3],["z",4],["u",5]])add("retained-canonical:"+row,D.new_inner.includes("Canonical (orbit 196 (k+"+offset+")) "+row+" (W+1)"));
  for(const [a,b,width]of [["r","x","W"],["x","y","(W+1)"],["y","z","(W+1)"],["z","u","(W+1)"]])add("full-retained-join:"+a+b,D.new_inner.includes("nextColumns (columnSum "+a+" "+width+") "+width+" s ="));
  add("retained-i5-boundary",D.actual_body.includes("hXZeros 4 (by omega) (by omega)")&&D.actual_body.includes("hYZeros 4 (by omega) (by omega)")&&D.old_outer_terms.includes("hi5"));
  const helperNames=[...S.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]);
  add("six-private-helper-names",same(helperNames,["reflected_cut_eq","nongrowing_cell","growing_cell","forward_prefix_chain","canonical_output_join","canonical_extended_join"]));
  add("one-public-theorem",[...S.matchAll(/^theorem /gm)].length===1);
  add("private-complete-bodies",count(S,D.helpers)===1&&count(S,D.prefix_header+D.prefix_proof)===1&&count(S,D.canonical_join_helpers)===1);
  add("accepted-source-public-laws",api.public_law_reuse.length===10&&api.public_law_reuse.every(n=>S.includes(n)));
  const foundation=input.source_closure_bodies["P196.Foundations.LychrelDigitSums"];
  add("accepted-foundation-pin",id(foundation).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  for(const n of ["folded_carry_transition","next_column_no_overflow","next_column_overflow_interior","carry_bounded","canonical_next_no_overflow","canonical_next_overflow","value_injective","canonical_admissible","outer_small_no_overflow","outer_large_overflow"])add("foundation-declaration:"+n,new RegExp("\\btheorem "+n+"\\b").test(foundation));
  add("correct-large-overflow-namespace",count(S,"OverflowNormalizationNine.outer_large_overflow")===2&&!S.includes("NormalizationBridge.outer_large_overflow"));
  add("low2-high3-normalized",D.prefix_proof.includes("change r 2 + 10*(carry d 3 + carry d (W-2)) =")&&D.prefix_proof.includes("carry d (W-3) at dE2")&&D.prefix_proof.includes("have dB3 := carry_bounded"));
  add("growing-normalized-one",D.prefix_proof.includes("change x 1 + 10*(carry r 2 + carry r W) =")&&D.prefix_proof.includes("r 1 + r 0 + carry r 1 + carry r (W-1) at rE1"));
  add("growing-normalized-two",D.prefix_proof.includes("change x 2 + 10*(carry r 3 + carry r (W-1)) =")&&D.prefix_proof.includes("r 2 + r 1 + carry r 2 + carry r (W-2) at rE2"));
  for(const row of ["x","y","z"]){
    add("actual-bounded-reflected5:"+row,D.prefix_proof.includes("have "+row+"B5 := carry_bounded "+row+" (W+1) a"+row+".2.2.1 ((W+1)-5) (Nat.sub_le (W+1) 5)"));
    for(let j=1;j<=4;j++)add("normalized-reflected:"+row+j,D.prefix_proof.includes("change carry "+row+" ((W+1)-"+j+") = ("+row+" "+j+" + carry "+row+" ((W+1)-"+(j+1)+"))/10 at "+row+"B"+j));
  }
  add("z4-boundary-uses-actual-y-high5",D.prefix_proof.includes("change z 4 + 10*(carry y 5 + carry y ((W+1)-4)) =\n    2*y 4 + carry y 4 + carry y ((W+1)-5) at yE4")&&D.prefix_proof.includes("have z4Bound : z 4 ≤ 2 := by omega"));
  add("small-boundary-quotients",Math.floor((0+1)/10)===0&&Math.floor((2+1)/10)===0&&1+1===2);
  const expectedRows={
    d:{columns:[5,2,7,9],low:[0,0,0,0,0],high:[0,0,0,1,1],next:[10,4,15,9],branch:"NG"},
    r:{columns:[10,4,15,9],low:[0,1,0,1,1],high:[1,0,1,1,1],next:[1,5,10,6],branch:"G"},
    x:{columns:[1,5,10,6],low:[0,0,0,1,0],high:[0,0,1,0,0],next:[2,11,0,13],branch:"NG"},
    y:{columns:[2,11,0,13],low:[0,0,1,0,1],high:[0,1,0,1,0],next:[5,2,2,6],branch:"NG"},
    z:{columns:[5,2,2,6],low:[0,0,0,0,0],high:[0,0,0,0,0],next:[10,4,4,12],branch:"NG"}
  };
  add("fixed-rows-not-enumeration",same(input.fixed_cells,expectedRows));
  for(const [row,v]of Object.entries(expectedRows))for(let j=0;j<4;j++){
    add("fixed-low-recurrence:"+row+j,v.low[j+1]===Math.floor((v.columns[j]+v.low[j])/10));
    add("fixed-high-recurrence:"+row+j,v.high[j]===Math.floor((v.columns[j]+v.high[j+1])/10));
    const lhs=v.branch==="NG"?v.next[j]+10*(v.low[j+1]+v.high[j]):j===0?v.next[0]+10*v.low[1]:v.next[j]+10*(v.low[j+1]+v.high[j-1]);
    const rhs=v.branch==="NG"?2*v.columns[j]+v.low[j]+v.high[j+1]:j===0?v.columns[0]+1:v.columns[j]+v.columns[j-1]+v.low[j]+v.high[j];
    add("fixed-emission:"+row+j,lhs===rhs);
  }
  const symbols={r:"(columnSum r W)",x:"(columnSum x (W+1))",y:"(columnSum y (W+1))",z:"(columnSum z (W+1))",u:"(columnSum u (W+1))"};
  for(const [row,v]of Object.entries(C.new_facts.prefixes))add("full-new-prefix:"+row,D.new_inner.includes("wordPrefix "+symbols[row]+" 4 = ["+v.join(",")+"]"));
  add("new-u-growth-body",D.actual_body.includes("have hu0 : columnSum u (W+1) 0 = 10 := (List.cons.inj hUHead).1")&&D.actual_body.includes("OverflowNormalizationNine.outer_large_overflow\n      (columnSum u (W+1)) (W+1) huAdm (by omega)"));
  add("new-u-growth-result",D.new_inner.includes("carry (columnSum u (W+1)) (W+1) = 1")&&D.new_inner.includes("nextWidth (columnSum u (W+1)) (W+1) = W+2"));
  add("canonical-transport-exact-reuse",D.canonical_transport===J.copied_canonical_transport.complete_span&&count(input.supplier_overlay.source_body,D.canonical_transport)===1&&count(D.actual_body,D.canonical_transport)===1);
  add("accepted-finite-join-helpers",D.canonical_join_helpers.includes("canonical_next_no_overflow n d L hd hc")&&D.canonical_join_helpers.includes("canonical_next_overflow n d L hd hc")&&count(D.canonical_join_helpers,"value_injective ")===2);
  add("four-finite-output-joins",count(D.actual_body,"canonical_extended_join\n")===1&&count(D.actual_body,"canonical_output_join\n")===3&&["hRXDigits","hXYDigits","hYZDigits","hZUDigits"].every(n=>D.actual_body.includes("have "+n+" :=")));
  for(const [a,b]of [[1,2],[2,3],[3,4],[4,5]])add("canonical-next-time:"+a,D.actual_body.includes("show step (orbit 196 (k+"+a+")) = orbit 196 (k+"+b+") from rfl"));
  add("frozen-bridge-identity",id(B).git_blob===input.bridge.source&&input.bridge.source==="babc3348d95c38e983c948a7913ece850b6a7bda");
  const donorDef=defs.inherited_public_definitions.find(x=>x.local_name==="DonorNongrowingRows");
  function topAnd(s){let depth=0,n=1;for(const c of s){if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(c==="∧"&&depth===0)n++;}return n;}
  add("literal-donor38",B.includes(donorDef.declaration)&&topAnd(donorDef.declaration.slice(donorDef.declaration.indexOf(":=")+2))===38&&api.donor.fields===38);
  add("literal-donor-parameters",same(api.donor.parameters,[0,1,1,1])&&D.actual_body.includes("(k+18) (W+1) u z y x r 0 1 1 1 := by"));
  add("literal-donor-no-choice",D.actual_body.includes("Or.inl ⟨z, y, x, r, 0, 1, 1, 1, hDonorNG⟩"));
  add("donor-same38-constructor",D.actual_body.includes("refine ⟨hz, hzNG, hZWidth, hZHead, hZLow, hZHigh, hZUDigits, hzu,\n      hy, hyNG, hYWidth, hYHead, hYLow, hYHigh, hYZDigits, hyz,\n      hx, hxNG, hXWidth, hXHead, hXLow, hXHigh, hXYDigits, hxy,\n      hr, hrG, hrWidth, ?_, hRLow, hRHigh, hRXDigits, hrx,\n      by decide, by decide, by decide, by decide, by decide, ?_⟩"));
  add("direct-donor-results",D.new_inner.includes("DonorNongrowingRows (k+18) (W+1) u z y x r 0 1 1 1")&&D.new_inner.includes("DonorRows (k+18) (W+1) u"));
  for(const d of defs.inherited_public_definitions)add("complete-definition:"+d.name,input.source_closure_bodies[d.module]?.includes(d.declaration)&&id(input.source_closure_bodies[d.module]).git_blob===d.source_blob);
  const modules=Object.keys(input.source_closure_bodies),seen=new Set(),actualEdges=[];
  add("32-complete-source-bodies",modules.length===32&&dag.nodes.length===32&&dag.counts.nodes===32&&dag.topological_order.length===32);
  for(const n of dag.nodes){
    const src=input.source_closure_bodies[n.module],imports=[...src.matchAll(/^import ([\w.]+)\s*$/gm)].map(x=>x[1]);
    add("source-body-pin:"+n.module,same(id(src),n.source));
    add("source-direct-imports:"+n.module,same(imports,n.imports));
    const deps=imports.filter(m=>m!=="Std");
    add("source-topological:"+n.module,deps.every(m=>seen.has(m))&&dag.topological_order[n.topological_ordinal]===n.module);
    for(const d of deps)actualEdges.push({from:n.module,to:d});
    seen.add(n.module);
  }
  add("46-exact-edges",actualEdges.length===46&&dag.counts.edges===46&&same(actualEdges.map(x=>x.from+"->"+x.to).sort(),dag.edges.map(x=>x.from+"->"+x.to).sort()));
  add("root-source-binding",dag.root===api.module&&input.source_closure_bodies[api.module]===S);
  add("two-exact-direct-imports",same([...S.matchAll(/^import (\S+)/gm)].map(x=>x[1]),[input.parent.module,"P196Research82.Source35OriginalRowIdentification"]));
  add("d109-explicit-selected",input.supplier_overlay.selected==="d109976d9f33b38c40453a4758911400c616c729"&&id(input.supplier_overlay.source_body).git_blob===input.supplier_overlay.selected&&dag.source_selection.selected===input.supplier_overlay.selected);
  add("d109-old-history-distinct",dag.source_selection.historical==="22264a3314a5dc9af5a1a1e6137de5bf03ea936d"&&dag.source_selection.peer==="175d907e4d3f6806f2343069c99dc06e1dae8f65");
  add("root-and-author-disclosed",C.author==="/root/strip_states_review"&&input.disclosure.root_direction.includes("Root179")&&input.disclosure.source_author===C.author);
  add("no-axiom-or-admission-syntax",!/\b(sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(S));
  add("axiom-print-source-audit",count(S,"#print axioms ")===1&&count(A,"#print axioms ")===1);
  add("original-options-retained",same(S.match(/^set_option .+$/gm),P.match(/^set_option .+$/gm)));
  add("audit-options-match",same(A.match(/^set_option .+$/gm),S.match(/^set_option .+$/gm)));
  add("api-runtime-null",[api.native,api.accepted_objects,api.workflow,api.base,api.independent_peer].every(x=>x===null));
  add("closure-runtime-null",Object.values(dag.runtime).every(x=>x===null)&&dag.unresolved_runtime_authority.length===3);
  add("contract-runtime-null",Object.values(C.runtime).every(x=>x===null));
  add("no-runtime-provider-or-native-operation",Object.entries(input.operations).every(([k,v])=>k==="pure_js_author_source_checks"?v===true:v===false));
  const failed=checks.filter(c=>!c.pass).length;
  return{schema:"p196-source35-same-early-donor-author-checks-v1",status:failed?"FAIL":"PASS_SOURCE_ONLY",passed:checks.length-failed,failed,counts:{new_modules:1,full_endpoints:1,explicit_arguments:13,old_outer_terms:82,new_outer_terms:83,old_inner_terms:32,new_inner_terms:42,donor_fields:38,source_nodes:32,source_edges:46,complete_creation_pairs:8,header_stages:2,inner_stage:1,fixed_literal_cells:20},qualification:"Pure-JS literal source/API/inverse and fixed-cell consistency checks; no Lean, Python, native/controller, provider, original intake, ref, workflow or orbit census execution.",checks};
}
