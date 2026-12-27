function endpointRecords(module,source,audit){
  const ns=[...source.matchAll(/^namespace ([A-Za-z0-9_.]+)\s*$/gm)][0]?.[1];if(!ns)throw Error("No namespace "+module);
  const out=[];const norm=x=>x.replace(/\s+/g," ").trim();const audits=[...audit.matchAll(/^example\b([\s\S]*?) :=/gm)].map(m=>"example"+m[1]);
  for(const m of source.matchAll(/^theorem ([A-Za-z0-9_']+)([\s\S]*?) := by/gm)){
    const short=m[1],header=m[0].slice(0,-6),type=m[2].trim(),groups=[];let pos=0;
    while(pos<type.length){while(/\s/.test(type[pos]??"")&&pos<type.length)pos++;if(type[pos]!== "(")break;let depth=1,start=++pos;for(;pos<type.length&&depth;pos++){if(type[pos]==="(")depth++;else if(type[pos]===")")depth--;}if(depth)throw Error("Unbalanced "+short);const inner=type.slice(start,pos-1),colon=inner.indexOf(":");if(colon<0)throw Error("No binder colon");const names=inner.slice(0,colon).trim().split(/\s+/),tp=inner.slice(colon+1).trim();groups.push({names,type:tp,visibility:"explicit"});}
    const names=groups.flatMap(x=>x.names),qualified=ns+"."+short,ah=audits.find(x=>norm(x.replace(/^example\s*/,""))===norm(type));
    if(!ah)throw Error("No exact audit type "+qualified);if(!norm(audit).includes(qualified+" "+names.join(" "))&&!((audit.match(/^open [\s\S]*?\n\n/m)||[""])[0].includes(ns)&&norm(audit).includes(short+" "+names.join(" "))))throw Error("No complete qualified or opened application "+qualified);if(!audit.includes("#print axioms "+qualified))throw Error("No axiom query "+qualified);
    out.push({module,name:qualified,short_name:short,explicit_inputs:names.length,ordered_inputs:names,binder_groups:groups,complete_source_header:header,complete_audit_header:ah,complete_type:type,complete_audit_application:qualified+" "+names.join(" "),qualified_axiom_query:"#print axioms "+qualified,source_audit_type_literal_after_trim:ah.replace(/^example\s*/,"").trim()===type,source_audit_type_whitespace_normalized_equal:true});
  }if(!out.length)throw Error("No endpoints "+module);return out;
}

function reviewEarlierFourthRoot(c,u,parse){
 const checks=[],add=(name,passed)=>{checks.push({name,passed:!!passed});if(!passed)throw Error(name);};
 const b=c.complete_conservation.body,S=b.complete_new_source,A=b.complete_new_audit,norm=x=>x.replace(/\s+/g," ").trim();
 const id=(t,p)=>u.git(t)===p.blob&&u.bytes(t)===p.bytes&&u.sha256(t)===p.sha256;
 add("source_identity",id(S,b.new_source));add("audit_identity",id(A,b.new_audit));
 add("parent_source_identity",id(b.complete_parent_source,b.parent_source));add("parent_audit_identity",id(b.complete_parent_audit,b.parent_audit));
 function apply(text,ops,reverse){for(const op of reverse?[...ops].reverse():ops){const x=reverse?op.after:op.before,y=reverse?op.before:op.after;if(text.split(x).length!==2)throw Error("exact substitution");text=text.replace(x,y);}return text;}
 add("eight_source_operations_exact_forward",b.source_operations.length===8&&apply(b.complete_parent_source,b.source_operations,false)===S);
 add("eight_source_operations_exact_inverse",apply(S,b.source_operations,true)===b.complete_parent_source);
 add("three_audit_operations_exact_forward",b.audit_operations.length===3&&apply(b.complete_parent_audit,b.audit_operations,false)===A);
 add("three_audit_operations_exact_inverse",apply(A,b.audit_operations,true)===b.complete_parent_audit);
 add("no_parent_mutation",b.old_parent_file_mutation===false);
 add("two_public_endpoints",Array.from(S.matchAll(/^theorem /gm)).length===2);
 add("four_private_lemmas",Array.from(S.matchAll(/^private theorem /gm)).length===4);
 add("three_whole_history_definitions",Array.from(S.matchAll(/^def /gm)).length===3);
 add("no_unjustified_axioms_or_admits",!/(^|\s)(sorry|admit|axiom|unsafe|native_decide|implemented_by)(\s|$)/m.test(S));
 add("strict_options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false")&&A.includes("set_option autoImplicit false")&&A.includes("set_option Elab.async false"));
 const E=parse(c.module,S,A);add("full9_and14_interfaces",u.eq(E.map(x=>x.explicit_inputs),[9,14]));
 add("exact_recorded_headers",E.every((e,i)=>norm(e.complete_source_header)===norm(c.public_interfaces[i].full_header)));
 add("complete_parent_data_only_caller",u.eq(E[0].ordered_inputs,["u","v","q","r","LU","LV","L","N","data"]));
 add("same_full14_wrapper_caller",u.eq(E[1].ordered_inputs,["u","v","q","r","LU","LV","L","N","haU","uv","vq","qr","prefixData","fourth"]));
 add("all8_parent_context_identities",c.complete_original_and_parent_sources.length===8&&c.complete_original_and_parent_sources.every(x=>id(x.complete_source,x.pin)));
 add("all6_called_headers_exact",c.exact_called_external_interfaces.length===6&&c.exact_called_external_interfaces.every(x=>c.complete_original_and_parent_sources.some(s=>s.pin.blob===x.pin.blob&&s.complete_source.includes(x.complete_header))));
 add("sole_existing_parent_import",S.match(/^import .+$/gm).join("\n")==="import P196.Direct196Nongrowth.FourFourteenFifteenTwoStepFourth");
 const graph=c.literal_dependency_graph,src=new Map(c.complete_original_and_parent_sources.map(x=>[x.pin.blob,x.complete_source]));src.set(b.new_source.blob,S);
 const edges=[],ext=[];const modules=new Set(graph.nodes.map(x=>x.module));
 for(const node of graph.nodes){const im=Array.from(src.get(node.pin.blob).matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)).map(x=>x[1]);add("literal_imports_"+node.module,u.eq(im,node.direct_imports));for(const d of im)(modules.has(d)?edges:ext).push({module:node.module,imports:d});}
 add("exact9_nodes12_project_edges",graph.nodes.length===9&&edges.length===12&&u.eq(edges,graph.edges));
 add("only_Std_external",ext.length===1&&ext[0].imports==="Std"&&u.eq(ext,graph.external_edges));
 add("whole_immediate_parent_is_first_output",norm(S).includes("FourFourteenFifteenPhysicalFourthHistory u v q r LU LV L N ∧ TwoSevenSevenGrowingProfile v LV L ∧"));
 add("same_vq_wide_profile_call",norm(S).includes("v q LV L haV vq qPrefix (by omega)"));
 add("same_uv_no1313_call",norm(S).includes("u v LU LV haU uv nongrowing.2.2.1"));
 add("same_high_low_equations",norm(S).includes("carry v (LV - 3) = (v 3 + carry v (LV - 4)) / 10")&&norm(S).includes("carry v 4 = (v 3 + carry v (LV - 2)) / 10"));
 add("same_growth_column_emission",norm(S).includes("physical_fourth_growth v q LV L vq haV growing fit"));
 add("width_aliases6_7_8_explicit",S.includes("LV = 6 ∨ LV = 7 ∨ LV = 8")&&S.includes("LV - 3 = 3")&&S.includes("LV - 3 = 4")&&S.includes("LV - 4 = 4"));
 add("whole_parent_reused_by_wrapper",norm(S).includes("have parentData := physical_four_fourteen_fifteen_fourth_after_two u v q r LU LV L N haU uv vq qr prefixData fourth"));
 add("all_three_old_rows_retained",S.includes("(r 3 = 4 ∧ q 3 = 12")&&S.includes("(r 3 = 9 ∧ q 3 = 9")&&S.includes("(r 3 = 3 ∧ q 3 = 11"));
 add("source_only_native_boundary",c.native.status==="NOT_RUN"&&c.native.compile===null&&c.native.replay===null&&c.native.imported_full_type_audit===null);
 return {checks,check_count:checks.length,all_checks_pass:true,interfaces:E};
}