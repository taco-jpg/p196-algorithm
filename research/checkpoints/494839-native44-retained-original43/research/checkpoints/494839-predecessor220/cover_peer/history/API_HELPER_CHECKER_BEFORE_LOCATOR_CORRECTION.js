function checkCoverAPI(E,H){
const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
const pin=x=>x&&({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}),pinEq=(a,b)=>eq(pin(a),pin(b));
for(const [sha,f]of Object.entries(E.sources))check("whole_source."+sha,pinEq(H.pin(f.text),f.pin)&&sha===f.pin.git_blob&&f.remote_full_readback===true);
const api=E.api,all=[...api.own,...api.historical_public,...api.called,...api.standard_library_called];
check("api.counts",api.own.length===268&&api.historical_public.length===8&&api.called.length===34&&api.standard_library_called.length===7&&api.whole_sources.length===16);
check("api.physical_module",api.module==="P196.W20ScalarT240.Terminal22Selected16Forced24Code0Head25Cover"&&api.namespace==="W20ScalarT240.Terminal22Selected16Forced24Code0Head25");
check("api.current_source",pinEq(api.source,E.current.pin)&&api.whole_sources.find(x=>x.module===api.module)?.source.git_blob===E.current.pin.git_blob);
for(let i=0;i<all.length;i++){
 const d=all[i],file=E.sources[d.source.git_blob],id=(d.qualified_name??d.source_qualified_name??d.name)+"#"+i;
 check("api.full_file."+id,!!file);if(!file)continue;
 const at=file.text.indexOf(d.full);
 check("api.full_occurrence."+id,at>=0&&file.text.indexOf(d.full,at+1)<0);
 check("api.span_start."+id,at>=0&&H.utf8(file.text.slice(0,at)).length===d.start_byte);
 check("api.span_end."+id,at>=0&&H.utf8(file.text.slice(0,at+d.full.length)).length===d.end_byte);
 check("api.type_separator_body."+id,d.type+d.separator+d.body===d.full);
 check("api.full_pin."+id,pinEq(H.pin(d.full),d.full_pin));
 check("api.type_pin."+id,pinEq(H.pin(d.type),d.type_pin));
 check("api.body_pin."+id,pinEq(H.pin(d.body),d.body_pin));
}
for(const d of api.own){
 check("own.module."+d.name,d.module===api.module);
 check("own.namespace."+d.name,d.namespace===api.namespace&&d.source_qualified_name===api.namespace+"."+d.name);
 check("own.kernel_name_status."+d.name,d.private?d.qualified_name===null&&d.kernel_name_status==="PRIVATE_COMPILER_ASSIGNED_NOT_ASSERTED":d.qualified_name===api.namespace+"."+d.name&&d.kernel_name_status==="PUBLIC_QUALIFIED_NAME_EXACT");
}
for(const r of api.whole_sources)check("api.whole_source_join."+r.module,pinEq(r.source,E.sources[r.source.git_blob]?.pin));
const members=api.called.find(x=>x.qualified_name==="W20ScalarT240.PrefixTreeMembership.members"),tree=api.called.find(x=>x.qualified_name==="W20ScalarT240.PrefixTreeMembership.PrefixTree");
check("members.full_contract",members.full.includes("| .node left value right => members left ++ [value] ++ members right"));
check("tree.full_constructor",tree.full.includes("| node (left : PrefixTree) (value : List Nat) (right : PrefixTree) : PrefixTree"));
const bool=api.standard_library_called.find(x=>x.qualified_name==="Bool.and_eq_true"),cast=api.standard_library_called.find(x=>x.qualified_name==="Eq.mpr");
check("stdlib.bool_explicit_parameters",bool.type.includes("Bool.and_eq_true (a b : Bool)")&&bool.type.includes("((a && b) = true) = (a = true ∧ b = true)"));
check("stdlib.mpr_direction",cast.type.includes("(h : α = β) (b : β) : α"));
const d=Object.fromEntries(api.own.filter(x=>["allValues","allValues_mem","allValues_node","subtreeAt","projectionB"].includes(x.name)).map(x=>[x.name,x]));
check("helper.allValues_three_components",d.allValues.body===`  | .empty => true\n  | .node left value right => (allValues p left && p value) && allValues p right`);
check("helper.membership_universal",d.allValues_mem.type.includes("allValues p tree=true →\n      ∀ q, q∈PrefixTreeMembership.members tree → p q=true"));
check("helper.membership_exact_branches",d.allValues_mem.body.includes("exact ihLeft hb.1.1 q hl")&&d.allValues_mem.body.includes("simpa only [he] using hb.1.2")&&d.allValues_mem.body.includes("exact ihRight hb.2 q hr"));
check("helper.membership_append_basis",d.allValues_mem.body.includes("[PrefixTreeMembership.members, List.mem_append,\n          List.mem_singleton, or_assoc]"));
check("helper.node_explicit_casts",d.allValues_node.body===` by\n  change ((allValues p left && p value) && allValues p right)=true\n  exact Eq.mpr (Bool.and_eq_true _ _)\n    ⟨Eq.mpr (Bool.and_eq_true _ _) ⟨hl, hv⟩, hr⟩`);
check("helper.subtree_all_cases",d.subtreeAt.body===`  | [], tree => tree\n  | _::_, .empty => .empty\n  | false::rest, .node left _ _ => subtreeAt rest left\n  | true::rest, .node _ _ right => subtreeAt rest right`);
check("helper.projection_original_predicate",d.projectionB.body==="\n  decide (q.take 13∈heads24)");
function verifyInverse(name,inv,before,after){
 check(name+".endpoints",pinEq(inv.before,H.pin(before))&&pinEq(inv.after,H.pin(after)));
 let f=before,r=after;
 for(let j=inv.operations.length-1;j>=0;j--){const op=inv.operations[j];check(name+".before_region."+j,f.slice(op.before_start,op.before_end)===op.before);check(name+".after_region."+j,r.slice(op.after_start,op.after_end)===op.after);f=f.slice(0,op.before_start)+op.after+f.slice(op.before_end);r=r.slice(0,op.after_start)+op.before+r.slice(op.after_end);}
 check(name+".whole_forward",f===after);check(name+".whole_inverse",r===before);
}
verifyInverse("whole_source",E.full_inverse,E.original.text,E.current.text);
verifyInverse("node_helper_successor",E.narrow_inverse,E.before_helper.text,E.current.text);
verifyInverse("emitter_source_successor",E.emitter_inverse,E.original_emitter.text,E.current_emitter.text);
check("inverses.exact_region_counts",E.full_inverse.operations.length===8&&E.narrow_inverse.operations.length===1&&E.emitter_inverse.operations.length===1);
check("node_only_private_change",E.narrow_inverse.operations[0].before.includes("Bool.and_eq_true.mpr")&&E.narrow_inverse.operations[0].after.includes("Eq.mpr (Bool.and_eq_true _ _)"));
check("api.audits_exact6",eq(api.prints,E.original.text.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>api.namespace+"."+x.slice("#print axioms ".length))));
check("structural_join_reuse",E.structural.status==="PASS"&&E.structural.checks===1204&&E.structural.failed===0&&pinEq(E.structural.source,E.current.pin));
check("no_native_or_predicate",Object.values(E.operation_counts).every(x=>x===0));
return {schema:"p196.head13.cover.independent_api_and_helper_comparison.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows.length,failed:rows.filter(x=>!x.pass).length,source:E.current.pin,complete_api:api.source,own_declarations:268,historical_public:8,called_project:34,called_standard:7,current_whole_sources:16,original_source_extra:1,private_helpers:260,public_types_preserved:8,unmodified_public_bodies:7,source_inverse_regions:8,helper_successor_regions:1,operation_counts:E.operation_counts,rows};
}
