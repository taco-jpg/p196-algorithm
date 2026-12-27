function verifyOldest17MaskSource(x,U){
 const c=[],q=(name,p)=>c.push({name,pass:!!p}),id=s=>U.rawIdentity(U.utf8Encode(s));
 const eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.computed_git_blob===(b.computed_git_blob||b.git_blob);
 q("source exact",eq(id(x.source),x.api.source));q("audit exact",eq(id(x.audit),x.api.audit));
 q("full public header",x.source.includes(x.api.full_header+" := by"));
 q("full imported header",x.audit.includes(x.types.imported_audit+" :="));
 q("full15",x.api.explicit_arguments===15&&x.api.argument_names.length===15);
 q("all15 caller arguments",x.audit.includes("retained_six_bits_seventeen_mask_cover "+x.api.argument_names.join(" ")));
 q("same full type",x.types.public===x.api.full_header&&x.types.imported_audit===x.types.public.replace("theorem retained_six_bits_seventeen_mask_cover","theorem full_type"));
 q("one public endpoint",(x.source.match(/^theorem /gm)||[]).length===1);
 q("no proof holes or new axioms",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(x.source));
 q("explicit elaboration",x.source.includes("set_option autoImplicit false")&&x.source.includes("set_option Elab.async false"));
 q("Foundation only",x.source.split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
 q("complete two-node cone",x.closure.project_nodes===2&&x.closure.project_edges===1&&x.closure.nodes.length===2&&x.closure.edges.length===1);
 q("exact retained Foundation",id(x.foundation_raw).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 q("all17 explicit alternatives",x.api.mask_values.length===17&&x.api.mask_values.every(m=>x.api.full_header.includes("sa + 2*sb + 4*sc + 8*sd + 16*se + 32*sf = "+m))&&(x.api.full_header.match(/ ∨\n/g)||[]).length===16);
 q("exact necessary domain",JSON.stringify(x.api.mask_values)==="[0,2,4,8,12,16,18,20,24,32,34,36,40,44,50,52,56]");
 q("five guard branches",x.source.includes("have hsum := htail hb hc hd")&&x.source.includes("obtain ⟨hb0,he0⟩ := hdouble hc1 hd1")&&x.source.includes("obtain ⟨hc0,hd0⟩ := hearly hb1"));
 q("whole creations",x.inverse.creations.length===6);
 for(const row of x.inverse.creations)q("complete creation "+row.key,row.before===null&&eq(id(row.after.raw_utf8),row.after.record));
 q("source-only",x.api.source_compiled===false&&x.api.native===null&&x.api.conclusion_kind==="NECESSARY_COVER_ONLY");
 return {schema:"p196-oldest17-mask-source-author-checks-v1",passed:c.filter(z=>z.pass).length,failed:c.filter(z=>!z.pass).length,checks:c,native_execution:false,graph_enumeration:false};
}