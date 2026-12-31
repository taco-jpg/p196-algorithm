function(B,M){
 const H=Function(B[M.hash])(),Z=JSON.parse(B[M.helpers]),E=Function(Z.E+";return {apiDecl,binderArgs};")();
 const records=[],put=(name,ok,detail=null)=>records.push({name,ok:!!ok,detail}),eq=(name,a,b)=>put(name,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b}),norm=s=>s.replace(/\s+/g," ").trim();
 for(const row of M.inputs){put("input.present."+row.identity.git_blob,typeof B[row.identity.git_blob]==="string");if(typeof B[row.identity.git_blob]==="string")eq("input.identity."+row.identity.git_blob,H.ident(B[row.identity.git_blob]),row.identity);}
 const src=B[M.selected],old=B[M.original],C=JSON.parse(B[M.contracts]),I=JSON.parse(B[M.inverse]),math=JSON.parse(B[M.mathematics]);
 eq("selected.identity",H.ident(src),M.selectedIdentity);eq("original.identity",H.ident(old),M.originalIdentity);
 const ds=M.expected.map(r=>E.apiDecl(src,r.name,M.selected));
 eq("complete.private.inventory",[...src.matchAll(/^private (?:def|theorem)\s+([A-Za-z_][A-Za-z_0-9]*)/gm)].map(m=>m[1]),M.expected.map(r=>r.name));
 eq("imports",[...src.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighNineZeroRExclusion"]);
 put("direct.import.owner",B[M.donors[0]].includes("namespace Direct196Nongrowth.TwoEntryDirectFlatHighNineZeroRExclusion"));
 eq("options",[...src.matchAll(/^set_option\s+(.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]);
 eq("public.declarations",[...src.matchAll(/^(?:def|theorem|lemma|axiom)\s+/gm)].length,0);
 eq("public.axiom.queries",[...src.matchAll(/^#print axioms/gm)].length,0);
 put("scope.marker",src.includes("SCALAR_PARTIAL_NOT_ORIGINAL17_ATTACHED"));
 put("no.admission.or.native",!/\b(?:sorry|admit|native_decide|axiom)\b/.test(src));
 put("no.exposed.unavailable.helpers",!/\bby_contra\b|\bNat\.find\b/.test(src));
 for(let i=0;i<ds.length;i++){
  const d=ds[i],r=M.expected[i],saved=C.declarations[i];
  eq("decl."+r.name+".kind",d.kind,r.kind);eq("decl."+r.name+".arity",d.arity,r.arity);eq("decl."+r.name+".args",d.args,r.args);
  eq("decl."+r.name+".type",norm(d.type),norm(r.type));
  eq("decl."+r.name+".header",d.header,saved.header);eq("decl."+r.name+".body",d.body,saved.body);eq("decl."+r.name+".whole",d.declaration,saved.declaration);
  put("decl."+r.name+".private",d.declaration.startsWith("private "));
 }
 for(let i=0;i<4;i++){const d=E.apiDecl(old,M.expected[i].name,M.original);eq("old.literal."+d.name,d.declaration,ds[i].declaration);}
 for(let i=0;i<2;i++){const d=E.apiDecl(B[M.donors[i]],M.expected[i].name,M.donors[i]);eq("donor.literal."+d.name,d.declaration,ds[i].declaration);}
 eq("addition.forward",old.slice(0,I.position)+I.after+old.slice(I.position),src);
 eq("addition.reverse",src.slice(0,I.position)+src.slice(I.position+I.after.length),old);
 eq("addition.original",I.original,M.originalIdentity);eq("addition.selected",I.selected,M.selectedIdentity);
 eq("addition.before",I.before,"");put("addition.exact_two_lemmas",I.after.startsWith("private theorem zero_then_eighteen_profile")&&I.after.includes("private theorem after_eight_ten_four_profile"));
 for(const a of M.anchors)put("proof.anchor."+a.id,ds.find(d=>d.name===a.lemma).body.includes(a.text));
 eq("math.topics",math.topic_count,16);eq("math.topic.records",math.topics.length,16);eq("math.candidate.defects",math.candidate_defects,[]);
 eq("execution.native",math.execution.native,false);eq("execution.enumeration",math.execution.enumeration,false);
 const failed=records.filter(r=>!r.ok).length;
 return {schema:"p196.independent_scalar_positive_R_report.v1",status:failed?"CHANGES_REQUESTED_SOURCE_DATA_ONLY":"PASS_SOURCE_DATA_ONLY_UNCOMPILED_SCALAR_PARTIAL",selected:H.ident(src),original:H.ident(old),total:records.length,passed:records.length-failed,failed,records,qualification:"Source/API/identity comparisons plus separately saved analytical inspection. No Lean execution, public axiom audit, actual original17 attachment, occurrence or branch-exclusion claim.",execution:{cloud_javascript_source_data:true,lean:false,native:false,host:false,provider:false,ref:false,enumeration:false}};
}
