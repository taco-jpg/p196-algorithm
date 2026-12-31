function reviewSelectedNamespaceRepair(I) {
 const rows=[],add=(id,pass,detail)=>rows.push({id,pass:!!pass,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const strip=I.strip;
 const count=(s,t)=>s.split(t).length-1;
 const replaceOnce=(s,a,b)=>{if(count(s,a)!==1)throw Error("nonunique edit");return s.replace(a,b);};
 const S=I.oldSource.text,A=I.oldAudit.text,T=I.source.text,B=I.audit.text,D=I.delta;
 for(const [name,v]of Object.entries({oldSource:I.oldSource,oldAudit:I.oldAudit,source:I.source,audit:I.audit,foundation:I.foundation}))
  add("whole_pin_"+name,eq(I.hash(v.text),v.pin),v.pin);
 add("delta_old_source",eq(D.before.source,I.oldSource.pin));
 add("delta_old_audit",eq(D.before.audit,I.oldAudit.pin));
 add("delta_new_source",eq(D.after.source,I.source.pin));
 add("delta_new_audit",eq(D.after.audit,I.audit.pin));
 add("source_single_exact_addition",D.source_edit.before==="open DecimalDigits FoldedDecimal Lychrel196 NormalizationBridge\n"&&D.source_edit.after===D.source_edit.before+"open OverflowCarryNormalization CarryHistory\n"&&D.source_edit.occurrences===1);
 add("audit_single_exact_addition",D.audit_edit.before==="open DecimalDigits FoldedDecimal Lychrel196\n"&&D.audit_edit.after===D.audit_edit.before+"open OverflowCarryNormalization\n"&&D.audit_edit.occurrences===1);
 add("whole_source_forward",replaceOnce(S,D.source_edit.before,D.source_edit.after)===T);
 add("whole_source_inverse",replaceOnce(T,D.source_edit.after,D.source_edit.before)===S);
 add("whole_audit_forward",replaceOnce(A,D.audit_edit.before,D.audit_edit.after)===B);
 add("whole_audit_inverse",replaceOnce(B,D.audit_edit.after,D.audit_edit.before)===A);
 add("source_byte_delta45",I.source.pin.bytes-I.oldSource.pin.bytes===45);
 add("audit_byte_delta32",I.audit.pin.bytes-I.oldAudit.pin.bytes===32);
 const imports=s=>s.match(/^import .+$/gm);
 const options=s=>s.match(/^set_option .+$/gm);
 const outputs=s=>s.match(/^#(?:check|print axioms) .+$/gm);
 add("source_imports_unchanged",eq(imports(S),imports(T)));
 add("audit_import_unchanged",eq(imports(A),imports(B)));
 add("source_options_unchanged",eq(options(S),options(T)));
 add("audit_options_unchanged",eq(options(A),options(B)));
 const names=["same_profiled_last_three_high_order","first_hit_full_high_order_cases","not_conjecture_iff_full_high_order_frontier"];
 const publicNames=s=>[...s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 add("source_public_inventory",eq(publicNames(T),names));
 add("audit_literal_inventory",eq(publicNames(B),names.map(n=>n+"_literal")));
 add("source_query_inventory",eq(outputs(T),names.flatMap(n=>["#check "+n,"#print axioms "+n])));
 add("audit_query_inventory",eq(outputs(B),names.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"])));
 add("source_ordered_outputs_preserved",eq(outputs(S),outputs(T)));
 add("audit_ordered_outputs_preserved",eq(outputs(A),outputs(B)));
 function declaration(s,name){
  const m=new RegExp("^theorem "+name+"\\b","m").exec(s);if(!m)throw Error("declaration "+name);
  const p=s.indexOf(":=",m.index);if(p<0)throw Error("body marker");
  const end=s.slice(p).search(/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/);
  return{header:s.slice(m.index,p),body:s.slice(p,end<0?s.length:p+end)};
 }
 function arity(h,name){
  let p=h.indexOf(name)+name.length,n=0;
  while(p<h.length){while(/\s/.test(h[p]||""))p++;if(h[p]!=="(")break;let i=++p,d=1;while(d){if(h[p]==="(")d++;if(h[p]===")")d--;p++;if(p>h.length)throw Error("binder");}
   const inner=h.slice(i,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("binder type");n+=inner.slice(0,colon).trim().split(/\s+/).length;
  }return n;
 }
 for(let i=0;i<names.length;i++){
  const n=names[i],o=declaration(S,n),c=declaration(T,n),oa=declaration(A,n+"_literal"),ca=declaration(B,n+"_literal");
  add("complete_source_declaration_"+n,eq(o,c));
  add("complete_literal_declaration_"+n,eq(oa,ca));
  add("complete_arity_"+n,arity(c.header,n)===[8,7,0][i]&&arity(ca.header,n+"_literal")===[8,7,0][i]);
 }
 const F=I.foundation.text;
 for(const [name,space]of [["iterPairs","OverflowCarryNormalization"],["iterPairs_admissible","CarryHistory"]]){
  const text=D.definition_authority[name].declaration;
  add("exact_original_definition_"+name,strip(F).includes(strip(text)));
  const m=new RegExp("^(?:def|theorem) "+name+"\\b","m").exec(F);
  const ns=F.lastIndexOf("\nnamespace ",m.index);
  add("original_namespace_"+name,F.slice(ns+1,F.indexOf("\n",ns+1))==="namespace "+space);
 }
 add("foundation_authority_pin",eq(D.definition_authority.source,I.foundation.pin));
 add("source_opens_before_use",T.indexOf("open OverflowCarryNormalization CarryHistory\n")<T.indexOf("def LastThreeHighOrder"));
 add("audit_open_before_use",B.indexOf("open OverflowCarryNormalization\n")<B.indexOf("theorem same_profiled_last_three_high_order_literal"));
 add("source_named_supplier_present",/\biterPairs_admissible q L j initialAdmissible\b/.test(T));
 add("audit_computational_iterPairs_present",/\biterPairs\b/.test(B.slice(B.indexOf("theorem "))));
 add("no_proof_or_resource_change",replaceOnce(T,D.source_edit.after,D.source_edit.before)===S&&replaceOnce(B,D.audit_edit.after,D.audit_edit.before)===A);
 return{schema:"p196-selected-last-three-independent-namespace-repair-comparisons-v1",rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,old_suites_repeated:false,native_execution:false};
}
