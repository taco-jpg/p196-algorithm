function checkBoundedStock(I,H){
 const rows=[];const eq=(name,a,b)=>rows.push({name,pass:JSON.stringify(a)===JSON.stringify(b)});
 const yes=(name,v)=>rows.push({name,pass:!!v});
 const A=I.api,S=I.source,D=I.driver;
 eq("exact-source",H.textPin(S),A.subject.source);
 eq("exact-driver",H.textPin(D),A.driver.source);
 eq("source-api-text",S,A.subject.source_text);
 eq("driver-api-text",D,A.driver.source_text);
 eq("declaration-count",A.declarations.length,13);
 eq("public-types",A.public_types.length,11);
 eq("audit-count",A.ordered_audits.length,6);
 for(let i=0;i<A.declarations.length;i++){
  const a=A.declarations[i],b=I.parsed[i];
  eq(a.name+":name",b.qualified_name,a.qualified_name);
  eq(a.name+":header",b.full_header,a.full_header);
  eq(a.name+":type",b.full_type,a.full_type);
  eq(a.name+":literal-source-body",S.slice(a.source_start_utf16,a.source_end_utf16),a.full_declaration);
  eq(a.name+":header-pin",H.textPin(a.full_header),a.header_identity);
  eq(a.name+":body-pin",H.textPin(a.full_declaration),a.declaration_identity);
  const tail=b.full_declaration.slice(a.full_declaration.length).trim();
  yes(a.name+":whole-body-boundary",b.full_declaration.startsWith(a.full_declaration)&&
      (tail===""||/^\/-[\s\S]*-\/$/.test(tail)));
 }
 const examples=[...D.matchAll(/^example : ([\s\S]*?) :=\s*\n\s*@([^\s]+)\s*(?=\n|$)/gm)];
 eq("driver-example-count",examples.length,11);
 examples.forEach((e,i)=>{eq("example"+i+":type",e[1].trim(),A.public_types[i].full_type.trim());
                         eq("example"+i+":name",e[2],A.public_types[i].qualified_name);});
 const audits=[...D.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 eq("driver-ordered-audits",audits,A.ordered_audits.map(x=>x.qualified_name));
 eq("source-ordered-audits",[...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),A.ordered_audits.map(x=>x.literal_label));
 yes("no-prohibited-proof-term",! /\b(sorry|admit|axiom|native_decide)\b/.test(S));
 eq("single-import",[...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement"]);
 for(const c of I.contracts.contracts){
  eq(c.qualified_name+":contract-header-pin",H.textPin(c.full_header),c.header_identity);
  eq(c.qualified_name+":contract-body-pin",H.textPin(c.full_declaration),c.declaration_identity);
  const ref=c.inherited_contract_reference;
  if(ref.pin){
   let v=I.references[ref.pin.git_blob];yes(c.name+":reference-present",!!v);
   for(const k of ref.path)v=v[k];
   eq(c.qualified_name+":inherited-header",c.full_header,v.full_header);
   eq(c.qualified_name+":inherited-body",c.full_declaration,v.full_declaration);
   eq(c.qualified_name+":inherited-source",c.source,v.source ?? I.references[ref.pin.git_blob].subject.source);
  }else{
   const raw=I.references[ref.source.git_blob];yes(c.name+":source-present",typeof raw==="string");
   eq(c.qualified_name+":source-extent",raw.slice(ref.extent[0],ref.extent[1]),c.full_declaration);
  }
 }
 for(const c of I.sdk.contracts){
  eq(c.qualified_name+":sdk-header-pin",H.textPin(c.full_header),c.header_identity);
  eq(c.qualified_name+":sdk-body-pin",H.textPin(c.full_declaration),c.declaration_identity);
  yes(c.qualified_name+":sdk-exact-version",c.tag==="v4.19.0");
 }
 eq("contract-count",I.contracts.contracts.length,33);eq("sdk-count",I.sdk.contracts.length,8);
 eq("actual-providers",I.delta.inherited_current_rows.filter(x=>x.current_status==="ACTUAL_QUALIFIED_PROVIDER").length,19);
 eq("pending-suppliers",I.delta.inherited_current_rows.filter(x=>x.current_status==="SOURCE_ONLY_PENDING_NATIVE_GUARD19").length,3);
 for(const r of I.delta.inherited_current_rows){
  if(r.current_status==="ACTUAL_QUALIFIED_PROVIDER"){yes(r.module+":retained-scope",r.original_scope_preserved===true);yes(r.module+":actual-object",/^[0-9a-f]{40}$/.test(r.object.git_blob));}
  else yes(r.module+":no-native-credit",!r.object);
 }
 return {schema:"P196_BOUNDED_STOCK_ROOT_CHECKS_V1",comparisons:rows.length,findings:rows.filter(x=>!x.pass).length,rows};
}