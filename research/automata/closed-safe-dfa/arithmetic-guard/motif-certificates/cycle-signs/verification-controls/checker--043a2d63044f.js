
function reviewCycleSign(I,H,P,T){
 const rows=[],add=(name,pass,detail)=>{rows.push({name,pass:!!pass,...(!pass?{detail:detail??null}:{})});};
 const eq=(name,a,b)=>add(name,H.equal(a,b));
 const norm=s=>s.replace(/\s+/g," ").trim();
 const A=I.API,S=A.subject.full_source_utf8,D=A.subject.full_driver_utf8;
 const pin=(label,raw,p)=>eq(label,H.textPin(raw),p);
 const imports=s=>Array.from(P.maskLean(s).matchAll(/^\s*import\s+([A-Za-z0-9_.]+)/gm),m=>m[1]);
 const audits=s=>Array.from(P.maskLean(s).matchAll(/^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)/gm),m=>m[1]);
 const ownerByModule=new Map(I.closure.nodes.map(n=>[n.module,n]));
 const qualified=q=>{
   if(!q||!Array.isArray(q.path)||q.path[0]!=="providers")return null;
   return I.providers.providers[q.path[1]];
 };
 const qual=(label,q,module,source,object)=>{
   eq(label+".authority",q?.authority,I.authority.providers);
   const r=qualified(q);
   add(label+".row",!!r&&r.module===module);
   if(r){eq(label+".source",r.source,source);if(object!==undefined)eq(label+".object",r.object,object);}
 };
 pin("source.hash",S,A.subject.source);pin("driver.hash",D,A.subject.driver);
 eq("source.retained",A.subject.source,I.body.subject.source);
 eq("driver.retained",A.subject.driver,I.body.subject.driver);
 eq("declarations.owner",I.declarations.source,A.subject.source);
 const parsed=P.contractDeclarations(S);
 eq("declarations.count",parsed.length,16);eq("declarations.allCount",I.declarations.declarations.length,16);
 for(let j=0;j<parsed.length;j++){
   const x=parsed[j],r=I.declarations.declarations[j];
   for(const k of ["name","private","full_header","full_declaration","source_start_utf16","source_end_utf16"])eq("declaration."+j+"."+k,r[k],x[k]);
   eq("declaration."+j+".owner",r.source,A.subject.source);
   pin("declaration."+j+".headerDigest",r.full_header,r.header_identity);
   pin("declaration."+j+".declarationDigest",r.full_declaration,r.declaration_identity);
   eq("declaration."+j+".startByte",r.source_start_byte,H.textPin(S.slice(0,r.source_start_utf16)).bytes);
   eq("declaration."+j+".endByte",r.source_end_byte,H.textPin(S.slice(0,r.source_end_utf16)).bytes);
 }
 eq("API.declarations",A.own_declarations,I.declarations.declarations);
 const pubs=I.declarations.declarations.filter(d=>!d.private);
 eq("public.count",pubs.length,5);eq("types.count",I.types.types.length,5);
 eq("types.driver",I.types.driver,A.subject.driver);eq("types.source",I.types.source,A.subject.source);
 eq("types.wholeDriver",I.types.whole_driver_utf8,D);eq("API.wholeDriver",A.complete_public_type_driver,D);
 for(let j=0;j<I.types.types.length;j++){
   const r=I.types.types[j],d=pubs[j];
   eq("type."+j+".sourceHeader",r.complete_source_type,d.full_header);
   eq("type."+j+".allBinders",norm(r.complete_imported_type),norm(T.typeFromHeader(d.full_header)));
   eq("type."+j+".source",r.source,A.subject.source);
   eq("type."+j+".sourceStart",r.source_start_utf16,d.source_start_utf16);
   eq("type."+j+".sourceEnd",r.source_end_utf16,d.source_end_utf16);
   eq("type."+j+".driverSlice",D.slice(r.driver_start_utf16,r.driver_end_utf16),r.complete_imported_example);
   pin("type."+j+".typeDigest",r.complete_imported_type,r.type_identity);
   pin("type."+j+".exampleDigest",r.complete_imported_example,r.example_identity);
   add("type."+j+".exactRHS",r.complete_imported_example.endsWith(r.qualified_name));
   eq("type."+j+".audit",r.axiom_audit,d.qualified_name);
 }
 eq("API.publicTypes",A.public_types,I.types.types);
 eq("audits.source",audits(S),A.ordered_axiom_audits);
 eq("audits.driver",audits(D),A.ordered_axiom_audits);
 eq("audits.typeTable",I.types.ordered_axiom_audits,A.ordered_axiom_audits);
 eq("audit.count",A.ordered_axiom_audits.length,5);
 eq("source.ownImport",imports(S),["P196.OriginalMotifCycleMultiplier"]);
 eq("driver.ownImport",imports(D),[A.subject.module]);
 add("intake.noForbiddenSource",!/\bsorry\b|\badmit\b|\bunsafe\b|\baxiom\b|native_decide|Lean\.ofReduceBool|implemented_by|extern/.test(P.maskLean(S)));
 add("intake.noForbiddenDriver",!/\bsorry\b|\badmit\b|\bunsafe\b|\baxiom\b|native_decide|Lean\.ofReduceBool|implemented_by|extern/.test(P.maskLean(D)));
 eq("current.authority",A.current_authority,I.authority);
 eq("closure.authority",I.closure.current_authority,I.authority);
 eq("closure.count",I.closure.nodes.length,19);
 const recomputed=[],std=[];
 for(const n of I.closure.nodes){
   pin("closure."+n.module+".whole",n.full_source_utf8,n.source);
   eq("closure."+n.module+".imports",imports(n.full_source_utf8),n.imports);
   if(n.module!==A.subject.module)qual("closure."+n.module,n.qualification,n.module,n.source,n.object);
   else {eq("closure.ownSource",n.source,A.subject.source);eq("closure.ownObject",n.object,null);eq("closure.ownQualification",n.qualification,null);}
   for(const imp of n.imports)(ownerByModule.has(imp)?recomputed:std).push({from:n.module,to:imp});
 }
 eq("closure.projectEdges",I.closure.edges,recomputed);
 eq("closure.standardEdges",I.closure.standard_edges,std);
 eq("closure.topology",I.closure.topological_order,I.closure.nodes.map(n=>n.module));
 const ord=new Map(I.closure.nodes.map((n,j)=>[n.module,j]));
 add("closure.acyclicImportOrder",recomputed.every(e=>ord.get(e.to)<ord.get(e.from)));
 eq("closure.qualifiedCount",I.closure.counts.qualified_parents,18);
 eq("closure.pendingCount",I.closure.counts.pending_parents,0);
 add("source.fresh",!I.context.excluded_source_ids.includes(A.subject.source.git_blob));
 function declarationRows(label,doc,isSDK){
   const whole=new Map(doc.whole_sources.map(s=>[s.module,s]));
   for(const s of doc.whole_sources){
     pin(label+"."+s.module+".whole",s.full_source_utf8,s.source);
     if(isSDK)add(label+"."+s.module+".official",/^https:\/\/(?:raw\.githubusercontent\.com\/leanprover\/lean4\/v4\.19\.0\/src\/|github\.com\/leanprover\/lean4\/blob\/v4\.19\.0\/src\/)/.test(s.official_url));
     else qual(label+"."+s.module,s.current_qualification,s.module,s.source,s.current_qualification.object);
   }
   for(let j=0;j<doc.contracts.length;j++){
     const r=doc.contracts[j],w=whole.get(r.module),raw=w?.full_source_utf8??"";
     eq(label+"."+j+".wholeOwner",r.source,w?.source);
     eq(label+"."+j+".slice",raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);
     add(label+"."+j+".completeHeader",r.full_declaration.startsWith(r.full_header)&&/^(?::=|where|\|)/.test(r.full_declaration.slice(r.full_header.length).trimStart()));
     pin(label+"."+j+".headerDigest",r.full_header,r.header_identity);
     pin(label+"."+j+".declarationDigest",r.full_declaration,r.declaration_identity);
     if(r.source_start_byte!==undefined)eq(label+"."+j+".startByte",r.source_start_byte,H.textPin(raw.slice(0,r.source_start_utf16)).bytes);
     if(r.source_end_byte!==undefined)eq(label+"."+j+".endByte",r.source_end_byte,H.textPin(raw.slice(0,r.source_end_utf16)).bytes);
     if(!isSDK)qual(label+"."+j,r.current_qualification,r.module,r.source);
   }
 }
 declarationRows("project",I.contracts,false);declarationRows("SDK",I.standard,true);
 eq("API.projectContracts",A.direct_defining_contracts,I.contracts.contracts);
 eq("project.contractCount",I.contracts.contracts.length,21);
 eq("SDK.contractCount",I.standard.contracts.length,32);
 eq("SDK.wholeSourceCount",I.standard.whole_sources.length,9);
 const cycle=I.contracts.contracts.find(r=>r.name==="returned_cycle_carry_trace");
 add("project.carryTrace.fullLetHeader",cycle.full_header.includes("let T : Int :=")&&cycle.full_header.includes("let G : Nat :=")&&cycle.full_header.endsWith("T * T * ((T - 1) * (T - 1)))"));
 for(const r of I.reuse.adapters){
   eq("reuse."+r.name+".literal",r.own.full_declaration,r.donor.full_declaration);
   eq("reuse."+r.name+".ownRecord",r.own,I.declarations.declarations.find(x=>x.name===r.name));
   const donor=I.reuse.complete_donor_sources.find(s=>s.source.git_blob===r.donor_source.git_blob);
   pin("reuse."+r.name+".wholeDonor",donor.full_source_utf8,r.donor_source);
   eq("reuse."+r.name+".donorSlice",donor.full_source_utf8.slice(r.donor.source_start_utf16,r.donor.source_end_utf16),r.donor.full_declaration);
   qual("reuse."+r.name+".qualification",r.current_qualification,r.donor_module,r.donor_source);
   eq("reuse."+r.name+".privateNameNotImported",r.private_imported_constant_called,false);
 }
 eq("reuse.count",I.reuse.adapters.length,6);
 eq("addition.sourceAfter",I.addition.source_after,S);eq("addition.driverAfter",I.addition.driver_after,D);
 eq("addition.inverseSource",I.addition.inverse.remove_exact_source,S);eq("addition.inverseDriver",I.addition.inverse.remove_exact_driver,D);
 eq("addition.emptyBefore",[I.addition.source_before,I.addition.driver_before],["",""]);
 eq("preEntry.inverseRetained",A.pre_entry_inverse,I.body.pre_entry_inverse);
 eq("body.findings",I.body.findings,[]);
 eq("body.comparisons",I.body.comparisons,69);
 eq("body.topics",I.body.mathematical_topics.length,8);
 eq("author.findings",I.authorChecks.findings,[]);
 const seen=new Set();
 for(const e of I.entries){
   const b=I.delivery[e.pin.git_blob];add("delivery.unique."+e.path,!seen.has(e.path));seen.add(e.path);
   pin("delivery."+e.path,b.raw,e.pin);
 }
 eq("delivery.placements",I.entries.length,24);
 for(const [field,p]of [["complete_declarations",A.complete_declarations.document],["full_type_packet",A.full_type_packet],["used_defining_contracts",A.used_defining_contracts.document],["standard_library_contracts",A.standard_library_contracts.document],["dependency_closure",A.dependency_closure.document],["literal_reuse",A.literal_reuse],["whole_addition",A.whole_addition]]){
   const found=I.entries.some(e=>H.equal(e.pin,p));add("API.reference."+field,found);
 }
 return {schema:"P196_CYCLE_SIGN_INDEPENDENT_COMPLETE_JOIN_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),rows,retained_body_comparisons:69,retained_mathematical_topics:8,execution:{Lean:0,source:0,driver:0,native:0,original_endpoints:0,ref_mutations:0}};
}