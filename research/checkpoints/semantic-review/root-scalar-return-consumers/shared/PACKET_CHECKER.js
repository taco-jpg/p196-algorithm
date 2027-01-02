
function Bclone(x){return JSON.parse(JSON.stringify(x));}
function Bimports(raw){return [...raw.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);}
function Bnamespace(raw){const m=raw.match(/^namespace ([A-Za-z0-9_.]+)$/m);if(!m)throw Error("namespace");return m[1];}
function BnamespaceAt(raw,pos,H){const stack=[];for(const z of H.maskLean(raw.slice(0,pos)).matchAll(/^\s*(namespace|section|end)(?:[ \t]+([A-Za-z_][A-Za-z0-9_.']*))?[ \t]*$/gm)){if(z[1]==="namespace")stack.push({kind:"namespace",name:z[2]||""});else if(z[1]==="section")stack.push({kind:"section",name:""});else stack.pop();}return stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");}
function Bdeclarations(w,module,H,qualification){
 return H.contractDeclarations(w.raw).map((d,index)=>{
  const namespace=BnamespaceAt(w.raw,d.source_start_utf16,H),kind=(H.maskLean(d.full_declaration).match(/\b(theorem|def|abbrev|structure|inductive|instance|axiom)\b/)||[])[1]||"unknown";
  let full_header=d.full_header;
  if(kind==="theorem"){const end=d.full_declaration.indexOf(" := by");if(end>=0)full_header=d.full_declaration.slice(0,end);}
  const qualified_name=d.name.includes(".")?d.name:(namespace?namespace+".":"")+d.name;
  return {index,module,namespace,name:d.name,qualified_name,kind,private:d.private,visibility:d.private?"private":"public",source:w.pin,source_start_utf16:d.source_start_utf16,source_end_utf16:d.source_end_utf16,source_start_byte:H.utf8(w.raw.slice(0,d.source_start_utf16)).length,source_end_byte:H.utf8(w.raw.slice(0,d.source_end_utf16)).length,full_header,full_declaration:d.full_declaration,header_identity:H.textPin(full_header),declaration_identity:H.textPin(d.full_declaration),current_qualification:qualification||null};
 });
}
function Bchecks(raw){
 const rows=[];for(const m of raw.matchAll(/^#check \(([A-Za-z_][A-Za-z0-9_.']*)[ \t]*:[ \t]*/gm)){
  let depth=1,end=m.index+m[0].length;
  for(;end<raw.length;end++){if(raw[end]==="(")depth++;else if(raw[end]===")"&&--depth===0)break;}
  if(depth!==0)throw Error("unclosed #check "+m[1]);
  rows.push({name:m[1],start:m.index,end:end+1,full:raw.slice(m.index,end+1),type:raw.slice(m.index+m[0].length,end)});
 }return rows;
}
function Baudits(raw){return [...raw.matchAll(/^#print axioms ([A-Za-z_][A-Za-z0-9_.']*)[ \t]*$/gm)].map(m=>m[1]);}
function Btypes(source,driver,decls,H){
 const cs=Bchecks(driver.raw),ds=decls.filter(d=>!d.private);
 if(cs.length!==ds.length)throw Error("public count");
 return ds.map((d,index)=>{const c=cs[index];if(c.name!==d.name&&c.name!==d.qualified_name)throw Error("type order");
 const end=d.source_start_utf16+d.full_header.length;
 return {index,name:d.name,qualified_name:d.qualified_name,source:source.pin,complete_source_type:d.full_header,declaration_quantified_type:H.typeFromHeader(d.full_header),complete_imported_type:c.type,complete_imported_example:c.full,driver_presentation:"The complete original imported #check type is literal; only its separate audit argument is namespace-qualified.",source_start_utf16:d.source_start_utf16,source_end_utf16:end,source_start_byte:H.utf8(source.raw.slice(0,d.source_start_utf16)).length,source_end_byte:H.utf8(source.raw.slice(0,end)).length,driver_start_utf16:c.start,driver_end_utf16:c.end,driver_start_byte:H.utf8(driver.raw.slice(0,c.start)).length,driver_end_byte:H.utf8(driver.raw.slice(0,c.end)).length,source_type_identity:H.textPin(d.full_header),type_identity:H.textPin(c.type),example_identity:H.textPin(c.full),axiom_audit:"#print axioms "+d.name,fully_qualified_axiom_audit:"#print axioms "+d.qualified_name};
 });
}

function Bclosure(module,bank,authority){
 const seen=new Set(),visiting=new Set(),nodes=[],edges=[],standard_edges=[];
 function visit(m){if(seen.has(m))return;if(visiting.has(m))throw Error("cycle "+m);const node=bank[m];if(!node)throw Error("missing import "+m);visiting.add(m);for(const im of node.imports){if(im.startsWith("P196.")){visit(im);edges.push({from:m,to:im,kind:"PROJECT_IMPORT",source:bank[im].source});}else standard_edges.push({from:m,to:im,kind:"STANDARD_LIBRARY_IMPORT",release:"Lean v4.19.0"});}visiting.delete(m);seen.add(m);const row=Bclone(node);row.index=nodes.length;if(m===module){row.status="SUBJECT_SOURCE_ONLY_UNCOMPILED";row.qualification={status:"PENDING_DISTINCT_SOURCE_TYPE_REVIEW_AND_NATIVE",source:row.source,driver:node.qualification.driver};}nodes.push(row);}
 visit(module);return {schema:"SCALAR_BOUNDARY_BUDGET_CLOSED_SOURCE_DEPENDENCY_V1",subject:module,root:module,current_authority:authority,nodes,edges,standard_edges,topological_order:nodes.map(n=>n.module),reviewed_pending_parents:nodes.filter(n=>n.module!==module&&n.status!=="QUALIFIED_ACTUAL225").map(n=>({module:n.module,...n.qualification})),counts:{nodes:nodes.length,qualified:nodes.filter(n=>n.status==="QUALIFIED_ACTUAL225").length,pending:nodes.filter(n=>n.module!==module&&n.status!=="QUALIFIED_ACTUAL225").length,own:1,project_edges:edges.length,standard_edges:standard_edges.length},scope:"Whole source dependency cone. Native45-rejected Lift history is not admitted; current reviewed Lift repair remains pending Native46. Selected local budget suppliers remain source-only. No numeric search, compiler or native action.",execution:{native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,ref_mutations:0}};
}

function Rtypes(source,driver,decls,H){const audits=Baudits(source.raw);return Btypes(source,driver,decls,H).map((t,i)=>({...t,axiom_audit:"#print axioms "+audits[i],driver_presentation:"The complete Root-authored source and imported driver are retained literally; no source, type or audit change."}));}
function Rclosure(module,bank,authority){const C=Bclosure(module,bank,authority);C.schema="ROOT_SCALAR_FINITE_RETURN_CONSUMER_DEPENDENCY_CLOSURE_V1";C.scope="Whole effective source dependency cone under actual225. The exact Native46 selected repairs and consumers remain reviewed pending native; new budget suppliers and FiniteReturn remain pending complete qualification. Historical frozen APIs are not rewritten.";return C;}

const REXPECTED={"FiniteReturn":{"module":"P196.OriginalMotifScalarFiniteReturn","source":"bda833bf189400e82a75c75a95940e6f5204b44a","driver":"4eb9dc85c93238799f166c42d5e1be91508e67ee","body_peer":"e8142a912c2233a8214403be75d5df6ca7782639","public":3,"declarations":3,"project_contracts":5},"TwelveReturn":{"module":"P196.OriginalMotifScalarTwelveReturnObstruction","source":"600b74028611f7579c28241a74b936a8e73f9b80","driver":"6c3d658633cbd046fb9d8391714a74e79fc85de9","body_peer":"545dd437c9ce5462861e6e1942c40d9cecfbe819","public":2,"declarations":3,"project_contracts":9}};
const RAUTHORITY={"PROVIDERS":"fc18489c7c51fd8e599f2c192a25274691fff890","CURRENT":"b0c2987f8ec84ba73d45f6ec4b94b457310857be","ADOPTION":"3199156fdf5a5cfc6228621722aa9666b9ace10c","RATIFICATION":"1e31f81e8d46c3083e21602b0462bcaba7f8fda8"};

function checkRootScalarReturnConsumer(I,H){
 const comparisons=[],findings=[];
 function ck(name,ok,detail){comparisons.push({name,passed:!!ok});if(!ok)findings.push({name,detail:detail||"Exact comparison failed."});}
 const E=REXPECTED[I.name];if(!E)throw Error("unknown subject");
 const W=I.documents,P={};for(const [k,w]of Object.entries(W)){ck("whole."+k,H.equal(H.textPin(w.raw),w.pin));if(k!=="SOURCE"&&k!=="DRIVER")P[k]=JSON.parse(w.raw);}
 const S=W.SOURCE,D=W.DRIVER,C=P.CLOSURE,T=P.TYPES,A=P.DECLS,K=P.CONTRACTS,Q=P.QUALIFICATION,SDK=P.SDK,WORK=P.WORK;
 ck("source.exact_selected",S.pin.git_blob===E.source);ck("source.Root_authored_whole_literal",S.pin.git_blob===E.source);ck("driver.exact_selected",D.pin.git_blob===E.driver);
 ck("subject.module",I.module===E.module&&A.subject.module===E.module&&C.root===E.module);
 ck("source.namespace",Bnamespace(S.raw)===E.module);
 ck("source.no_admission_tokens",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(H.maskLean(S.raw)));
 ck("source.exact_imports",H.equal(Bimports(S.raw),C.nodes.find(n=>n.module===E.module).imports));
 const decls=Bdeclarations(S,E.module,H,{status:"SUBJECT_SOURCE_ONLY_UNCOMPILED",source:S.pin,driver:D.pin});
 ck("declarations.count",decls.length===E.declarations);
 ck("declarations.complete",H.equal(decls,A.declarations));
 for(const [i,d]of A.declarations.entries()){
  ck("declaration."+i+".source",H.equal(d.source,S.pin));
  ck("declaration."+i+".whole_body",S.raw.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  ck("declaration."+i+".header",d.full_declaration.startsWith(d.full_header));
  ck("declaration."+i+".body_identity",H.equal(H.textPin(d.full_declaration),d.declaration_identity));
  ck("declaration."+i+".header_identity",H.equal(H.textPin(d.full_header),d.header_identity));
  ck("declaration."+i+".byte_extent",H.utf8(S.raw.slice(0,d.source_start_utf16)).length===d.source_start_byte&&H.utf8(S.raw.slice(0,d.source_end_utf16)).length===d.source_end_byte);
 }
 const types=Rtypes(S,D,decls,H);
 ck("types.complete_reconstruction",H.equal(types,T.types));
 ck("types.count",types.length===E.public);
 ck("driver.Root_authored_whole_literal",D.pin.git_blob===E.driver);
 const names=types.map(t=>t.qualified_name);
 ck("audits.source_projection",H.equal(Baudits(S.raw).map(n=>n.includes(".")?n:E.module+"."+n),names));
 ck("audits.driver_fully_qualified",H.equal(Baudits(D.raw),names));
 ck("audits.packet",H.equal(T.driver_axiom_commands,names)&&H.equal(T.ordered_qualified_audits,names));
 for(const t of T.types){
  ck("type."+t.index+".current_owner",H.equal(t.source,S.pin));
  ck("type."+t.index+".complete_source_header",S.raw.slice(t.source_start_utf16,t.source_end_utf16)===t.complete_source_type);
  ck("type."+t.index+".complete_driver_type",D.raw.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example);
  ck("type."+t.index+".source_identity",H.equal(H.textPin(t.complete_source_type),t.source_type_identity));
  ck("type."+t.index+".type_identity",H.equal(H.textPin(t.complete_imported_type),t.type_identity));
 }
 const body=P.BODY_PEER;
 ck("body_review.source_driver",H.equal(body.subject.source,S.pin)&&H.equal(body.subject.driver,D.pin));
 ck("body_review.module",body.subject.module===E.module);
 ck("body_review.distinct_closed",body.status.startsWith("CLOSED_BOUNDED_")&&Array.isArray(body.findings)&&body.findings.length===0);
 ck("body_review.immutable",W.BODY_PEER.pin.git_blob===E.body_peer);
 ck("source_and_driver.no_amendment",WORK.source_changes===0&&WORK.driver_changes===0);
 ck("authorship.Root",WORK.authorship.source==="Root"&&WORK.authorship.driver==="Root"&&WORK.authorship.packaging==="semantic_review"&&WORK.authorship.distinct_body_reviewer==="frontier_audit");
 const providers=P.PROVIDERS.providers;ck("authority.exact225",providers.length===225);ck("authority.current1177",P.CURRENT.count===1177);
 for(const [name,pin] of Object.entries(RAUTHORITY))ck("authority.immutable."+name,W[name].pin.git_blob===pin);
 const auth={providers:W.PROVIDERS.pin,current:W.CURRENT.pin,adoption:W.ADOPTION.pin,ratification:W.RATIFICATION.pin};
 ck("authority.closed_snapshot",H.equal(C.current_authority,auth)&&H.equal(Q.current_authority,auth)&&H.equal(WORK.current_authority,auth));
 ck("authority.subject_unqualified",!providers.some(p=>p.module===E.module));
 const nodeMap=Object.fromEntries(C.nodes.map(n=>[n.module,n]));
 ck("closure.no_duplicate_nodes",Object.keys(nodeMap).length===C.nodes.length);
 const visited=new Set(),active=new Set(),order=[],edges=[],standard=[];
 function visit(m){if(visited.has(m))return;ck("closure.node_present."+m,!!nodeMap[m]);if(!nodeMap[m])return;ck("closure.acyclic."+m,!active.has(m));if(active.has(m))return;active.add(m);for(const im of nodeMap[m].imports){if(im.startsWith("P196.")){visit(im);edges.push({from:m,to:im,kind:"PROJECT_IMPORT",source:nodeMap[im]?.source});}else standard.push({from:m,to:im,kind:"STANDARD_LIBRARY_IMPORT",release:"Lean v4.19.0"});}active.delete(m);visited.add(m);order.push(m);}
 visit(E.module);
 ck("closure.reachable_exact",visited.size===C.nodes.length);
 ck("closure.topological_order",H.equal(order,C.topological_order));
 ck("closure.project_edges",H.equal(edges,C.edges));
 ck("closure.standard_edges",H.equal(standard,C.standard_edges));
 for(const n of C.nodes){
  ck("closure."+n.index+".whole_source",H.equal(H.textPin(n.full_source_utf8),n.source));
  ck("closure."+n.index+".imports",H.equal(Bimports(n.full_source_utf8),n.imports));
  if(n.status==="QUALIFIED_ACTUAL225"){
   const p=providers[n.qualification.provider_index];
   ck("closure."+n.index+".provider_row",H.equal(p,n.provider_row));
   ck("closure."+n.index+".provider_source",p?.module===n.module&&H.equal(p.source,n.source));
   ck("closure."+n.index+".provider_object",H.equal(p?.object,n.object));
   ck("closure."+n.index+".current_authority",H.equal(n.qualification.providers,W.PROVIDERS.pin));
  }else if(n.module===E.module){ck("closure.own_exact",H.equal(n.source,S.pin)&&n.full_source_utf8===S.raw);ck("closure.own_pending",n.status==="SUBJECT_SOURCE_ONLY_UNCOMPILED");}
  else {ck("closure."+n.index+".pending_no_provider",!providers.some(p=>p.module===n.module));ck("closure."+n.index+".pending_source",H.equal(n.qualification.source,n.source));}
 }
 const qrows=C.nodes.filter(n=>n.status==="QUALIFIED_ACTUAL225").map(n=>({module:n.module,source:n.source,object:n.object,provider_index:n.qualification.provider_index,provider_row:n.provider_row}));
 ck("qualification.complete_exact_rows",H.equal(Q.qualified_suppliers,qrows));
 ck("qualification.pending_exact",H.equal(Q.pending_suppliers,C.reviewed_pending_parents));
 ck("qualification.subject_pending",Q.own_source_qualified===false&&Q.native_invocations===0);
 ck("contracts.count",K.contracts.length===E.project_contracts);
 const owners=Object.fromEntries(K.whole_sources.map(o=>[o.module,o]));
 for(const [i,r]of K.contracts.entries()){
  const o=owners[r.module];ck("contract."+i+".owner_present",!!o);if(!o)continue;
  ck("contract."+i+".owner_identity",H.equal(H.textPin(o.full_source_utf8),o.source));
  ck("contract."+i+".current_source",H.equal(r.source,o.source)&&H.equal(o.source,nodeMap[r.module]?.source));
  ck("contract."+i+".public",r.private===false&&["public","public_imported"].includes(r.visibility.toLowerCase()));
  ck("contract."+i+".whole_body",o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck("contract."+i+".header",r.full_declaration.startsWith(r.full_header));
  ck("contract."+i+".body_identity",H.equal(H.textPin(r.full_declaration),r.declaration_identity));
  ck("contract."+i+".header_identity",H.equal(H.textPin(r.full_header),r.header_identity));
  ck("contract."+i+".byte_extents",H.utf8(o.full_source_utf8.slice(0,r.source_start_utf16)).length===r.source_start_byte&&H.utf8(o.full_source_utf8.slice(0,r.source_end_utf16)).length===r.source_end_byte);
 }
 for(const [i,o]of SDK.whole_sources.entries())ck("SDK.owner."+i,H.equal(H.textPin(o.full_source_utf8),o.source)&&/leanprover\/lean4\/(?:blob\/)?v4\.19\.0/.test(o.official_url));
 for(const r of SDK.contracts){const o=SDK.whole_sources.find(o=>o.source.git_blob===r.source.git_blob);
  ck("SDK."+r.index+".owner",!!o);if(!o)continue;
  ck("SDK."+r.index+".whole_body",o.full_source_utf8.slice(r.source_start_utf16,r.source_end_utf16)===r.full_declaration);
  ck("SDK."+r.index+".header",r.full_declaration.startsWith(r.full_header));
  ck("SDK."+r.index+".identities",H.equal(H.textPin(r.full_declaration),r.declaration_identity)&&H.equal(H.textPin(r.full_header),r.header_identity));
 }
 const natNames=[...new Set([...H.maskLean(S.raw).matchAll(/\bNat\.[A-Za-z_][A-Za-z0-9_']*/g)].map(m=>m[0]))];
 for(const name of natNames)ck("SDK.named_usage."+name,SDK.contracts.some(r=>r.qualified_name===name)||SDK.generated_declaration_bindings.some(r=>r.name===name));
 for(const g of SDK.generated_declaration_bindings)ck("SDK.generated."+g.name,SDK.contracts[g.contract_index]?.qualified_name===g.parent);
 if(I.name==="FiniteReturn"){
 const retained=P.RETAINED_SDK;
 for(const [i,r] of retained.contracts.entries())ck("SDK.retained_five."+i,SDK.contracts.some(s=>s.qualified_name===r.qualified_name&&s.full_header===r.full_header&&s.full_declaration===r.full_declaration&&H.equal(s.source,r.source)));
 const old=P.RETAINED_CONTRACT;
 ck("contract.retained_count",old.used_defining_contracts.length===5);
 for(const [i,r] of old.used_defining_contracts.entries())ck("contract.retained_full."+i,K.contracts[i].full_header===r.full_header&&K.contracts[i].full_declaration===r.full_declaration&&H.equal(K.contracts[i].source,r.source));
 const donor=K.credited_modulo_argument_donor,owner=owners[donor.module];
 ck("credited_modulo_argument.whole_donor",!!owner&&owner.full_source_utf8.slice(donor.source_start_utf16,donor.source_end_utf16)===donor.full_declaration&&H.equal(H.textPin(donor.full_declaration),donor.declaration_identity));
 ck("credited_modulo_argument.not_private_copy",K.literal_private_reuse.length===0);
}
 for(const parent of I.pending_parents){
  for(const [key,w]of Object.entries(parent.documents))ck("parent."+parent.module+"."+key+".whole",H.equal(H.textPin(w.raw),w.pin));
  const ps=parent.documents.SOURCE,pd=parent.documents.DRIVER,pa=JSON.parse(parent.documents.API.raw),pc=JSON.parse(parent.documents.CLOSURE.raw);
  ck("parent."+parent.module+".API_source",H.equal(pa.subject.source,ps.pin)&&H.equal(pa.subject.driver,pd.pin));
  ck("parent."+parent.module+".closure_root",pc.root===parent.module);
  ck("parent."+parent.module+".node",nodeMap[parent.module]?.full_source_utf8===ps.raw);
  for(const r of K.contracts.filter(r=>r.module===parent.module)){const found=(pa.own_declarations||pa.declarations?.complete_declarations||[]).find(d=>d.name===r.name);
   ck("parent."+parent.module+"."+r.name+".header",found?.full_header===r.full_header);
   ck("parent."+parent.module+"."+r.name+".body",found?.full_declaration===r.full_declaration);
  }
  if(parent.documents.PEER){const peer=JSON.parse(parent.documents.PEER.raw);
   ck("parent."+parent.module+".peer_subject",H.equal(peer.subject.source,ps.pin)&&H.equal(peer.subject.driver,pd.pin)&&H.equal(peer.subject.API,parent.documents.API.pin));
   ck("parent."+parent.module+".peer_closed",peer.status.startsWith("CLOSED")&&peer.findings.length===0);
  }else ck("parent."+parent.module+".peer_pending_explicit",["PENDING_DISTINCT_REVIEW","PENDING_DISTINCT_FULL_API_REVIEW"].includes(parent.peer_status));
 }
 for(const [i,r]of K.literal_private_reuse.entries()){
  const own=A.declarations.find(d=>d.name===r.subject_declaration);
  const parent=I.pending_parents.find(p=>p.module===r.donor_module),raw=parent.documents.SOURCE.raw;
  ck("literal_private."+i+".own_body",own?.full_declaration===r.donor_complete_body);
  ck("literal_private."+i+".donor_source",H.equal(parent.documents.SOURCE.pin,r.donor_source));
  ck("literal_private."+i+".donor_body",H.contractDeclarations(raw).some(d=>d.private&&d.name===r.donor_declaration&&d.full_declaration===r.donor_complete_body));
 }
 ck("WORK.source_driver",WORK.full_source_utf8===S.raw&&WORK.full_driver_utf8===D.raw);
 ck("WORK.complete_types",H.equal(WORK.complete_public_types,T.types));
 ck("WORK.no_execution",WORK.native_invocations===0&&WORK.source_compiler_invocations===0&&WORK.imported_driver_invocations===0);
 return {schema:"ROOT_SCALAR_RETURN_CONSUMER_PURE_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_STATIC_PACKET_PENDING_DISTINCT_REVIEW_AND_NATIVE",subject:{module:E.module,source:S.pin,driver:D.pin},comparison_count:comparisons.length,findings,comparisons,source_compiler_invocations:0,imported_driver_invocations:0,native_invocations:0,scope:"Whole immutable Root source/driver/type identities, retained distinct Frontier body review, complete project/SDK owners, and effective current225 dependency closure. Pending repaired/consumer sources stay unqualified. This performs no Lean elaboration or proof execution."};
}
