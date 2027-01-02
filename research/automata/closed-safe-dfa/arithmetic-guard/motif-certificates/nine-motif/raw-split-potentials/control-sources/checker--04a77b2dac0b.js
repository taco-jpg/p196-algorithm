function auditRawSplitPotential(I,R,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,ok:H.equal(a,b)}),ck=(name,b)=>checks.push({name,ok:b===true}),pinCache=new Map();
 const pin=s=>{if(!pinCache.has(s))pinCache.set(s,H.textPin(s));return pinCache.get(s);};
 const get=p=>{const s=R[p.git_blob];if(typeof s!=="string")throw Error("Missing blob "+p.git_blob);eq("blob."+p.git_blob,pin(s),p);return s;};
 const docs={};for(const[k,p]of Object.entries(I.documents))docs[k]=JSON.parse(get(p));
 const src=get(I.source),drv=get(I.driver),D=docs.DECLARATIONS,T=docs.TYPES,S=docs.SDK,G=docs.CLOSURE,Q=docs.QUALIFICATION,C=docs.CONTRACTS,W=docs.WORK,A=docs.ADDITION,U=docs.REUSE;
 const module="P196.OriginalMotifRawSplitPotential",imports=s=>[...H.maskLean(s).matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),norm=s=>s.replaceAll(module+".","").replace(/\s+/g," ").trim();
 eq("source.imports",imports(src),["Std","Lean.Elab.Tactic.Omega"]);eq("driver.imports",imports(drv),[module]);
 const ds=H.contractDeclarations(src),pub=ds.filter(d=>!d.private),audits=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
 eq("source.declarations",ds.length,10);eq("source.private",ds.filter(d=>d.private).length,7);eq("source.public",pub.length,3);eq("source.names",ds.map(d=>d.name),D.declarations.map(d=>d.name));
 eq("source.full_text",D.full_source_utf8,src);eq("driver.full_text",T.full_driver_utf8,drv);
 eq("source.audits",audits(src),T.ordered_axiom_audits);eq("driver.audits",audits(drv),T.ordered_axiom_audits);eq("audits.count",T.ordered_axiom_audits.length,3);
 ck("source.no_admission_or_alternate_evaluator",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(H.maskLean(src+"\n"+drv)));
 ck("source.no_grid_decision",!/\b(?:decide|native_decide)\b/.test(H.maskLean(src)));
 ck("source.finite_resource_settings",!/\b(?:maxRecDepth|maxHeartbeats)\s+0\b/.test(src));
 function ext(label,r,raw){eq(label+".extent",raw.slice(r.source_start_utf16,r.source_end_utf16),r.full_declaration);eq(label+".header",raw.slice(r.source_start_utf16,r.source_start_utf16+r.full_header.length),r.full_header);eq(label+".header_hash",pin(r.full_header),r.header_identity);eq(label+".declaration_hash",pin(r.full_declaration),r.declaration_identity);eq(label+".byte_start",H.utf8(raw.slice(0,r.source_start_utf16)).length,r.source_start_byte);eq(label+".byte_end",H.utf8(raw.slice(0,r.source_end_utf16)).length,r.source_end_byte);}
 for(const r of D.declarations){ext("own."+r.name,r,src);const d=ds.find(d=>d.name===r.name);eq("own."+r.name+".parsed_header",d.full_header,r.full_header);eq("own."+r.name+".parsed_body",d.full_declaration,r.full_declaration);eq("own."+r.name+".source",r.source,I.source);}
 for(const[k,d]of Object.entries(docs)){if(d.subject){eq("subject."+k+".source",d.subject.source,I.source);eq("subject."+k+".driver",d.subject.driver,I.driver);}}
 eq("types.count",T.types.length,3);
 for(const t of T.types){const d=D.declarations.find(d=>d.qualified_name===t.qualified_name);ck("type."+t.name+".public",!!d&&!d.private);eq("type."+t.name+".source_header",t.complete_source_type,d.full_header);eq("type."+t.name+".example_extent",drv.slice(t.driver_start_utf16,t.driver_end_utf16),t.complete_imported_example);eq("type."+t.name+".example_hash",pin(t.complete_imported_example),t.example_identity);eq("type."+t.name+".type_hash",pin(t.complete_imported_type),t.type_identity);eq("type."+t.name+".audit",t.axiom_audit,t.qualified_name);
 const head=t.complete_imported_example.slice(0,t.complete_imported_example.lastIndexOf(":=")).replace(/^example\s*/,"");let depth=0,at=-1;for(let j=0;j<head.length;j++){if("([{".includes(head[j]))depth++;if(")]}".includes(head[j]))depth--;if(depth===0&&head[j]===":"){at=j;break;}}
 const b=head.slice(0,at).trim(),type=(b?"∀ "+b+", ":"")+head.slice(at+1).trim();eq("type."+t.name+".actual_wrapper",norm(type),norm(t.complete_imported_type));
 if(t.name==="rawSplitPotential"){eq("type.definition.arrow",norm(type),"(Nat → Nat → Int) → Nat → Int");eq("type.definition.source",d.full_header,"def rawSplitPotential (F : Nat → Nat → Int) (q : Nat) : Int");}
 else eq("type."+t.name+".full_source_forall",norm(type),norm(H.typeFromHeader(d.full_header)));
 ck("type."+t.name+".actual_callee",t.complete_imported_example.slice(t.complete_imported_example.lastIndexOf(":=")+2).includes(t.qualified_name));
 }
 eq("project.contracts",C.contracts,[]);eq("project.owners",C.whole_sources,[]);eq("reuse.private_donors",U.literal_private_adapters,[]);eq("reuse.direct_calls",U.direct_public_uses,[]);eq("reuse.adapted",U.adapted_fragments,[]);
 eq("closure.one_node",G.nodes.length,1);eq("closure.own_source",G.nodes[0].source,I.source);eq("closure.own_full_source",G.nodes[0].full_source_utf8,src);eq("closure.own_status",G.nodes[0].status,"SOURCE_ONLY_UNCOMPILED");eq("closure.own_object",G.nodes[0].object,null);eq("closure.edges",G.edges,[]);eq("closure.standard",G.standard_edges,[{from:module,to:"Std"},{from:module,to:"Lean.Elab.Tactic.Omega"}]);eq("closure.topological",G.topological_order,[module]);eq("closure.counts",G.counts,{nodes:1,qualified:0,pending_parents:0,own_uncompiled:1});
 eq("qualification.rows",Q.qualified_parent_rows,[]);eq("qualification.pending",Q.pending_parents,[]);eq("qualification.authority",Q.current_authority,G.current_authority);eq("contracts.authority",C.current_authority,G.current_authority);
 const providers=JSON.parse(get(I.authority.providers)).providers,current=JSON.parse(get(I.authority.current)),rat=JSON.parse(get(I.authority.ratification));get(I.authority.adoption);
 eq("authority.providers",providers.length,195);eq("authority.consumed",current.count,1130);ck("authority.own_not_admitted",!providers.some(r=>r.module===module));eq("authority.graph",G.current_authority,I.authority);eq("authority.ratification",rat.actual_authority,{providers:I.authority.providers,current:I.authority.current,adoption:I.authority.adoption});
 eq("SDK.release",S.release,"Lean v4.19.0");eq("SDK.contracts",S.contracts.length,21);eq("SDK.owners",S.whole_sources.length,3);eq("SDK.anonymous",S.anonymous_defining_instances.length,2);
 const owners=new Map(S.whole_sources.map(w=>[w.module,w]));
 for(const w of S.whole_sources){eq("SDK.owner."+w.module,pin(w.full_source_utf8),w.source);ck("SDK.official."+w.module,/^https:\/\/(?:raw\.githubusercontent\.com\/leanprover\/lean4\/v4\.19\.0|github\.com\/leanprover\/lean4\/blob\/v4\.19\.0)\//.test(w.official_url));}
 for(const r of [...S.contracts,...S.anonymous_defining_instances]){const w=owners.get(r.module);ck("SDK.owner_present."+r.qualified_name,!!w);if(w){ext("SDK."+r.qualified_name,r,w.full_source_utf8);const before=w.full_source_utf8.slice(0,r.source_start_utf16),line=before.slice(before.lastIndexOf("\n")+1);ck("SDK.leading_attrs."+r.qualified_name,!line.includes("@["));}}
 const dec=S.contracts.find(r=>r.qualified_name==="Int.decLe");ck("SDK.prefixMax_decLe",!!dec&&dec.full_header.includes('@[extern "lean_int_dec_le"]')&&dec.full_declaration.includes("decNonneg _"));
 ck("SDK.no_private_call",!src.includes("Int.decNonneg"));eq("SDK.generated_count",S.generated_constructor_bindings.length,10);
 for(const b of S.generated_constructor_bindings){const r=S.contracts[b.contract_index];eq("SDK.generated."+b.name+".owner",r.qualified_name,b.owner);eq("SDK.generated."+b.name+".header",r.full_header,b.owner_header);eq("SDK.generated."+b.name+".source",r.source,b.source);}
 for(const w of S.default_import_route.whole_route_sources)eq("SDK.default."+w.module,pin(w.full_source_utf8),w.source);
 const om=S.inherited_Omega_SDK.full_boundary;eq("SDK.Omega.module",om.module,"Lean.Elab.Tactic.Omega");eq("SDK.Omega.source",pin(om.full_source_utf8),om.source);eq("SDK.Omega.frontend",pin(om.frontend.full_source_utf8),om.frontend.source);
 const st=S.explicit_standard_imports.find(w=>w.module==="Std");eq("SDK.Std.source",pin(st.full_source_utf8),st.source);
 eq("addition.source",A.after.source,I.source);eq("addition.driver",A.after.driver,I.driver);eq("addition.source_whole",A.after.source_utf8,src);eq("addition.driver_whole",A.after.driver_utf8,drv);eq("addition.before_empty",A.before,{source:null,driver:null,source_utf8:"",driver_utf8:""});
 const P=docs.SOURCE_PACKET;eq("packet.source",P.subject.full_source_utf8,src);eq("packet.driver",P.subject.full_driver_utf8,drv);eq("packet.no_project_imports",P.project_dependencies,[]);
 eq("scope.topics",W.mathematical_topics.length,8);ck("scope.all_source_splits",src.includes("hStep : ∀ a u : Nat, a ≤ 9 → u ≤ 9 → a + u = q"));ck("scope.actual_target_split",src.includes("(hTarget : a' + u' = q')"));ck("scope.no_default_zero",src.includes("| 0 => v 0"));ck("scope.constructed_attainment",src.includes("raw_split_potential_witness F q hq"));ck("scope.reset_gap_explicit",W.mathematical_topics.some(s=>s.includes("range[0,9]")&&s.includes("debt−6")));
 for(const[k,v]of Object.entries(W.execution))eq("execution."+k,v,0);
 return{schema:"P196_RAW_SPLIT_POTENTIAL_COMPLETE_STATIC_CHECKS_V1",subject:{module,source:I.source,driver:I.driver},comparisons:checks.length,checks,findings:checks.filter(c=>!c.ok),native_invocations:0,source_compiler_invocations:0,imported_driver_invocations:0,grid_evaluations:0,original_endpoint_requests:0,ref_mutations:0};
}

