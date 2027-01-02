function reviewSeam(I,A,H){
 const C=[],eq=(n,a,b)=>C.push({name:n,ok:H.equal(a,b)}),ck=(n,v)=>C.push({name:n,ok:!!v}),D=I.documents,S=I.source.raw,V=I.driver.raw,ds=H.contractDeclarations(S),api=A.API;
 for(const k of ["source","driver"])eq("API "+k,api[k],I.subject[k]);
 eq("source raw",S,A.source);eq("driver raw",V,A.driver);eq("API identity",H.textPin(A.raw),A.pin);
 for(const[k,path]of Object.entries({DECLARATIONS:["complete_declarations"],TYPES:["full_type_packet"],CONTRACTS:["used_defining_contracts"],SDK:["standard_library_contracts","document"],CLOSURE:["dependency_closure"],QUALIFICATION:["current_qualification"],REUSE:["literal_reuse","document"],WORK:["WORK"],ADDITION:["whole_addition"]})){
 let x=api;for(const z of path)x=x[z];eq("API document "+k,x,I.document_pins[k]);
 }
 eq("API whole declarations",api.own_declarations,D.DECLARATIONS.declarations);
 eq("API full types",api.public_types,D.TYPES.types);
 eq("API full driver",api.complete_public_type_driver.full_driver_utf8,V);
 eq("API complete driver identity",api.complete_public_type_driver.source,I.subject.driver);
 eq("API full contracts",api.direct_defining_contracts,D.CONTRACTS.contracts);
 eq("API SDK rows",api.standard_library_contracts.complete_contracts,D.SDK.contracts);
 eq("API authority",api.current_authority,D.CLOSURE.current_authority);
 const pub=ds.filter(x=>!x.private);
 eq("four declarations",ds.length,4);eq("three public",pub.length,3);
 for(let j=0;j<pub.length;j++){const d=pub[j],t=D.TYPES.types[j];eq("header "+d.name,t.complete_source_type,d.full_header);eq("full type "+d.name,t.complete_imported_type,H.typeFromHeader(d.full_header));ck("driver full type "+d.name,V.includes(t.complete_imported_type));ck("source audit "+d.name,S.includes("#print axioms "+api.module+"."+d.name));ck("driver audit "+d.name,V.includes("#print axioms "+api.module+"."+d.name));}
 const b=n=>ds.find(d=>d.name===n).full_declaration;
 ck("full Frame source equality",pub[0].full_header.includes("(hsource : a = a')"));
 ck("carry uniqueness exact two applications",b("motif_edge_overflow_source_eq").includes("motif_edge_carry e 0).symm.trans")&&b("motif_edge_overflow_source_eq").includes("motif_edge_carry e' 0)"));
 ck("endpoint actual return symmetry",b("returned_endpoint_edge").includes("edge_source_transport (e 0 hp) hreturn.symm"));
 ck("complete endpoint type",pub[1].full_header.includes("MotifEdge (f p) (f 1)"));
 ck("arbitrary next target",pub[2].full_header.includes("{b : Frame}"));
 ck("exact cyclic original index",pub[2].full_header.includes("(e ((j+1) % p) (Nat.mod_lt (j+1) hp)).overflow"));
 ck("interior exact modulo",b("returned_next_edge_overflow").includes("Nat.mod_eq_of_lt hnext"));
 ck("last phase derived",b("returned_next_edge_overflow").includes("have hlast : j+1 = p := by omega"));
 ck("last phase actual return",b("returned_next_edge_overflow").includes("simpa only [hlast, Nat.mod_self] using hreturn"));
 ck("last equality source uniqueness",b("returned_next_edge_overflow").includes("exact motif_edge_overflow_source_eq nextEdge"));
 ck("only equality elimination donor",b("edge_source_transport").endsWith("cases ha\n  exact ⟨e, rfl⟩"));
 eq("16 qualified",D.CLOSURE.counts.qualified,16);eq("zero pending",D.CLOSURE.counts.pending,0);
 for(const n of D.CLOSURE.nodes.filter(n=>n.module!==api.module)){const p=A.providers.find(p=>p.module===n.module);ck("current owner "+n.module,!!p);eq("current source "+n.module,p.source,n.source);eq("current object "+n.module,p.object,n.object);}
 for(const k of ["native_invocations","source_compiler_invocations","imported_driver_invocations","grid_evaluations"])eq(k,api[k],0);
 return{schema:"P196_RETURN_SEAM_INDEPENDENT_SOURCE_TYPE_API_CHECKS_V1",comparisons:C.length,checks:C,findings:C.filter(x=>!x.ok),source_only:true};
}
