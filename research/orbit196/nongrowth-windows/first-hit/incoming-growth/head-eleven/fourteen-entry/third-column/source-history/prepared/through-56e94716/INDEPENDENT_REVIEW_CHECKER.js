function runAdditionalCurrentReview(I,H) {
 const rows=[];
 const check=(id,condition,detail={})=>{rows.push({id,pass:!!condition,...detail});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const U=new Function(I.types.reader.text+";return {makeTypeReader,scheduledTypeSyntax,normalizeDefinitionalNot};")();
 const R=U.makeTypeReader();
 const syntax=U.scheduledTypeSyntax;
 const nat=a=>{if(!Array.isArray(a))return a;if(a[0]==="bind"){let ty=a[3];if(ty===null){if(!/^(?:i|j|u|_literal[0-9]+)$/.test(a[2]))throw Error("Untyped binder "+a[2]);ty=["id","Nat"];}return["bind",a[1],a[2],nat(ty),nat(a[4])];}return a.map(x=>Array.isArray(x)?nat(x):x);};
 const norm=a=>U.normalizeDefinitionalNot(R.normalizer({})(nat(a)));
 const complete=d=>d.groups.reduceRight((a,g)=>["bind","∀",g.name,g.ast,a],d.resultAst);
 const source=R.strip(I.source),audit=R.strip(I.audit);
 for(const [role,pin] of Object.entries(I.expected)){
   check("whole_input_identity_"+role,eq(H.fingerprint(I.raw_inputs[role]),pin),{pin});
 }
 const interfaces=I.types.interfaces.map(x=>x.name);
 check("public_source_inventory",eq([...source.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),interfaces));
 check("public_literal_inventory",eq([...audit.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),interfaces.map(x=>x+"_literal")));
 check("direct_source_imports",eq(I.source.split("\n").filter(x=>/^import /.test(x)),["import Actual196FirstHitElevenReturnSourceSevenCore","import P196.Actual196ThreeTwoObstruction"]));
 check("literal_import",eq(I.audit.split("\n").filter(x=>/^import /.test(x)),["import Actual196FirstHitElevenFourteenThirdCore"]));
 check("source_namespace",source.includes("namespace Direct196Nongrowth.FirstHitElevenFourteenThird\n"));
 check("literal_namespace",audit.includes("namespace Direct196Nongrowth.FirstHitElevenFourteenThirdLiteralAudit\n"));
 for(const [role,raw] of [["source",source],["audit",audit]]){
   check(role+"_strict_options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 2000000"].every(x=>raw.includes(x)));
   check(role+"_no_proof_bypass",!/\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(raw));
 }
 for(const name of interfaces){
   const d=R.declaration(syntax(I.source),name),a=R.declaration(syntax(I.audit),name+"_literal");
   const expected="by exact Direct196Nongrowth.FirstHitElevenFourteenThird."+name+" "+d.groups.map(x=>x.name).join(" ");
   check("literal_exact_complete_call_"+name,a.body.replace(/\s+/g," ").trim()===expected);
   check("public_no_finite_orbit_computation_"+name,!/\b(?:decide|native_decide)\b/.test(d.body));
 }
 const sourceQueries=interfaces.flatMap(x=>["#check Direct196Nongrowth.FirstHitElevenFourteenThird."+x,"#print axioms Direct196Nongrowth.FirstHitElevenFourteenThird."+x]);
 const auditQueries=interfaces.flatMap(x=>["#check Direct196Nongrowth.FirstHitElevenFourteenThirdLiteralAudit."+x+"_literal","#print axioms Direct196Nongrowth.FirstHitElevenFourteenThirdLiteralAudit."+x+"_literal"]);
 check("eight_ordered_source_outputs",eq(I.source.split("\n").filter(x=>/^#(?:check|print)/.test(x)),sourceQueries));
 check("eight_ordered_literal_outputs",eq(I.audit.split("\n").filter(x=>/^#(?:check|print)/.test(x)),auditQueries));
 for(const [name,origin] of Object.entries(I.types.definition_origins)){
   if(!origin.raw)continue;
   const src=I.sourcesByBlob[origin.pin.git_blob_sha1];
   if(typeof src!=="string")throw Error("Missing definition source "+name);
   const d=R.defFrom(syntax(src),name),declared=R.defFrom(syntax(origin.raw),name);
   check("definition_origin_"+name,eq(norm(d.ast),norm(declared.ast))&&eq(d.params,declared.params),{origin:origin.pin});
   const mapped=I.types.definitions[name];
   check("definition_AST_"+name,eq(norm(d.ast),norm(mapped.ast))&&eq(d.params,mapped.params));
 }
 for(const name of ["ActualWidth","ActualColumns","NongrowthRun"]){
   const d=I.types.definitions[name],q=I.types.definition_origins[name].qualified_name;
   check("original_qualified_constant_"+name,d.params.length===0&&eq(d.ast,["id",q]),{qualified:q});
 }
 const child=R.declaration(syntax(I.source),"same_selected_fourteen_return_third_nine");
 const parent=R.declaration(syntax(I.sources.sourceSeven),"same_selected_eleven_return_terminal_eight");
 check("complete_parent_telescope_retained",eq(child.groups,parent.groups));
 check("whole_parent_result_first_conjunct",eq(norm(complete({...child,resultAst:child.resultAst[2]})),norm(complete(parent))));
 check("same_parent_witness_extraction",child.body.includes("have selected := parent.2 three outer")&&child.body.includes("obtain ⟨r,count,time,entry,heads,edges,width,atMostOne,first,oneResult,nineResult⟩")&&child.body.includes("refine ⟨r,count,time,entry,heads,edges,width,atMostOne,first,\n    oneResult,nineResult,?_⟩"));
 check("same_return_edge_zero",child.body.includes("edges 0 (by omega)")&&child.body.includes("have index : t-k=r+3 := by omega"));
 check("same_canonical_third_transport",child.body.includes("exact actual_third_room (t-k)")&&child.body.includes("(columns 2 room).symm.trans actualThird"));
 const entry=R.defFrom(syntax(I.source),"FourteenElevenEntry");
 const oldEntry=R.defFrom(syntax(I.sources.headEleven),"OuterElevenEntry");
 check("fourteen_entry_is_exact_old_first_alternative",eq(norm(entry.ast),norm(oldEntry.ast[2])));
 const data=R.defFrom(syntax(I.source),"FourteenReturnThirdData"),oldData=R.defFrom(syntax(I.sources.sourceSeven),"SevenReturnTerminalData");
 const marker=" ∧\n    (count=1 → FourteenElevenEntry r →";
 const cut=data.raw.body.lastIndexOf(marker);
 check("selected_new_data_only_appends_correlated_third",cut>=0&&eq(norm(R.parse(data.raw.body.slice(0,cut))),norm(oldData.ast))&&eq(data.params,oldData.params));
 for(const spec of I.api_specs){
   const raw=I.sources[spec.sourceKey],clean=R.strip(raw);
   const match=new RegExp("^theorem\\s+"+spec.name+"\\b","m").exec(clean);
   check("public_API_"+spec.name,!!match,{source:I.sourcePins[spec.sourceKey],qualified:spec.qualified});
   if(!match)continue;
   const end=clean.indexOf(":=",match.index);
   const actual=clean.slice(match.index,end).trim();
   check("complete_API_header_"+spec.name,actual===spec.header,{header_sha256:H.fingerprint(actual).sha256});
 }
 const admission=JSON.parse(I.sources.sourceSevenAdmission);
 check("parent_actual_admission",admission.status==="ROOT_ADMITTED_STRICT_COMPILE_DEFAULT_KERNEL_REPLAY_COMPLETE_LITERAL_AUDIT"&&admission.actual.conclusion==="success"&&admission.source.git_blob_sha1===I.sourcePins.sourceSeven.git_blob_sha1&&admission.full_literal_audit.git_blob_sha1===I.sourcePins.sourceSevenAudit.git_blob_sha1);
 const historical=JSON.parse(I.sources.historicalMetadataReview);
 check("historical_three_two_authority_qualified",historical.conclusion==="EXISTING_NATIVE_THREE_STAGE_AUTHORITY_RECOVERED_NO_NEW_PROOF"&&historical.source.git_blob_sha1===I.sourcePins.threeTwoImport.git_blob_sha1&&historical.operations.new_native===0);
 check("closed_scalar_proofs_kernel_only",R.declaration(syntax(I.source),"entry_second_scalar").body.includes("by decide")&&R.declaration(syntax(I.source),"return_third_scalar").body.includes("by decide")&&!source.includes("native_decide"));
 check("room_derived_from_actual_numeric_width",source.includes("private theorem actual_fourteen_room")&&source.includes("have small : ∀ s : Fin 6, ActualHead s.val≠14 := by decide")&&source.includes("have lower := actual_numeric_width_lower t"));
 check("actual_inverse_extraction_precedes_relation",source.indexOf("obtain ⟨e,K,canE,width,columns⟩")<source.indexOf("have relation := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix"));
 check("no_source_edit_requested",I.source===I.raw_inputs.source&&I.audit===I.raw_inputs.audit);
 return {schema:"p196-independent-current-source-comparisons-v1",rows,passed:rows.filter(x=>x.pass).length,total:rows.length,failed:rows.filter(x=>!x.pass)};
}