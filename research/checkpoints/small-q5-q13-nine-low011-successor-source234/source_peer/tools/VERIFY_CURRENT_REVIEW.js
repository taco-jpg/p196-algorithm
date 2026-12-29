function review234TypeContracts(files) {
 const U=new Function(files["tools/TYPE_UTILITIES.js"]+";return {decls,telescope,balanced,compact,leanTypeAST,eraseScopedLiteralLets};")();
 const paths=["reference/NineMatchedAncestorPorts.lean","reference/ActualAncestorPhaseClosure.lean","reference/OneEightLow111SmallSurvivorSuccessor.lean","source/OneEightLow111FiveThirteenNineSuccessor.lean"];
 const names=["Matched","LowerMismatch","UpperMismatch","SmallLow110Survivor","SmallLow110SurvivingAt","SmallLow110SurvivingEntry","SmallMatchedNextRange","SmallLow011SelectedRows","SmallLow110NextSupport","SevenEightNineLow011Entry","SevenEightNineNextPhase","SevenEightNineSuccessorSupport"];
 const definitions=paths.flatMap(path=>U.decls(files[path]).filter(d=>d.kind==="def"&&names.includes(d.name)).map(d=>({...d,path})));
 const S=new Function(files["tools/STRICT_TYPE_UTILITIES.js"]+";return makeStrictReview;")()(U,definitions);
 const source=U.decls(files["source/OneEightLow111FiveThirteenNineSuccessor.lean"]).filter(d=>d.kind==="theorem"&&!d.private);
 const audit=U.decls(files["source/OneEightLow111FiveThirteenNineSuccessorAudit.lean"]),comparisons=[];
 for(const d of source){
  const literal=audit.find(x=>x.name==="literal_"+d.name),p=S.binders(d.header),q=S.binders(literal.header);
  for(let i=0;i<p.groups.length;i++)comparisons.push({kind:"binder_group",theorem:d.name,names:p.groups[i].names,group:i,...S.compare(p.groups[i].type,q.groups[i].type)});
  comparisons.push({kind:"complete_result",theorem:d.name,...S.compare(p.result,q.result)});
 }
 const parent=U.decls(files["reference/OneEightLow111SmallSurvivorSuccessor.lean"]).find(d=>d.name==="same_small_low110_surviving_next_support");
 const adapter=source.find(d=>d.name==="same_small_low110_five_thirteen_nine_successor");
 const current=S.expanded(U.telescope(adapter.header).result).ast,old=S.expanded(U.telescope(parent.header).result).ast;
 const parent_join={name:"complete_expanded_parent_first_conjunct",pass:current.op==="∧"&&JSON.stringify(current.left)===JSON.stringify(old),detail:{source_parent:parent.name,current_adapter:adapter.name,arithmetic_normalization:0,capture_avoiding_expansion:true}};
 return {definitions,comparisons,parent_join};
}

function review234Bindings(files, evidence, H) {
 const U=new Function(files["tools/TYPE_UTILITIES.js"]+";return {decls,telescope,balanced,compact,leanTypeAST,eraseScopedLiteralLets};")();
 const records=[]; const add=(name,pass,detail)=>records.push({name,pass:!!pass,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const fp=(text,pin)=>{const a=H.fingerprint(text);return ["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===pin[k]);};
 const sourcePath="source/OneEightLow111FiveThirteenNineSuccessor.lean";
 const auditPath="source/OneEightLow111FiveThirteenNineSuccessorAudit.lean";
 const source=files[sourcePath],audit=files[auditPath];
 const manifest=JSON.parse(evidence.manifest),readback=JSON.parse(evidence.readback),descriptor=JSON.parse(evidence.descriptor);
 const dep=JSON.parse(files["DEPENDENCY_STATUS.json"]), scope=JSON.parse(files["SOURCE_SCOPE.json"]);
 const sd=U.decls(source),ad=U.decls(audit),publics=sd.filter(d=>d.kind==="theorem"&&!d.private);
 const names=["same_seven_eight_nine_low011_successor","same_small_low110_five_thirteen_nine_successor"];
 add("complete_candidate_body_count",Object.keys(files).length===28&&manifest.body_count===28,Object.keys(files).length);
 add("exact_candidate_path_set",eq(Object.keys(files).sort(),Object.keys(manifest.files).sort()),Object.keys(files).sort());
 for(const [path,text]of Object.entries(files)){
  add("candidate_body:"+path,fp(text,manifest.files[path]),H.fingerprint(text));
  const r=readback.whole_bodies.find(x=>x.path===path);
  add("candidate_readback_binding:"+path,!!r&&r.whole_readback===true&&fp(text,r),r||null);
 }
 add("source_descriptor_binding",fp(source,descriptor.source),descriptor.source);
 add("audit_descriptor_binding",fp(audit,descriptor.audit),descriptor.audit);
 add("source_fixed_pin",H.fingerprint(source).git_blob_sha1==="90e303ba76367e9b06dd3dc5a65dab1a5a927c68",H.fingerprint(source));
 add("audit_fixed_pin",H.fingerprint(audit).git_blob_sha1==="b5f43db181900c69c02a05058c7baede445c9b95",H.fingerprint(audit));
 add("sole_project_import",eq([...source.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]),["OneEightLow111SmallSurvivorSuccessor"]),[...source.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]));
 add("audit_sole_current_import",eq([...audit.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]),["OneEightLow111FiveThirteenNineSuccessor"]),[...audit.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]));
 add("public_declaration_names",eq(publics.map(d=>d.name),names),publics.map(d=>d.name));
 add("literal_declaration_names",eq(ad.map(d=>d.name),names.map(n=>"literal_"+n)),ad.map(d=>d.name));
 add("top_level_declaration_inventory",sd.length===12&&sd.filter(x=>x.private).length===7&&sd.filter(x=>x.kind==="def").length===3,sd.map(x=>({name:x.name,kind:x.kind,private:x.private})));
 add("strict_options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&audit.includes("set_option autoImplicit false")&&audit.includes("set_option Elab.async false"),"Both complete files");
 const noQueries=source.replace(/^#(?:check|print axioms).*$/gm,"");
 add("no_unproved_or_unsafe_declaration",!/\b(?:sorry|admit|axiom|unsafe|partial|native_decide)\b/.test(noQueries),"Source lexical scan, not native validation");
 add("no_unknown_by_contra_tactic",!/\bby_contra\b/.test(source),"Known environment boundary retained");
 add("source_namespace",source.includes("namespace P196.Research.OneEightLow111FiveThirteenNineSuccessor\n")&&source.trimEnd().endsWith("end P196.Research.OneEightLow111FiveThirteenNineSuccessor"),"Exact module namespace");
 add("audit_namespace",audit.includes("namespace P196.Research.OneEightLow111FiveThirteenNineSuccessorAudit\n")&&audit.trimEnd().endsWith("end P196.Research.OneEightLow111FiveThirteenNineSuccessorAudit"),"Exact literal namespace");
 const queries=s=>[...s.matchAll(/^#(check|print axioms)\s+(\S+)\s*$/gm)].map(m=>[m[1],m[2]]);
 const expected=names.flatMap(n=>[["check",n],["print axioms",n]]);
 const expectedAudit=names.flatMap(n=>[["check","literal_"+n],["print axioms","literal_"+n]]);
 add("source_ordered_four_queries",eq(queries(source),expected),queries(source));
 add("audit_ordered_four_queries",eq(queries(audit),expectedAudit),queries(audit));
 add("descriptor_query_inventory",eq(descriptor.query_inventory.source,expected)&&eq(descriptor.query_inventory.audit,expectedAudit)&&descriptor.query_inventory.source_outputs===4&&descriptor.query_inventory.audit_outputs===4,descriptor.query_inventory);
 const importedParent=files["reference/OneEightLow111SmallSurvivorSuccessor.lean"];
 const parentDecls=U.decls(importedParent),parentAudit=files["reference/OneEightLow111SmallSurvivorSuccessorAudit.lean"];
 add("whole_accepted228_source",fp(importedParent,dep.source),dep.source);
 add("whole_accepted228_audit",fp(parentAudit,dep.audit),dep.audit);
 add("whole_accepted228_admission",fp(files["reference/ACTUAL228_ROOT_COMPONENT_ADMISSION.json"],dep.admission),dep.admission);
 add("whole_accepted228_transport",fp(files["reference/ACTUAL228_OBJECT_TRANSPORT.json"],dep.object_transport),dep.object_transport);
 add("accepted228_publication",dep.publication==="098ee3a5d04930cebaf8db06120f5754e10c7fe9"&&dep.parent_status==="ACTUALLY_ADMITTED",dep.publication);
 const admission=JSON.parse(files["reference/ACTUAL228_ROOT_COMPONENT_ADMISSION.json"]);
 const transport=JSON.parse(files["reference/ACTUAL228_OBJECT_TRANSPORT.json"]);
 add("accepted228_object_identity",admission.actual_generated_object.sha256==="bf4f9da537c4e65de60d566fb8633a70af530448c15d05ff05215aa74d7d2039",admission.actual_generated_object);
 add("accepted228_transport_original",transport.original_object.sha256==="bf4f9da537c4e65de60d566fb8633a70af530448c15d05ff05215aa74d7d2039"&&transport.parts.length===10,transport.original_object);
 const reuse=JSON.parse(files["EXACT_HELPER_REUSE.json"]);
 const origins=[...parentDecls,...U.decls(files["reference/OneEightLow111ZeroNineFiniteRun.lean.txt"])];
 add("six_reuse_records",reuse.length===6&&reuse.every(x=>x.new_math_credit===0),reuse.map(x=>x.name));
 for(const r of reuse){
  const current=sd.find(x=>x.name===r.name), origin=origins.find(x=>x.name===r.name&&x.block===r.whole_body);
  add("whole_helper_reuse:"+r.name,!!current&&!!origin&&current.block===origin.block&&current.block===r.whole_body,{origin:r.origin,new_math_credit:r.new_math_credit});
 }
 add("whole_room_helper_source",fp(files["reference/OneEightLow111ZeroNineFiniteRun.lean.txt"],dep.room_helper_origin),dep.room_helper_origin);
 const parent=parentDecls.find(x=>x.name==="same_small_low110_surviving_next_support");
 if(!parent)throw Error("Exact parent public declaration not found");
 const adapter=publics[1];
 add("original17_telescope_exact",U.telescope(adapter.header).telescope===U.telescope(parent.header).telescope,{current:U.telescope(adapter.header).telescope,parent:U.telescope(parent.header).telescope});
 const result=U.telescope(adapter.header).result,parentResult=U.telescope(parent.header).result;
 add("whole_parent_result_first_conjunct",U.compact(result).startsWith(U.compact(parentResult)+" ∧"),{parent_result:parentResult,current_result:result});
 add("whole_parent_proof_value_retained",adapter.body.includes("have previous :=")&&adapter.body.includes("refine ⟨previous,?_,?_⟩"),"Original theorem result returned as first conjunct");
 for(let j=0;j<publics.length;j++){
  const d=publics[j],l=ad[j],p=U.telescope(d.header),q=U.telescope(l.header);
  add("arity:"+d.name,p.args.length===[18,17][j]&&q.args.length===[18,17][j],{source:p.args.length,literal:q.args.length});
  add("argument_order:"+d.name,eq(p.args,q.args),p.args);
  add("fully_applied_literal:"+d.name,U.compact(l.body)==="by exact "+d.name+" "+p.args.join(" "),U.compact(l.body));
  add("complete_header_balance:"+d.name,U.balanced(d.header)&&U.balanced(l.header),"Source and complete literal headers");
 }
 for(const c of evidence.type_comparisons){
  add("full_type:"+c.theorem+":"+c.kind+":"+(c.group??"result"),c.pass,{group:c.group,names:c.names,source_expansions:c.source_expansions,literal_expansions:c.literal_expansions});
 }
 add("full_literal_coverage",evidence.type_comparisons.length===30&&evidence.type_comparisons.filter(x=>x.kind==="complete_result").length===2&&publics.reduce((n,d)=>n+U.telescope(d.header).args.length,0)===35,{binder_types:35,binder_group_comparisons:28,whole_results:2,arithmetic_normalization:0});
 add("exact_twelve_definition_templates",evidence.definitions.length===12&&new Set(evidence.definitions.map(x=>x.name)).size===12,evidence.definitions.map(x=>x.name));
 const allLiteralTypes=ad.map(d=>U.telescope(d.header).telescope+" "+U.telescope(d.header).result).join("\n");
 add("no_unexpanded_project_predicates_in_literals",evidence.definitions.every(d=>!new RegExp("\\b"+d.name+"\\b").test(allLiteralTypes)),evidence.definitions.map(d=>d.name));
 add("free_reflected_bit_retained",source.includes("c≤1")&&source.includes("Q i=17+c")&&source.includes("(Q i=17 → U j≤7)")&&source.includes("(Q i=18 → 7≤U j)"),"Complete source definition and both conditional bounds");
 add("same_shifted_adapters",result.includes("SevenEightNineSuccessorSupport P U W L (i+1) 8")&&result.includes("SevenEightNineSuccessorSupport P U W L (i+1) 7"),"Same P/U/W/L and original successor index");
 add("no_added_caller_assumption_metadata",scope.caller_width_or_future_premise_added===false&&scope.whole_original17_retained===true&&scope.same_P_U_index_and_selected_base===true,scope);
 add("new_source_status",scope.status==="SOURCE_ONLY_UNCOMPILED"&&dep.new234_native_admission===null,{status:scope.status,native:dep.new234_native_admission});
 const history=JSON.parse(files["AUTHOR_OBSERVATIONS.json"]);
 add("prefreeze_failure_preserved",history.observations.some(x=>x.error==="LowerMismatch definition count 0"&&x.source_changed===false&&x.audit_generated===false),history);
 add("source_corrections_zero",history.source_corrections===0&&history.audit_corrections===0,{source:history.source_corrections,audit:history.audit_corrections});
 return {schema:"p196-source234-independent-comparisons-v1",status:records.every(x=>x.pass)?"PASS":"FAIL",comparisons:records.length,failed:records.filter(x=>!x.pass),records,old_author_suite_executed:false,native_executed:false};
}
function verifyCurrent234Review(files,custody,H){
 const type=review234TypeContracts(files);
 const result=review234Bindings(files,{...custody,type_comparisons:type.comparisons,definitions:type.definitions},H);
 result.records.push(type.parent_join);
 result.comparisons=result.records.length;
 result.failed=result.records.filter(x=>!x.pass);
 result.status=result.failed.length?"FAIL":"PASS";
 return {result,type};
}
