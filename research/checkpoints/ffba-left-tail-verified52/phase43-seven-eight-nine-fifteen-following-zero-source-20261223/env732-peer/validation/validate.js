(input,H,P,T,G)=>{
const checks=[];
const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const norm=s=>P.maskLean(T.strip(s)).replace(/\s/g,"");
const files=input.files, source=files["RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenFollowingZero.lean"];
const facts=P.sourceFacts(source), own=Object.fromEntries(facts.declarations.map(d=>[d.name,d]));
const binding=JSON.parse(files["BINDING.json"]), bank=JSON.parse(files["full_supplier_sources.json"]);
const contracts=JSON.parse(files["complete_project_contracts.json"]), standards=JSON.parse(files["complete_standard_contracts.json"]);
const aliases=JSON.parse(files["complete_alias_targets.json"]), ctors=JSON.parse(files["complete_constructor_definitions.json"]);
const core=JSON.parse(files["authority/core655.json"]), pairs=Object.fromEntries(core.pairs.map(p=>[p.module,p]));
const suppliers=JSON.parse(files["full_supplier_bindings.json"]);
const sourceFacts=Object.fromEntries(Object.entries(bank).map(([n,b])=>[n,P.sourceFacts(b.text)]));
const decl=(module,name)=>sourceFacts[module].declarations.filter(d=>d.name===name);
const byName=name=>contracts.find(c=>c.name===name);
const def=name=>{const c=byName(name);return decl(c.module,name)[0];};
const expectedSource={bytes:32745,sha256:"6c88e2bbace3f765fe6c73a9c8d68fdbeab6e6057202a281192c2004c726443c",git_blob:"be9d51937a8d1d36d729f41c8225df36fd210bc6"};
for(const k of ["bytes","sha256","git_blob"])check("subject."+k,H.id(source)[k]===expectedSource[k]);
check("subject.author_map.source",same(input.source,expectedSource)||input.source.sha256===expectedSource.sha256);
check("author.packet.files39",Object.keys(files).length===39);
check("author.binding.rows38",binding.files.length===38);
check("author.binding.unique",new Set(binding.files.map(r=>r.path)).size===38);
for(const r of binding.files){
 const got=typeof files[r.path]==="string"?H.id(files[r.path]):null;
 check("author.binding."+r.path,got&&["bytes","sha256","git_blob"].every(k=>got[k]===r[k]));
}
check("subject.direct_import",same(facts.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenLateZero"]));
check("subject.bodies10",facts.bodies.length===10);
check("subject.abbrev1",facts.declarations.filter(d=>d.kind==="abbrev").length===1);
check("subject.audits9",facts.audits.length===9);
check("subject.private1",facts.declarations.filter(d=>d.private).map(d=>d.name).join()==="small_head_reverse_one_nine");
check("subject.no_holes_or_new_axioms",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(P.maskLean(source)));
for(const text of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])
 check("subject.option."+text,source.includes(text));
check("subject.only_small_scalar_omega",(P.maskLean(source).match(/\bomega\b/g)||[]).length===1&&own.small_head_reverse_one_nine.complete.includes("omega"));
const ownRecords=JSON.parse(files["own_complete_declarations.json"]);
check("subject.own_record_count",ownRecords.length===facts.declarations.length);
for(const r of ownRecords){const d=own[r.name];check("subject.own_complete."+r.name,!!d&&(r.full===d.complete&&r.header===(d.kind==='theorem'?d.header:d.complete)&&same(r.identity,H.id(d.complete))));}
check("authority.core_pin",same(H.id(files["authority/core655.json"]),{bytes:281394,sha256:"fb12b2426194e3acd582ffbdf53dde524badb3cda09d8e21db46153ae7318e90",git_blob:"fba88f993fa7c587435a52eca48f25ceb06e8a9c"}));
check("authority.intake_pin",same(H.id(files["authority/acceptance655.json"]),{bytes:19834,sha256:"869f4c6106b8a369aa8ee2adf8cf82eb98db461287685553ddc5fcd87258a38e",git_blob:"74655faf6cd695386100fe427abce8d60cf7562e"}));
check("authority.count655",core.accepted_count===655&&core.pairs.length===655);
check("suppliers.count38",Object.keys(bank).length===38&&suppliers.length===38);
const supplierRows=[];
for(const [module,b]of Object.entries(bank)){
 const id=H.id(b.text),p=pairs[module],s=suppliers.find(r=>r.module===module),fs=sourceFacts[module];
 check("supplier.identity."+module,["bytes","sha256","git_blob"].every(k=>id[k]===b[k]));
 check("supplier.binding."+module,s&&["bytes","sha256","git_blob"].every(k=>s[k]===id[k]));
 check("supplier.imports."+module,!p||same(fs.imports,p.imports));
 check("supplier.authority."+module,p?s.status==="ACCEPTED655_EXACT_SOURCE"&&p.source_sha256===id.sha256&&same(p,s.accepted_tuple):s.status!=="ACCEPTED655_EXACT_SOURCE");
 supplierRows.push({module,...id,status:p?"ACCEPTED655_EXACT_SOURCE":"SOURCE_REVIEWED_NATIVE_PENDING",...(p?{accepted_ordinal:core.pairs.findIndex(x=>x.module===module)+1,accepted_tuple:p}:{})});
}
check("suppliers.exact_accepted13",supplierRows.filter(s=>s.status==="ACCEPTED655_EXACT_SOURCE").length===13);
check("suppliers.pending25",supplierRows.filter(s=>s.status==="SOURCE_REVIEWED_NATIVE_PENDING").length===25);
check("opening_rows.accepted655",pairs["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenOpeningRows"].source_sha256==="7f4cd2bf82cf281f791251b89e84724d487fad261f607b71b13e0e012c44370e");
check("even_opening.pending432406",bank["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEvenOpening"].sha256.startsWith("432406")&&!pairs["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEvenOpening"]);
const projectRows=[];
check("project.contract_count50",contracts.length===50);
for(const c of contracts){
 const ds=decl(c.module,c.name),d=ds[0],id=H.id(c.contract),b=bank[c.module];
 check("project.unique."+c.name,ds.length===1);
 check("project.full_contract."+c.name,d&&(c.contract===d.header||c.contract===d.complete));
 check("project.contract_identity."+c.name,id.bytes===c.bytes&&id.sha256===c.sha256&&id.git_blob===(c.git_blob||c.git_blob_computed));
 check("project.full_source."+c.name,same(H.id(b.text),c.full_source_identity)&&c.full_source_locator==="full_supplier_sources.json#/"+c.module);
 projectRows.push({module:c.module,name:c.name,kind:d?.kind,complete_contract:c.contract,identity:id,full_source_identity:H.id(b.text),scope:d?.kind==="theorem"?"EXACT_COMPLETE_HEADER_BODY_REUSED_FROM_BOUND_SOURCE":"EXACT_COMPLETE_DEFINITION"});
}

check("standard.interfaces42",standards.length===42);
const stdPaths=[...new Set(standards.map(x=>x.full_source_path))],standardRows=[];
check("standard.full_sources8",stdPaths.length===8);
for(const r of standards){
 const full=files[r.full_source_path],id=H.id(r.complete_declaration);
 check("standard.full_source."+r.name,typeof full==="string"&&same(H.id(full),r.full_source_identity));
 check("standard.full_declaration."+r.name,full.includes(r.complete_declaration)&&same(id,r.identity));
 check("standard.not_attribute_only."+r.name,/\b(theorem|def|instance|inductive|class|builtin_dsimproc)\b/.test(P.maskLean(r.complete_declaration)));
 standardRows.push({...r,reviewed_complete:true});
}
check("standard.reducer_namespace",files["standard_sources/Lean/Meta/Tactic/Simp/BuiltinSimprocs/Nat.lean"].includes("namespace Nat\nopen Lean Meta Simp"));
check("standard.constructors5",ctors.length===5);
for(const r of ctors){
 const full=files[r.exact_packet_source_path],id=H.id(r.complete_definition);
 check("constructor.full_exact."+r.name,typeof full==="string"&&full.includes(r.complete_definition));
 check("constructor.identity."+r.name,["bytes","sha256"].every(k=>id[k]===r[k])&&id.git_blob===(r.git_blob||r.git_blob_computed));
 check("constructor.full_source."+r.name,H.id(full).sha256===(r.source_sha256||r.source_identity.sha256));
}
const allAliasUses=[...new Set(P.maskLean(source).match(/\bffba_[A-Za-z0-9_]+\b/g)||[])].sort();
check("aliases.exact12",aliases.length===12&&same(aliases.map(a=>a.name).sort(),allAliasUses));
check("aliases.new3",aliases.filter(a=>a.new_alias).length===3);
const aliasRows=[];
for(const a of aliases){
 const defining=a.new_alias?source:bank[a.defining_module].text,ds=decl(a.target_module,a.target_name),d=ds[0];
 check("alias.macro_exact."+a.name,defining.includes(a.complete_macro));
 check("alias.identifier_only."+a.name,a.complete_macro.includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore")&&a.complete_macro.includes(String.fromCharCode(96)+a.target_module)&&a.complete_macro.includes(String.fromCharCode(96)+a.qualified_target));
 check("alias.unique_private_target."+a.name,ds.length===1&&d.private===true);
 check("alias.complete_body."+a.name,d&&d.complete===a.complete_target_body&&d.header===a.complete_target_header);
 check("alias.full_target_source."+a.name,same(H.id(bank[a.target_module].text),a.target_source));
 check("alias.defining_source."+a.name,same(H.id(defining),a.defining_source));
 aliasRows.push({...a,reviewed_complete:true,current_accepted_source:!!pairs[a.target_module]});
}
const layouts=[];
const rhs=name=>G.rhs(def(name));
const substitute=(s,map)=>s.replace(/\b[A-Za-z][A-Za-z0-9_]*\b/g,t=>map[t]||t);
function bindLayout(label,contract,outerNames,witnessNames,fieldNames,rename,pattern,expectedCount){
 const d=def(contract),r=G.rhs(d),ei=r.indexOf("∃");
 const outer=ei<0?[]:T.andParts(r.slice(0,ei)).filter(s=>s.trim()!=="");
 const ex=ei<0?null:G.existsFields(r.slice(ei));
 const fs=ex?ex.fields:T.andParts(r);
 const actual=pattern.exec(source);
 const expected=[...outerNames,...witnessNames,...fieldNames];
 check("layout."+label+".source_obtain",actual&&same(actual[1].split(",").map(s=>s.trim()),expected));
 check("layout."+label+".field_count",fs.length===expectedCount&&fieldNames.length===expectedCount);
 check("layout."+label+".outer_count",outer.length===outerNames.length);
 if(ex)check("layout."+label+".witness_count",ex.binders.slice(0,ex.binders.indexOf(":")).replace(/[()]/g,"").trim().split(/\s+/).length===witnessNames.length);
 const rows=fs.map((type,i)=>({name:fieldNames[i],type:substitute(type,rename)}));
 check("layout."+label+".typed_names_unique",new Set(rows.map(r=>r.name)).size===rows.length&&rows.every(r=>r.type.length>0));
 layouts.push({label,contract,complete_definition:d.complete,witnesses:witnessNames,outer:outer.map((type,i)=>({name:outerNames[i],type})),fields:rows});
}

bindLayout("following","NineFifteenFollowingOneTrace",[],[],["hLeading","hJoin","h45ne","h45r","h46head","h47head","h48head","hHeadEq"],{},
 /obtain ⟨(hLeading[\s\S]*?)⟩ := hFollowing/,8);
bindLayout("leading","NineFifteenPhase44LeadingTrace",["hEarlier","hOpening","hBoundary"],["M","T","C48","J48","F48","R48"],
 ["he44","he45","he46","he47","he48","he49","hM","hT","hC48","hJ48","hF48","hR48","hM9","hMr","hTne","hR48ne","hC48def","hJ48def","hF48def","h48map","hTr","hJ48r","hR48r","hF48r","hRaw","hRows","hT12","h45sixth"],
 {C:"C48",J:"J48",F:"F48",R:"R48"},/obtain ⟨(hEarlier,hOpening,hBoundary[\s\S]*?)⟩ := hLeading/,28);
bindLayout("nine","ElevenOneNineTrace",[],["E","D","C","F","H"],
 ["h49","h50","h51","h52","h53","hDdef","hFdef","hE","hD","hC","hF","hH","hEne","hDne","hCne","hFne","hHne","hEf","hEr","hCf","hCr","hHf","hHr","hDE","hCD","hFC","hHF","h50full","h50cut","h52full","h52cut"],{},
 /obtain ⟨(E,D,C,F,H,[\s\S]*?)⟩ := hJoin\.2\.2/,31);
bindLayout("late","TenLateZeroSources",[],["N","D","X","K"],
 ["hVword","hBword","hNdef","hXdef","hN","hD","hX","hK","hDr0","hXr0","h54","hZword","hKne","hKhead","h56"],{},
 /obtain ⟨(N,D,X,K,[\s\S]*?)⟩ := hSources/,15);
check("projection.join2_2",norm(G.project(rhs("ElevenOneNineJoinedTrace"),[2,2]))==="ElevenOneNineTraceQ");
const typeField=(layout,name)=>layouts.find(x=>x.label===layout).fields.find(x=>x.name===name).type;
const expectedFields={
 "leading.h48map":"onePhase48Tail F48=R48++[4]",
 "leading.hF48def":"F48=aligned J48 1 1",
 "leading.hF48r":"exitCarry F48.reverse 0≤1",
 "nine.hDdef":"D=aligned E 1 0",
 "nine.hFdef":"F=aligned C 0 1",
 "nine.hCD":"C.length=D.length",
 "nine.hHF":"H.length=F.length",
 "nine.h50cut":"ninePhase50Tail D=C++[16]",
 "nine.h52cut":"ninePhase52Tail F=H++[10]",
 "late.hNdef":"N=aligned G 1 1",
 "late.hXdef":"X=aligned D 1 0",
 "late.hDr0":"exitCarry D.reverse 0=0",
 "late.hXr0":"exitCarry X.reverse 0=0",
 "late.h54":"phase54ElevenFollowingResidual 7 (2::N)=9::D"
};
for(const [k,want]of Object.entries(expectedFields)){const [l,n]=k.split(".");check("actual.port_or_cut."+k,norm(typeField(l,n))===norm(want));}
const params=h=>{let dep=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))dep++;else if(")]}".includes(h[i]))dep--;else if(h[i]===":"&&!dep)return h.slice(h.indexOf("\n"),i);}throw Error("Missing header result");};
const parentRows=[];
const parentModule="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenFollowing";
for(const d of facts.declarations.filter(d=>d.name.startsWith("returning_"))){
 const parentName=d.name.replace(/following_zero$/,"following_one"),p=decl(parentModule,parentName)[0];
 const pr=T.resultType(p.header),ret=T.resultType(d.header),parts=G.splitAnd(ret),oldGuard=G.project(pr,[2]),newGuard=T.strip(parts[1]);
 check("parent.arguments_literal."+d.name,params(p.header)===params(d.header));
 check("parent.return_literal."+d.name,d.header.includes(pr));
 check("parent.first_conjunct."+d.name,norm(parts[0])===norm(pr));
 check("parent.same_guards."+d.name,norm(oldGuard.replace("NineFifteenFollowingOneTrace","NineFifteenFollowingZeroTrace"))===norm(newGuard));
 const call=parentName+(d.name.includes("phase12")?" Q h P hrow12 h9 hk7 h8":" Q h hsix hp hk7 h8");
 check("parent.same_call."+d.name,d.complete.includes("have hKeep := "+call));
 check("parent.return_and_projection."+d.name,d.complete.includes("refine ⟨hKeep,?_⟩")&&d.complete.includes("nine_fifteen_following_zero Q (hKeep.2 h11 hone ht9 h15)"));
 parentRows.push({current:d.name,parent:parentName,parameter_header:params(p.header),complete_old_return:pr,new_guard:newGuard,old_call:call,parent_source_identity:H.id(bank[parentModule].text),whole_first_conjunct_preserved:true});
}
check("parent.exactly2",parentRows.length===2);
check("new_trace.keeps_whole_following",norm(G.rhs(own.NineFifteenFollowingZeroTrace))===norm("NineFifteenFollowingOneTrace Q ∧ exitCarry (Q 49).tail.tail.tail.tail.tail.reverse 0=0"));
const auditNamespace="UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenFollowingZero";
const auditRows=facts.audits.map(selector=>{const d=own[selector];check("audit.public_selector."+selector,d&&d.kind==="theorem"&&!d.private);return{selector,qualified_name:auditNamespace+"."+selector,complete_header:d.header,source_identity:expectedSource};});
check("audit.namespace_exact",source.includes("namespace UniformCapLeftTailDynamics\n")&&source.includes("namespace PhaseFortyThreeSevenEightElevenOneNineFifteenFollowingZero\n")&&source.trim().endsWith("end UniformCapLeftTailDynamics"));
check("audit.unique_names",new Set(auditRows.map(r=>r.qualified_name)).size===9);
const adopted=JSON.parse(files["adopted_peers/complete_adoption.json"]);
const adoptedReports={a9f8:"adopted_peers/a9f8_root386_review.json","853c":"adopted_peers/853c_root654_review.json","1cdb":"adopted_peers/1cdb_tail529_review.json"};
const adoptionRows=[];
for(const a of adopted){
 const path=adoptedReports[a.key],txt=files[path],r=JSON.parse(txt),subject=r.source||r.subject;
 check("adoption.report_pin."+a.key,same(H.id(txt),a.report));
 check("adoption.source_pin."+a.key,Object.values(bank).some(b=>b.sha256===a.source.sha256&&b.git_blob===a.source.git_blob&&b.bytes===a.source.bytes));
 check("adoption.report_subject."+a.key,JSON.stringify(r).includes(a.source.sha256));
 check("adoption.full_findings."+a.key,Array.isArray(r.body_findings)&&r.body_findings.length>0);
 adoptionRows.push({...a,full_report_exact: true,complete_report_read_by_reviewer:true,prior_mathematics_adopted_without_reproof:true,report_status:r.status});
}
check("adoption.exact_three",adoptionRows.length===3);
const bodyRows=facts.declarations.filter(d=>d.kind==="theorem").map(d=>({name:d.name,private:d.private,complete_header:d.header,complete_body:d.complete,identity:H.id(d.complete)}));
const anchors=[
 ["same_Q49_four_tails","congrArg (fun P : List Nat => P.tail.tail.tail.tail)"],
 ["same_Q49_equations","(he49.symm.trans h49)"],
 ["same_Q53_H","simpa only [h53,List.tail_cons] using hZero"],
 ["phase48_before_raw","simpa only [hF48word,hRsame] using h48map"],
 ["raw_true_maps","hDdef hFdef hCD hHF h50cut h52cut"],
 ["late_H_exact","H V B (Q 57) hZeroH hH hHeads.1"],
 ["short_C_from_length","have hh := hCD"],
 ["short_H_from_length","have hh := hHF"],
 ["typed_reassociation","(Nat.add_assoc 4 4 (exitCarry C1.reverse 1)).symm"],
 ["whole_following_value","have hKeep := hFollowing"],
 ["existing_ten_port","(eleven_one_nine_fifth_ten_reverse_zero Q hJoin hTen).2"],
 ["actual_final_carry","exitCarry (Q 49).tail.tail.tail.tail.tail.reverse 0=0"]
];
for(const [name,s]of anchors)check("argument.anchor."+name,source.includes(s));
const failures=checks.filter(c=>!c.pass);
return {schema:"p196-6c88-env-independent-static-review/v1",subject:expectedSource,checks,total:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,
 scope:{bodies:bodyRows.length,project_contracts:projectRows.length,full_project_sources:supplierRows.length,standards:standardRows.length,standard_sources:stdPaths.length,aliases:aliasRows.length,parents:parentRows.length,audits:auditRows.length},
 evidence:{bodyRows,projectRows,supplierRows,standardRows,aliasRows,layouts,parentRows,auditRows,adoptionRows}};
}

