function review(I,U,H) {
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const id=(raw,p)=>typeof raw==="string"&&U.git(raw)===p.blob&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256;
 const samePin=(a,b)=>!!a&&!!b&&a.blob===b.blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const n=s=>s.replace(/\s+/g," ").trim();
 for(const [name,a] of Object.entries(I))ck(name+" complete immutable identity",id(a.raw,a.pin));
 const C=JSON.parse(I.subject.raw),P=JSON.parse(I.parent.raw),G=JSON.parse(I.generation.raw),R=JSON.parse(I.recipe.raw);
 const Z=JSON.parse(I.zero.raw),F=JSON.parse(I.five.raw),ZV=JSON.parse(I.zero_peer.raw),FV=JSON.parse(I.five_peer.raw),PV=JSON.parse(I.parent_peer.raw);
 const src=I.source.raw,aud=I.audit.raw,D=H.declarations(src),PD=H.declarations(P.complete_source);
 const pub=D.find(x=>x.raw.startsWith("theorem ")),def=D.find(x=>x.name==="CanonicalTenNineThreeBOneCZeroInnerOneData");
 const parentPub=PD.find(x=>x.raw.startsWith("theorem ")),parentDef=PD.find(x=>x.name==="CanonicalTenNineThreeBOneCZeroDeepHistoryData");
 const tuple=raw=>{const s=raw.lastIndexOf("exact ⟨");return raw.slice(s+7,raw.indexOf("⟩",s)).split(",").map(x=>x.trim());};
 const obtained=(text,label)=>{const s=text.indexOf(label);if(s<0)throw Error("missing "+label);return text.slice(s).match(/obtain ⟨([\s\S]*?)⟩ :=/)[1].split(",").map(x=>x.trim());};
 const context=C.complete_source_context,byModule=new Map(context.map(x=>[x.module,x]));
 ck("standalone selected source and audit are exact contract bodies",src===C.complete_source&&aud===C.complete_audit&&samePin(I.source.pin,C.source)&&samePin(I.audit.pin,C.audit));
 ck("public full4 header and audit type agree",D.length===2&&H.inputs(pub.header).length===4&&U.eq(H.inputs(pub.header),["t","h","LH","data"])&&pub.header===C.public_interfaces[0].complete_source_header&&n(aud.slice(aud.indexOf("example"),aud.indexOf(":=")))===n(C.public_interfaces[0].complete_audit_header));
 ck("full4 consumes only whole actual106",n(pub.header).includes("(data : CanonicalTenNineThreeBOneCZeroDeepHistoryData t h LH) : CanonicalTenNineThreeBOneCZeroInnerOneData t h LH")&&!/lateClock|zeroD|oneB|zeroC/.test(pub.header));
 ck("ordered application and qualified axiom query are exact",n(aud).includes(n(C.public_interfaces[0].complete_audit_application))&&aud.includes(C.public_interfaces[0].qualified_axiom_query)&&C.public_interfaces[0].explicit_inputs===4);
 ck("strict two-declaration source and literal options",D.filter(x=>x.raw.startsWith("theorem ")).length===1&&!/\bsorry\b|\badmit\b|\bunsafe\b|\bnative_decide\b|^axiom /m.test(src)&&!/maxHeartbeats|maxRecDepth/.test(src)&&U.eq([...src.matchAll(/^set_option .*$/gm)].map(x=>x[0]),[...P.complete_source.matchAll(/^set_option .*$/gm)].map(x=>x[0])));
 const oldName="CanonicalTenNineThreeBOneCZeroDeepHistoryData",newName="CanonicalTenNineThreeBOneCZeroInnerOneData",oldBase="CanonicalTenNineThreeBOneCZeroOlderRowsData";
 const retained=parentDef.raw.trimEnd().replace("def "+oldName,"def "+newName).replace(oldBase+" t h LH ∧",oldName+" t h LH ∧");
 const branch="(carry (columnSum mPrev LM) (LM - 2) = 1 →\n carry (columnSum qPrev LQ) (LQ - 1) = 0 →\n carry (columnSum xPrev LX) (LX - 2) = 1)";
 ck("entire old definition is retained with only parent promotion",G.complete_output.old_definition===parentDef.raw.trimEnd()&&G.complete_output.retained_definition===retained&&retained.replace("def "+newName,"def "+oldName).replace(oldName+" t h LH ∧",oldBase+" t h LH ∧")===parentDef.raw.trimEnd());
 ck("only the guarded exact inner-bit conclusion is appended",G.complete_output.branch_predicate===branch&&def.raw.trimEnd()===retained+" ∧\n                  "+branch);
 const ptuple=tuple(parentPub.raw),stuple=tuple(pub.raw);
 ck("whole106 is preserved in the independently parsed107 constructor",ptuple.length===106&&stuple.length===107&&stuple[0]==="keepData"&&U.eq(stuple.slice(0,-1),ptuple)&&stuple.at(-1)==="bOneCZeroInnerOne"&&U.eq(stuple,C.conservation.constructor));
 const opening=obtained(pub.raw,"  obtain ⟨_keepDeepParent");
 ck("existing106 fields are opened without new choices",opening.length===106&&opening[0]==="_keepDeepParent"&&U.eq(opening.slice(1),ptuple.slice(1))&&pub.raw.includes("have keepData := data"));
 ck("exact old maps and three different reflected-bit roles remain",def.raw.includes("PhysicalStep (columnSum w1Deep LW1Deep) (columnSum vAll LVAll)")&&def.raw.includes("carry (columnSum mPrev LM) (LM - 2) = 1")&&def.raw.includes("carry (columnSum qPrev LQ) (LQ - 1) = 0")&&def.raw.includes("carry (columnSum xPrev LX) (LX - 2) = 1"));
 const rows=obtained(pub.raw,"    have physicalRows := bOneCZeroRows oneB zeroC");
 ck("whole40 same-word result is opened in the exact donor order",rows.length===40&&U.eq(rows,C.conservation.whole40_fields)&&pub.raw.includes("have physicalRows := bOneCZeroRows oneB zeroC"));
 const rowDef=C.complete_imported_definitions[0],rowSource=byModule.get(rowDef.module),rowDecl=H.declarations(rowSource.complete_text).find(x=>x.name===rowDef.name);
 const conjuncts=rowDecl.raw.slice(rowDecl.raw.indexOf(":=")+2).trim().split(/\s*∧\s*/);
 ck("complete40 definition matches the actual imported declaration",rowDecl.raw===rowDef.complete_definition&&conjuncts.length===40&&id(rowSource.complete_text,rowSource.pin));
 const fields=[["innerBit",6,"D ≤ 1"],["fitV",11,"4 ≤ LV"],["bitA",22,"carry u (LU - 1) ≤ 1"],["bitB",23,"carry u (LU - 2) ≤ 1"],["headV",29,"v 0 = 6"],["secondV",30,"v 1 = 5 * carry u (LU - 1)"],["thirdV",35,"v 2 + 10 * carry u (LU - 1) = 13 + D + 4 * carry u (LU - 2)"]];
 ck("all used coefficient and bit projections match exact whole40 fields",fields.every(([name,index,type])=>rows[index]===name&&n(conjuncts[index])===n(type)));
 ck("unused independent third reflected bit is retained without restriction",rows[24]==="_rowBitC"&&n(conjuncts[24])==="carry u (LU - 3) ≤ 1"&&rows[37]==="_rowHighThreeV"&&!/have\s+\w+\s*:\s*carry \(columnSum uAll LUAll\) \(LUAll - 3\) =/.test(pub.raw));
 const deep=obtained(pub.raw,"      have deep := bOneCZeroDeepHistory oneB zeroC");
 const expectedDeep=["_wholeWidth","_oldestBounds","_clockTwentyFour","_clockTwentyEight","w1Deep","w2Deep","w3Deep","LW1Deep","LW2Deep","LW3Deep","_canW1Deep","_canW2Deep","_canW3Deep","_clockW1Deep","_clockW2Deep","_clockW3Deep","edgeW1Deep","edgeW2Deep","edgeW3Deep","haW1Deep","haW2Deep","haW3Deep","extraZero"];
 ck("same23-field actual deep package is used",deep.length===23&&U.eq(deep,expectedDeep)&&U.eq(deep,C.conservation.deep23_fields));
 ck("the contradiction assumes only the target inner-zero bit",pub.raw.includes("have noZero : carry (columnSum xPrev LX) (LX - 2) ≠ 0 := by\n      intro zeroD")&&pub.raw.includes("intro oneB zeroC"));
 ck("both A and B bit splits are exhaustive and correctly indexed",pub.raw.includes("by_cases zeroA : carry (columnSum uAll LUAll) (LUAll - 1) = 0")&&(pub.raw.match(/by_cases zeroRowB : carry \(columnSum uAll LUAll\) \(LUAll - 2\) = 0/g)||[]).length===2&&pub.raw.includes("have oneA : carry (columnSum uAll LUAll) (LUAll - 1) = 1 := by omega"));
 const computed=[];for(const A of [0,1])for(const B of [0,1])computed.push({D:0,A,B,prefix:[6,5*A,13+4*B-10*A]});
 ck("exact four D0 profiles follow from retained affine equations",U.eq(computed,C.conservation.arithmetic_profiles)&&U.eq(computed.map(x=>x.prefix),C.scope.eliminated_inner_zero_profiles));
 const zeroCall=`physical_three_older_steps_no_six_zero_thirteen_seventeen
          (columnSum vAll LVAll) (columnSum w1Deep LW1Deep)
          (columnSum w2Deep LW2Deep) (columnSum w3Deep LW3Deep)
          LVAll LW1Deep LW2Deep LW3Deep
          haW1Deep haW2Deep haW3Deep edgeW1Deep edgeW2Deep edgeW3Deep prefixZero`;
 const fiveCall=`physical_six_older_steps_no_six_five_three_seven
          (columnSum vAll LVAll) (columnSum w1Deep LW1Deep)
          (columnSum w2Deep LW2Deep) (columnSum w3Deep LW3Deep)
          (columnSum w4Deep LW4Deep) (columnSum w5Deep LW5Deep)
          (columnSum w6Deep LW6Deep)
          LVAll LW1Deep LW2Deep LW3Deep LW4Deep LW5Deep LW6Deep
          haW1Deep haW2Deep haW3Deep haW4Deep haW5Deep haW6Deep
          edgeW1Deep edgeW2Deep edgeW3Deep edgeW4Deep edgeW5Deep edgeW6Deep prefixFive`;
 ck("full15 ordered application uses exactly the first three SAME edges",n(pub.raw).includes(n("exact "+zeroCall)));
 ck("full27 ordered application uses exactly the SAME six edges",n(pub.raw).includes(n("exact "+fiveCall)));
 const extra=obtained(pub.raw,"        obtain ⟨w4Deep");
 ck("extra18-field triple is obtained only from exact zeroD",extra.length===18&&U.eq(extra,["w4Deep","w5Deep","w6Deep","LW4Deep","LW5Deep","LW6Deep","_canW4Deep","_canW5Deep","_canW6Deep","_clockW4Deep","_clockW5Deep","_clockW6Deep","edgeW4Deep","edgeW5Deep","edgeW6Deep","haW4Deep","haW5Deep","haW6Deep"])&&pub.raw.includes("⟩ := extraZero zeroD"));
 ck("all four prefix proofs retain source width and coefficient witnesses",(pub.raw.match(/exact Or\.(?:inl|inr) ⟨by omega, headV, by omega, by omega⟩/g)||[]).length===4&&rows[11]==="fitV");
 ck("final bit conclusion uses the preserved bound and no-zero",pub.raw.includes("    omega\n  exact ⟨keepData")&&rows[6]==="innerBit"&&pub.raw.includes("have noZero : carry (columnSum xPrev LX) (LX - 2) ≠ 0"));
 ck("no new canonical choices physical maps or clocks are constructed",!/\bcanonical_exists\b|\bphysical_step_of_orbit\b|\borbit_positive\b|\bsupplied_actual_width_bounds\b/.test(pub.raw)&&C.scope.new_canonical_choices===0&&C.scope.new_physical_edges===0&&C.scope.new_clock_premises===0);
 for(const [label,Q,arity] of [["zero15",Z,15],["five27",F,27]]) {
  const d=H.declarations(Q.complete_source).find(x=>x.raw.startsWith("theorem ")),api=C.complete_called_public_interfaces.find(x=>x.explicit_inputs===arity),rec=byModule.get(api.module);
  ck(label+" exact donor type and source are retained",d.header===api.complete_header&&H.inputs(d.header).length===arity&&samePin(Q.source,api.source)&&rec.complete_text===Q.complete_source&&id(rec.complete_text,rec.pin));
  ck(label+" donor audit and full source peer are exact",Q.complete_audit===(label==="zero15"?ZV:FV).complete_audit&&Q.complete_source===(label==="zero15"?ZV:FV).complete_source);
 }
 ck("current parent10660 authority is exact and kept externally",samePin(PV.subject,I.parent.pin)&&PV.execution.independent_checks===60&&PV.execution.failed===0&&PV.subject_corrections.length===0&&C.logical_parents.parent106==="AUTHOR29_GENUINE_PENDING"&&P.independent_review.status==="PENDING");
 ck("independent zero64 and five58 authorities are exact",samePin(ZV.subject,I.zero.pin)&&samePin(FV.subject,I.five.pin)&&ZV.check_count===64&&FV.check_count===58&&ZV.all_pass&&FV.all_pass&&ZV.source_corrections.length===0&&FV.source_corrections.length===0&&ZV.reviewer==="/root/verification_route"&&FV.reviewer==="/root/verification_route");
 ck("all67 complete context bodies have exact immutable identities",context.length===67&&context.every(x=>id(x.complete_text,x.pin)));
 const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 ck("all literal import lists are exact",context.every(x=>U.eq(imports(x.complete_text),x.direct_imports)));
 const edges=context.flatMap(x=>x.direct_imports.filter(m=>byModule.has(m)).map(to=>({from:x.module,to}))),external=context.flatMap(x=>x.direct_imports.filter(m=>!byModule.has(m)).map(to=>({from:x.module,to})));
 ck("complete67-node125-edge graph is exact",U.eq(edges,C.literal_import_graph.complete_context_edges)&&edges.length===125&&U.eq(external,C.literal_import_graph.external_edges)&&external.length===1&&external[0].to==="Std");
 ck("all64 parent records remain byte-literal",P.complete_source_context.length===64&&P.complete_source_context.every(x=>U.eq(x,byModule.get(x.module)))&&C.conservation.parent_records.length===64&&C.conservation.parent_records.every(x=>U.sha256(U.canonical(byModule.get(x.module)))===x.record_hash));
 const donorContexts={sixZeroThirteenSeventeenContract:Z.author_checker_inputs.context.records,sixFiveThreeSevenContract:F.author_checker_inputs.context};
 ck("all10 provider records remain complete and authenticated",C.conservation.provider_records.length===10&&C.conservation.provider_records.every(x=>U.eq(x.record,donorContexts[x.provider].find(r=>r.module===x.module))&&U.sha256(U.canonical(x.record))===x.record_hash));
 ck("all8 overlaps preserve exact whole source and imports",C.conservation.overlaps.length===8&&C.conservation.overlaps.every(x=>{const a=byModule.get(x.module),b=x.complete_provider_record;return a.complete_text===b.complete_text&&samePin(a.pin,b.pin)&&U.eq(a.direct_imports,b.direct_imports)&&x.same_record===U.eq(a,b);}));
 const variants=C.conservation.overlaps.filter(x=>!x.same_record).map(x=>x.module).sort();
 ck("only the two disclosed metadata variants differ",U.eq(variants,["P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix","P196.Direct196Nongrowth.ThreeElevenFifteenSixOlderIncoming"].sort()));
 const reachable=new Set(),visit=m=>{if(reachable.has(m))return;reachable.add(m);for(const t of byModule.get(m).direct_imports)if(byModule.has(t))visit(t);};visit(C.module);
 const activeEdges=edges.filter(x=>reachable.has(x.from)),nonactive=context.filter(x=>!reachable.has(x.module)).map(x=>x.module);
 ck("operative66-node123-edge closure and sole inherited donor are exact",reachable.size===66&&activeEdges.length===123&&U.eq(nonactive,C.literal_import_graph.nonoperative_donor_context)&&nonactive[0]==="P196.Direct196Nongrowth.SixteenOneZeroFiveOlderSteps");
 const order=C.literal_import_graph.dependency_first_topological_order,pos=new Map(order.map((m,i)=>[m,i]));
 ck("complete operative dependency order is valid",order.length===66&&new Set(order).size===66&&order.every(x=>reachable.has(x))&&activeEdges.every(x=>pos.get(x.to)<pos.get(x.from)));
 ck("new module adds only the three intended imports",U.eq(imports(src),[P.module,Z.author_checker_inputs.context.records.find(x=>samePin(x.pin,Z.source)).module,F.author_checker_inputs.context.find(x=>samePin(x.pin,F.source)).module]));
 ck("source builder and complete output reproduce exactly",id(G.complete_builder,G.builder)&&U.eq((new Function(G.complete_builder))()(G.complete_inputs,U),G.complete_output)&&G.complete_output.source===src&&G.complete_output.audit===aud&&U.eq(G.complete_output,C.construction.builder_output));
 ck("generation keeps parent and donor complete texts unchanged",G.complete_inputs.parent.source===P.complete_source&&G.complete_inputs.zero_provider.complete_source===Z.complete_source&&G.complete_inputs.zero_provider.complete_audit===Z.complete_audit&&G.complete_inputs.five_provider.complete_source===F.complete_source&&G.complete_inputs.five_provider.complete_audit===F.complete_audit);
 ck("construction-time five-provider status is preserved with explicit current authority",C.conservation.construction_time_five_provider_status==="AUTHOR_CONTRACT_PENDING_SOURCE_AND_AUDIT_FROZEN"&&samePin(C.conservation.selected_five_provider,I.five.pin)&&samePin(C.conservation.selected_five_provider_review,I.five_peer.pin));
 const ep=(new Function(R.complete_endpoint_parser+";return endpointRecords;"))(),author=(new Function(R.complete_checker))()(R.inputs,U,ep);
 ck("AUTHOR25 reproduces exactly with separate credit",author.author_checks===25&&author.all_checks_pass&&U.eq(author,R.expected_result)&&U.eq(author,C.construction.author_result)&&id(U.canonical(author),C.construction.author_result_pin));
 ck("native and active cohort boundaries remain unchanged",C.native.status==="NOT_RUN"&&!C.current_native_cohort.included&&C.current_native_cohort.modules===42&&C.current_native_cohort.endpoints===63&&C.current_native_cohort.inputs===677&&Object.values(C.actions).every(x=>x===false));
 return {schema:"P196_C253_ACTUAL107_INDEPENDENT_REVIEW_V1",reviewer:"/root/boundary_physical",status:checks.every(x=>x.pass)?"GENUINE_CONSUMER_SOURCE_API_PASS_NATIVE_PENDING":"FINDINGS",subject:I.subject.pin,source:C.source,audit:C.audit,checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,authorship:{consumer_source_author:"/root",physical_donor_author:"/root/boundary_physical",physical_donor_independent_authority:[I.zero_peer.pin,I.five_peer.pin],parent106_independent_authority:I.parent_peer.pin,author25_credit:"SEPARATE_NOT_RECOUNTED"},native:"NOT_RUN",actions:{original_endpoint:false,object_archive:false,native:false,ref:false,control:false}};
}