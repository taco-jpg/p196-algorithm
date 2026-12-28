function review(I,U,H){
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const id=(raw,p)=>typeof raw==="string"&&U.git(raw)===p.blob&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256;
 const samePin=(a,b)=>!!a&&!!b&&a.blob===b.blob&&a.bytes===b.bytes&&a.sha256===b.sha256,n=s=>s.replace(/\s+/g," ").trim();
 for(const [k,a] of Object.entries(I))ck(k+" complete immutable identity",id(a.raw,a.pin));
 const C=JSON.parse(I.subject.raw),P=JSON.parse(I.parent.raw),G=JSON.parse(I.generation.raw),R=JSON.parse(I.recipe.raw),K=JSON.parse(I.clock.raw),PV=JSON.parse(I.parent_peer.raw),KV=JSON.parse(I.clock_peer.raw),OV=JSON.parse(I.old_peer.raw);
 const S=I.source.raw,A=I.audit.raw,D=H.declarations(S),PD=H.declarations(P.complete_source),pub=D.find(x=>x.raw.startsWith("theorem ")),def=D.find(x=>x.raw.startsWith("def ")),ppub=PD.find(x=>x.raw.startsWith("theorem ")),pdef=PD.find(x=>x.raw.startsWith("def "));
 const tuple=(raw,label)=>{const p=label?raw.indexOf(label):raw.lastIndexOf("exact ⟨");if(p<0)throw Error("tuple");const s=raw.indexOf("⟨",p);return raw.slice(s+1,raw.indexOf("⟩",s)).split(",").map(x=>x.trim());};
 const obtained=(raw,label)=>{const p=raw.indexOf(label);if(p<0)throw Error("obtain "+label);return raw.slice(p).match(/obtain ⟨([\s\S]*?)⟩ :=/)[1].split(",").map(x=>x.trim());};
 const ctx=C.complete_source_context,M=new Map(ctx.map(x=>[x.module,x]));
 ck("standalone source and audit match complete subject",S===C.complete_source&&A===C.complete_audit&&samePin(I.source.pin,C.source)&&samePin(I.audit.pin,C.audit));
 ck("one data definition and one exact public full4",D.length===2&&H.inputs(pub.header).length===4&&U.eq(H.inputs(pub.header),["t","h","LH","data"])&&pub.header===C.public_interfaces[0].complete_source_header);
 ck("full4 accepts only complete actual107",n(pub.header).includes("(data : CanonicalTenNineThreeBOneCZeroInnerOneData t h LH) : CanonicalTenNineThreeBOneCZeroSixHistoryData t h LH")&&!/zeroD|lateClock|fitFive|oneB/.test(pub.header));
 ck("audit full type ordered application and query match",n(A.slice(A.indexOf("example"),A.indexOf(":=")))===n(C.public_interfaces[0].complete_audit_header)&&n(A).includes(n(C.public_interfaces[0].complete_audit_application))&&A.includes(C.public_interfaces[0].qualified_axiom_query));
 ck("strict options and proof boundaries remain",!/\bsorry\b|\badmit\b|\bunsafe\b|\bnative_decide\b|^axiom /m.test(S)&&!/maxHeartbeats|maxRecDepth/.test(S)&&U.eq([...S.matchAll(/^set_option .*$/gm)].map(x=>x[0]),[...P.complete_source.matchAll(/^set_option .*$/gm)].map(x=>x[0])));
 const oldName="CanonicalTenNineThreeBOneCZeroInnerOneData",newName="CanonicalTenNineThreeBOneCZeroSixHistoryData",oldBase="CanonicalTenNineThreeBOneCZeroDeepHistoryData";
 const retained=pdef.raw.trimEnd().replace("def "+oldName,"def "+newName).replace(oldBase+" t h LH ∧",oldName+" t h LH ∧");
 ck("whole previous definition is retained and exactly invertible",retained===G.complete_output.retained_definition&&G.complete_output.old_definition===pdef.raw.trimEnd()&&retained.replace("def "+newName,"def "+oldName).replace(oldName+" t h LH ∧",oldBase+" t h LH ∧")===pdef.raw.trimEnd());
 ck("new definition appends only the specified guarded six-history",def.raw.trimEnd()===retained+G.complete_output.append&&G.complete_output.append.endsWith(G.complete_output.branch_predicate));
 const pt=tuple(ppub.raw),st=tuple(pub.raw);
 ck("independently parsed whole107 constructor is retained in108",pt.length===107&&st.length===108&&U.eq(st.slice(0,-1),pt)&&st.at(-1)==="bOneCZeroSixHistory"&&U.eq(st,C.conservation.constructor));
 const opened=obtained(pub.raw,"  obtain ⟨_keepInnerParent");
 ck("all107 fields are opened without replacement",opened.length===107&&opened[0]==="_keepInnerParent"&&U.eq(opened.slice(1),pt.slice(1))&&pub.raw.includes("have keepData := data"));
 ck("existing inner-one record remains whole",st.includes("bOneCZeroInnerOne")&&def.raw.includes("carry (columnSum xPrev LX) (LX - 2) = 1"));
 const predicate=G.complete_output.branch_predicate;
 ck("new six-history has only original B1 C0 guards",n(predicate).startsWith("(carry (columnSum mPrev LM) (LM - 2) = 1 → carry (columnSum qPrev LQ) (LQ - 1) = 0 → 27 ≤ t ∧")&&!predicate.includes("xPrev")&&!predicate.includes("= 0 → 28"));
 const rows=obtained(pub.raw,"    have physicalRows := bOneCZeroRows oneB zeroC");
 ck("exact same40 physical result is opened",rows.length===40&&U.eq(rows,P.conservation.whole40_fields)&&U.eq(rows,G.complete_inputs.whole40_fields));
 const rowMod=M.get("P196.Direct196Nongrowth.SixEightFourteenEighteenThreeOlderIncoming"),rowDef=H.declarations(rowMod.complete_text).find(x=>x.name==="SixEightFourteenEighteenThreeOlderData"),conj=rowDef.raw.slice(rowDef.raw.indexOf(":=")+2).trim().split(/\s*∧\s*/);
 ck("headV is the exact SAME vAll head6 field",rows[29]==="headV"&&n(conj[29])==="v 0 = 6"&&pub.raw.includes("have physicalRows := bOneCZeroRows oneB zeroC"));
 const deep=obtained(pub.raw,"    have deep := bOneCZeroDeepHistory oneB zeroC"),expectedDeep=["widthData","_oldestBounds","clockTwentyFour","_oldClockTwentyEight","w1Deep","w2Deep","w3Deep","LW1Deep","LW2Deep","LW3Deep","canW1Deep","canW2Deep","canW3Deep","clockW1Deep","clockW2Deep","clockW3Deep","edgeW1Deep","edgeW2Deep","edgeW3Deep","haW1Deep","haW2Deep","haW3Deep","_extraZero"];
 ck("existing first three words and all proofs come from exact deep23",deep.length===23&&U.eq(deep,expectedDeep)&&U.eq(deep,G.complete_inputs.deep23_fields));
 const width=M.get(C.complete_imported_width_definition.module),wd=H.declarations(width.complete_text).find(x=>x.name==="SixEightOlderWidthData");
 ck("whole width definition matches and second field is5<=LV",wd.raw.trimEnd()===C.complete_imported_width_definition.complete_definition&&n(wd.raw).includes("SixEightFourteenEighteenThreeOlderData y z u v LY LZ LU LV D ∧ 5 ≤ LV ∧ (D = 0 → 7 ≤ LV)"));
 ck("fitFive is projected from the same widthData without reproof",pub.raw.includes("have widthCopy := widthData")&&pub.raw.includes("obtain ⟨_widthRows, fitFive, _fitZeroSeven⟩ := widthCopy"));
 const clockDecl=H.declarations(K.complete_source).find(x=>x.raw.startsWith("theorem "));
 ck("full7 clock interface and selected source match exactly",clockDecl.header===C.complete_called_clock_interface.complete_header&&H.inputs(clockDecl.header).length===7&&samePin(C.complete_called_clock_interface.source,K.source));
 ck("ordered clock call retains raw vAll canonical and folded headV",n(pub.raw).includes(n("have clockTwentySeven := actual196_head_six_twenty_seven_clock\n      t vAll LVAll canVAll clockTwentyFour fitFive headV")));
 ck("the new triple uses neither inner-zero nor conditional clock28",!/\bintro zeroD\b|\bextraZero zeroD\b|\bfitZeroSeven zeroD\b/.test(pub.raw)&&pub.raw.includes("_oldClockTwentyEight")&&pub.raw.includes("_extraZero"));
 const block=C.conservation.literal_three_more,normal=block.original_excerpt.split("\n").map(s=>s.startsWith("      ")?s.slice(6):s).join("\n").trimEnd();
 ck("complete three-more block is literal to reviewed actual106",samePin(block.source,I.old_source.pin)&&I.old_source.raw.includes(block.original_excerpt)&&normal===block.complete_text);
 const p=pub.raw.indexOf("    have clockW4Deep"),e=pub.raw.indexOf("    exact ⟨clockTwentySeven",p),newBlock=pub.raw.slice(p,e).split("\n").map(s=>s.startsWith("    ")?s.slice(4):s).join("\n").trimEnd();
 ck("new proof uses only the exact indentation-normalized old block",newBlock===block.complete_text);
 for(const j of [4,5,6]){
  const a=j+21,b=j+20,k=j-1;
  ck("exact new canonical clock and SAME physical edge "+j,
   pub.raw.includes(`have clockW${j}Deep : (t - ${a}) + 1 = t - ${b} := by omega`)&&
   n(pub.raw).includes(n(`obtain ⟨w${j}Deep, LW${j}Deep, canW${j}Deep⟩ := canonical_exists\n      (orbit 196 (t - ${a})) (orbit_positive 196 (by decide) (t - ${a}))`))&&
   n(pub.raw).includes(n(`have targetW${j}Deep : Canonical (orbit 196 ((t - ${a}) + 1)) w${k}Deep LW${k}Deep := by\n      simpa only [clockW${j}Deep] using canW${k}Deep`))&&
   n(pub.raw).includes(n(`have edgeW${j}Deep := physical_step_of_orbit 196 (t - ${a})\n      w${j}Deep w${k}Deep LW${j}Deep LW${k}Deep canW${j}Deep targetW${j}Deep`))&&
   n(pub.raw).includes(n(`have haW${j}Deep := NormalizationBridge.canonical_admissible\n      (orbit 196 (t - ${a})) w${j}Deep LW${j}Deep canW${j}Deep`)));
 }
 ck("only the last three canonical choices and physical maps are new",(pub.raw.match(/\bcanonical_exists\b/g)||[]).length===3&&(pub.raw.match(/\bphysical_step_of_orbit\b/g)||[]).length===3&&![1,2,3].some(j=>pub.raw.includes(`obtain ⟨w${j}Deep, LW${j}Deep, canW${j}Deep⟩ := canonical_exists`)));
 const expectedPacket=["clockTwentySeven",...[...Array(6)].map((_,i)=>`w${i+1}Deep`),...[...Array(6)].map((_,i)=>`LW${i+1}Deep`),...[...Array(6)].map((_,i)=>`canW${i+1}Deep`),...[...Array(6)].map((_,i)=>`clockW${i+1}Deep`),...[...Array(6)].map((_,i)=>`edgeW${i+1}Deep`),...[...Array(6)].map((_,i)=>`haW${i+1}Deep`)];
 ck("complete37-field packet preserves all six words widths and proofs",U.eq(tuple(pub.raw,"exact ⟨clockTwentySeven"),expectedPacket)&&U.eq(expectedPacket,C.conservation.returned_six_history_fields)&&U.eq(expectedPacket,G.complete_output.new_packet_fields));
 ck("new predicate exposes all six clocks maps and admissibilities",[1,2,3,4,5,6].every(j=>predicate.includes(`Canonical (orbit 196 (t - ${j+21})) w${j}Deep LW${j}Deep`)&&predicate.includes(`(t - ${j+21}) + 1 = t - ${j+20}`)&&predicate.includes(`Admissible LW${j}Deep (columnSum w${j}Deep LW${j}Deep)`))&&predicate.includes("PhysicalStep (columnSum w4Deep LW4Deep) (columnSum w3Deep LW3Deep)"));
 const genericApis=OV.complete_called_public_interfaces.filter(x=>["canonical_exists","orbit_positive","physical_step_of_orbit","canonical_admissible"].includes(x.name));
 ck("all four inherited canonical transport interfaces are exact",genericApis.length===4&&genericApis.every(x=>{const r=M.get(x.module);return samePin(r.pin,x.source)&&H.declarations(r.complete_text).some(d=>d.name===x.name&&d.header===x.complete_header);}));
 ck("all69 complete context bodies authenticate",ctx.length===69&&ctx.every(x=>id(x.complete_text,x.pin)));
 const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 ck("literal import lists and two new imports are exact",ctx.every(x=>U.eq(imports(x.complete_text),x.direct_imports))&&U.eq(imports(S),[P.module,K.module]));
 ck("all67 parent107 records are literal",P.complete_source_context.length===67&&P.complete_source_context.every(x=>U.eq(x,M.get(x.module)))&&C.conservation.parent_records.length===67&&C.conservation.parent_records.every(x=>U.sha256(U.canonical(M.get(x.module)))===x.record_hash));
 ck("all five clock provider records are retained whole",C.conservation.provider_records.length===5&&C.conservation.provider_records.every(x=>U.eq(x.record,K.complete_source_context.find(r=>r.module===x.record.module))&&U.sha256(U.canonical(x.record))===x.record_hash&&U.eq(x.record,M.get(x.record.module))));
 ck("four overlaps are whole-record literal",C.conservation.overlaps.length===4&&C.conservation.overlaps.every(x=>x.same_record&&x.same_source&&U.eq(x.provider,M.get(x.module))));
 const edges=ctx.flatMap(x=>x.direct_imports.filter(t=>M.has(t)).map(to=>({from:x.module,to}))),external=ctx.flatMap(x=>x.direct_imports.filter(t=>!M.has(t)).map(to=>({from:x.module,to})));
 ck("complete69-node128-edge graph is exact",C.literal_import_graph.complete_context_nodes===69&&edges.length===128&&U.eq(edges,C.literal_import_graph.complete_context_edges)&&U.eq(external,C.literal_import_graph.external_edges)&&external.length===1&&external[0].to==="Std");
 const active=new Set(),gray=new Set(),done=new Set();let acyclic=true;
 function visit(m){if(gray.has(m)){acyclic=false;return;}if(done.has(m))return;gray.add(m);active.add(m);for(const q of M.get(m).direct_imports)if(M.has(q))visit(q);gray.delete(m);done.add(m);}visit(C.module);
 ck("operative68-node126-edge closure is exact and acyclic",acyclic&&active.size===68&&U.eq([...active],C.literal_import_graph.operative_nodes)&&U.eq(edges.filter(x=>active.has(x.from)),C.literal_import_graph.operative_edges)&&C.literal_import_graph.operative_edges.length===126&&U.eq(ctx.filter(x=>!active.has(x.module)).map(x=>x.module),C.literal_import_graph.nonoperative_nodes));
 ck("source builder and full output reproduce exactly",id(G.complete_builder,G.builder)&&U.eq((new Function(G.complete_builder))()(G.complete_inputs,U),G.complete_output)&&G.complete_output.source===S&&G.complete_output.audit===A&&U.eq(G.complete_output,C.construction.builder_output));
 ck("complete generation uses unchanged parent and clock inputs",G.complete_inputs.parent.source===P.complete_source&&G.complete_inputs.parent.audit===P.complete_audit&&G.complete_inputs.clock_source===K.complete_source&&G.complete_inputs.clock_audit===K.complete_audit);
 ck("current parent56 clock49 and literal donor60 authorities are exact",samePin(PV.subject,I.parent.pin)&&PV.execution.independent_checks===56&&PV.execution.failed===0&&samePin(KV.subject,I.clock.pin)&&KV.execution.independent_checks===49&&KV.execution.failed===0&&samePin(OV.source,I.old_source.pin)&&OV.execution.independent_checks===60&&OV.execution.failed===0);
 ck("construction-time pending labels remain unchanged under external peer overlay",G.parent_genuine==="PENDING"&&G.clock_genuine==="PENDING"&&C.independent_review.status==="PENDING"&&samePin(C.logical_parents.literal_donor106_genuine,I.old_peer.pin));
 const ep=(new Function(R.complete_endpoint_parser+";return endpointRecords;"))(),author=(new Function(R.complete_checker))()(R.inputs,U,ep);
 ck("AUTHOR24 reproduces exactly with separate credit",author.author_checks===24&&author.all_checks_pass&&U.eq(author,R.expected_result)&&U.eq(author,C.construction.author_result)&&id(U.canonical(author),C.construction.author_result_pin));
 ck("no new native or current42 cohort selection is claimed",C.native.status==="NOT_RUN"&&!C.current_native_cohort.included&&C.current_native_cohort.modules===42&&C.current_native_cohort.endpoints===63&&C.current_native_cohort.inputs===677&&C.scope.new_outer_clock_premises===0&&C.scope.inner_zero_premise===false);
 return {schema:"P196_C253_ACTUAL108_INDEPENDENT_REVIEW_V1",reviewer:"/root/boundary_physical",status:checks.every(x=>x.pass)?"GENUINE_CONSUMER_SOURCE_API_PASS_NATIVE_PENDING":"FINDINGS",subject:I.subject.pin,source:C.source,audit:C.audit,checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,authorship:{source_author:"/root",parent107_independent56:I.parent_peer.pin,clock_independent49:I.clock_peer.pin,literal_donor106_independent60:I.old_peer.pin,author24_credit:"SEPARATE_NOT_RECOUNTED"},native:"NOT_RUN",actions:{original_endpoint:false,ordinary_original_log:false,object_archive:false,native:false,ref:false,control:false}};
}