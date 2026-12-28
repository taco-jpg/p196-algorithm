function review(I,U,H) {
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const id=a=>typeof a.raw==="string"&&U.git(a.raw)===a.pin.blob&&U.bytes(a.raw)===a.pin.bytes&&U.sha256(a.raw)===a.pin.sha256;
 const pinId=(raw,p)=>U.git(raw)===p.blob&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256;
 for(const [name,a] of Object.entries(I))ck(name+" complete immutable identity",id(a));
 const C=JSON.parse(I.subject.raw),P=JSON.parse(I.parent.raw),G=JSON.parse(I.generation.raw),R=JSON.parse(I.recipe.raw),K=JSON.parse(I.metadata.raw),W=JSON.parse(I.width.raw),V=JSON.parse(I.width_peer.raw);
 const src=C.complete_source,aud=C.complete_audit,n=s=>s.replace(/\s+/g," ").trim(),D=H.declarations(src),PD=H.declarations(P.complete_source);
 const pub=D.find(d=>d.raw.startsWith("theorem ")),def=D.find(d=>d.name==="CanonicalTenNineThreeBOneCZeroDeepHistoryData"),helper=D.find(d=>d.name==="supplied_actual_width_bounds");
 const parentDef=PD.find(d=>d.name==="CanonicalTenNineThreeBOneCZeroOlderRowsData"),parentPub=PD.find(d=>d.raw.startsWith("theorem "));
 function tuple(raw){const start=raw.lastIndexOf("exact ⟨");if(start<0)throw Error("tuple");return raw.slice(start+7,raw.indexOf("⟩",start)).split(",").map(s=>s.trim());}
 ck("standalone selected source and audit match contract",I.source.raw===src&&I.audit.raw===aud&&U.eq(I.source.pin,C.source)&&U.eq(I.audit.pin,C.audit));
 ck("exact parent105 authority and source remain bound",U.eq(C.logical_parents.parent105,I.parent.pin)&&G.complete_inputs.parent.source===P.complete_source&&U.eq(G.complete_inputs.parent.source_pin,P.source));
 ck("exact width authority and independent75 are separately bound",C.logical_parents.width.blob===I.width.pin.blob&&C.logical_parents.width_genuine.blob===I.width_peer.pin.blob&&V.subjects.width10.blob===I.width.pin.blob&&V.execution.independent_checks===75&&V.execution.passed===75&&V.execution.failed===0&&V.reviewer==="verification_route");
 ck("prior donor review reports no source correction",V.subject_corrections.length===0&&V.native.status==="NOT_RUN");
 ck("three source declarations retain strict proof boundary",D.length===3&&D.filter(d=>d.raw.startsWith("theorem ")).length===1&&!/\bsorry\b|\badmit\b|\bunsafe\b|\bnative_decide\b|^axiom /m.test(src)&&!/maxHeartbeats|maxRecDepth/.test(src));
 ck("four-input public caller matches source and audit",H.inputs(pub.header).length===4&&U.eq(H.inputs(pub.header),["t","h","LH","data"])&&pub.header===C.public_interfaces[0].complete_source_header&&n(aud.slice(aud.indexOf("example"),aud.indexOf(":=")))===n(pub.header.replace(/^theorem\s+\S+/,"example")));
 ck("public caller consumes whole105 with no clock or branch premise",pub.header.includes("(data : CanonicalTenNineThreeBOneCZeroOlderRowsData t h LH)")&&!/carry|≤|Canonical \(orbit/.test(pub.header));
 ck("ordered full4 application and qualified axiom query match",n(aud).includes(C.public_interfaces[0].complete_audit_application)&&aud.includes(C.public_interfaces[0].qualified_axiom_query)&&(aud.match(/^example/gm)||[]).length===1&&(aud.match(/^#print axioms /gm)||[]).length===1);
 ck("source and audit options match literal parent options",U.eq(src.match(/^set_option .+$/gm),P.complete_source.match(/^set_option .+$/gm))&&U.eq(aud.match(/^set_option .+$/gm),P.complete_audit.match(/^set_option .+$/gm)));
 const oldDef=parentDef.raw.trimEnd(),retained=oldDef.replace("def CanonicalTenNineThreeBOneCZeroOlderRowsData","def CanonicalTenNineThreeBOneCZeroDeepHistoryData").replace("CanonicalTenNineThreeBOneCZeroRefinementData t h LH ∧","CanonicalTenNineThreeBOneCZeroOlderRowsData t h LH ∧");
 const B=G.complete_output;
 ck("entire previous definition is retained and invertible",oldDef===B.old_definition&&retained===B.retained_definition&&def.raw.trimEnd()===retained+B.append&&B.whole_parent_inverse===true);
 ck("old105 constructor is parsed independently from parent source",tuple(parentPub.raw).length===105&&U.eq(tuple(parentPub.raw),B.old_fields)&&U.eq(B.old_fields,G.complete_inputs.parent.constructor));
 ck("new106 constructor keeps the entire104-field old tail and whole parent",tuple(pub.raw).length===106&&U.eq(tuple(pub.raw).slice(0,105),B.old_fields)&&tuple(pub.raw)[105]==="bOneCZeroDeepHistory"&&src.includes("have keepData := data"));
 const destruct=pub.raw.match(/obtain ⟨([\s\S]*?)⟩ := data/);
 ck("old same witnesses are destructured without replacement",destruct&&U.eq(destruct[1].split(",").map(s=>s.trim()),["_keepRowsParent",...B.old_fields.slice(1)]));
 ck("only the new history predicate is appended",B.append===" ∧\n                  "+B.branch_predicate&&C.scope.parent_constructor_entries===105&&C.scope.result_constructor_entries===106);
 ck("existing B0 witness package remains inside literal retained definition",retained.includes("zPrev uPrev vPrev")&&retained.includes("Canonical (orbit 196 (t - 21)) vPrev LV")&&B.branch_proof.includes("LVAll vAll canVAll"));
 ck("complete585-byte supplied-width helper is literal",U.bytes(C.conservation.literal_width_helper.complete_text)===585&&helper.raw.trimEnd()===C.conservation.literal_width_helper.complete_text&&C.complete_source_context.find(r=>r.pin.blob===C.conservation.literal_width_helper.source.blob).complete_text.includes(C.conservation.literal_width_helper.complete_text));
 ck("numeric width helper preserves both accepted canonical-length joins",helper.raw.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&helper.raw.includes("decimalLength_of_canonical (orbit 196 t) d W hcan")&&helper.raw.includes("decimalLength_of_canonical (orbit 196 t) e V canE")&&helper.raw.includes("sameWidth : V = W := widthE.symm.trans widthD")&&helper.raw.includes("simpa only [widthD] using (And.intro lowerBound upperBound)"));
 const wd=W.complete_source;
 ck("whole width data contains exactly parent plus5 and guarded7",C.complete_imported_definitions.length===1&&wd.includes(C.complete_imported_definitions[0].complete_definition)&&C.complete_imported_definitions[0].complete_definition.includes("SixEightFourteenEighteenThreeOlderData y z u v LY LZ LU LV D ∧\n  5 ≤ LV ∧ (D = 0 → 7 ≤ LV)"));
 const call="physical_six_eight_older_width (columnSum yPrev LY) (columnSum zAll LZAll) (columnSum uAll LUAll) (columnSum vAll LVAll) LY LZAll LUAll LVAll (carry (columnSum xPrev LX) (LX - 2)) rowsData";
 ck("full10 width call uses exact old rows and same four words",n(src).includes(call)&&src.includes("have rowsData := bOneCZeroRows oneB zeroC"));
 ck("width transfer uses SAME canonical vAll at t-21",n(src).includes("supplied_actual_width_bounds (t - 21) LVAll vAll canVAll")&&retained.includes("Canonical (orbit 196 (t - 21)) vAll LVAll"));
 ck("original B1 and C0 guards stay in the conclusion",B.branch_predicate.startsWith("(carry (columnSum mPrev LM) (LM - 2) = 1 →")&&B.branch_predicate.includes("carry (columnSum qPrev LQ) (LQ - 1) = 0 →")&&B.branch_proof.startsWith("intro oneB zeroC"));
 ck("inner D is exactly reflected second of xPrev",B.branch_predicate.includes("carry (columnSum xPrev LX) (LX - 2)")&&B.extra_predicate.startsWith("(carry (columnSum xPrev LX) (LX - 2) = 0 →"));
 ck("time24 derives from width5 without an outer time premise",n(B.branch_proof).includes("obtain ⟨_rowsKept, fitFive, fitZeroSeven⟩ := widthDataCopy have oldestBounds := supplied_actual_width_bounds (t - 21) LVAll vAll canVAll have clockTwentyFour : 24 ≤ t := by omega")&&B.branch_predicate.includes("24 ≤ t"));
 ck("inner time28 derives only under zeroD from width7",n(B.branch_proof).includes("have clockTwentyEight (zeroD : carry (columnSum xPrev LX) (LX - 2) = 0) : 28 ≤ t := by have fitSeven := fitZeroSeven zeroD omega"));
 ck("full width record and both quantitative bounds are returned",B.branch_predicate.includes("((t - 21) + 11 ≤ 4 * LVAll ∧ 2 * LVAll ≤ (t - 21) + 7)")&&B.branch_proof.includes("exact ⟨widthData, oldestBounds, clockTwentyFour, clockTwentyEight,"));
 const groups=[B.general,B.extra],expectedGroups=[];
 for(const first of [1,4]){
  const xs=[];for(const part of ["w","LW","canW","clockW","edgeW","haW"])for(let j=first;j<first+3;j++)xs.push(part+j+"Deep");expectedGroups.push(xs);
 }
 ck("each triple retains exactly18 ordered witnesses and proofs",groups.every((g,i)=>U.eq(g.constructor,expectedGroups[i])&&g.constructor.length===18));
 ck("general branch retains all23 values including guarded second triple",U.eq(tuple(B.branch_proof),["widthData","oldestBounds","clockTwentyFour","clockTwentyEight",...expectedGroups[0],"extraZero"]));
 for(let j=1;j<=6;j++){
  const offset=21+j,prev=j===1?"vAll":"w"+(j-1)+"Deep",prevL=j===1?"LVAll":"LW"+(j-1)+"Deep",prevCan=j===1?"canVAll":"canW"+(j-1)+"Deep";
  const block=j<=3?B.general:B.extra,flat=n(block.proof);
  ck("same canonical source and physical edge "+j,flat.includes("have clockW"+j+"Deep : (t - "+offset+") + 1 = t - "+(offset-1)+" := by omega")&&flat.includes("canonical_exists (orbit 196 (t - "+offset+")) (orbit_positive 196 (by decide) (t - "+offset+"))")&&flat.includes("simpa only [clockW"+j+"Deep] using "+prevCan)&&flat.includes("physical_step_of_orbit 196 (t - "+offset+") w"+j+"Deep "+prev+" LW"+j+"Deep "+prevL+" canW"+j+"Deep targetW"+j+"Deep")&&flat.includes("NormalizationBridge.canonical_admissible (orbit 196 (t - "+offset+")) w"+j+"Deep LW"+j+"Deep canW"+j+"Deep")&&block.proposition.includes("PhysicalStep (columnSum w"+j+"Deep LW"+j+"Deep) (columnSum "+prev+" "+prevL+") LW"+j+"Deep "+prevL));
 }
 ck("extra three edges attach to the already chosen w3Deep",B.extra.proposition.includes("(columnSum w3Deep LW3Deep) LW4Deep LW3Deep")&&B.extra.proof.includes("using canW3Deep")&&B.branch_proof.includes("have lateClock := clockTwentyEight zeroD"));
 ck("exactly six new canonical choices and maps occur", (src.match(/:= canonical_exists/g)||[]).length===6&&(src.match(/:= physical_step_of_orbit/g)||[]).length===6&&(src.match(/:= NormalizationBridge.canonical_admissible/g)||[]).length===6);
 ck("all seven public API headers match complete context declarations",C.complete_called_public_interfaces.length===7&&C.complete_called_public_interfaces.every(a=>{const r=C.complete_source_context.find(r=>r.module===a.module);return r&&U.eq(r.pin,a.source)&&H.declarations(r.complete_text).some(d=>d.name===a.name&&d.header===a.complete_header);}));
 const ctx=C.complete_source_context,mods=new Map(ctx.map(r=>[r.module,r])),edges=[],ext=[];
 ck("all64 complete source-context bodies authenticate",ctx.length===64&&mods.size===64&&ctx.every(r=>pinId(r.complete_text,r.pin)));
 for(const r of ctx){for(const dep of r.direct_imports)(mods.has(dep)?edges:ext).push({from:r.module,to:dep});}
 ck("all imports are literal and complete graph has119 edges",ctx.every(r=>U.eq((r.complete_text.match(/^import .+$/gm)||[]).map(s=>s.slice(7)),r.direct_imports))&&edges.length===119&&U.eq(edges,C.literal_import_graph.complete_context_edges)&&U.eq(ext,C.literal_import_graph.external_edges));
 ck("every62 actual105 context record is literal",P.complete_source_context.length===62&&P.complete_source_context.every(r=>U.eq(r,mods.get(r.module)))&&C.conservation.parent_records.every(r=>U.sha256(U.canonical(mods.get(r.module)))===r.record_hash));
 ck("all7 donor records remain whole including explicit overlap metadata",W.author_checker_inputs.context.length===7&&C.conservation.provider_records.length===7&&C.conservation.provider_records.every(r=>U.eq(r.record,W.author_checker_inputs.context.find(v=>v.module===r.module))&&U.sha256(U.canonical(r.record))===r.record_hash));
 ck("six overlaps preserve exact proof bytes and import order",C.conservation.overlaps.length===6&&C.conservation.overlaps.every(o=>mods.get(o.module).complete_text===o.complete_provider_record.complete_text&&U.eq(mods.get(o.module).direct_imports,o.complete_provider_record.direct_imports)));
 ck("sole overlap variation is explicit accepted18379 metadata",C.conservation.overlaps.filter(o=>!o.same_record).length===1&&C.conservation.overlaps.find(o=>!o.same_record).module==="P196.Direct196Nongrowth.ThreeElevenFifteenSixOlderIncoming"&&mods.get("P196.Direct196Nongrowth.ThreeElevenFifteenSixOlderIncoming").pin.blob==="18379bfb0083776f7c822eb47e1e5be929e55076");
 const seen=new Set(),active=new Set();let cycle=false;function visit(m){if(active.has(m)){cycle=true;return;}if(seen.has(m))return;active.add(m);for(const e of edges.filter(e=>e.from===m))visit(e.to);active.delete(m);seen.add(m);}visit(C.module);
 ck("operative63-node117-edge closure is acyclic",seen.size===63&&!cycle&&edges.filter(e=>seen.has(e.from)).length===117&&U.eq([...mods.keys()].filter(m=>!seen.has(m)),C.literal_import_graph.nonoperative_donor_context));
 const topo=C.literal_import_graph.dependency_first_topological_order;
 ck("complete operative dependency order is valid",topo.length===63&&new Set(topo).size===63&&topo.every(m=>seen.has(m))&&edges.filter(e=>seen.has(e.from)).every(e=>topo.indexOf(e.to)<topo.indexOf(e.from)));
 ck("new source adds only the specified two imports",U.eq((src.match(/^import .+$/gm)||[]).map(s=>s.slice(7)),["P196.Direct196Nongrowth.CanonicalTenNineThreeBOneCZeroOlderRows","P196.Direct196Nongrowth.SixEightFourteenEighteenOlderWidth"]));
 ck("complete source builder identity and output reproduce exactly",pinId(G.complete_builder,G.builder)&&U.eq((new Function(G.complete_builder))()(G.complete_inputs,U),G.complete_output)&&G.complete_output.source===src&&G.complete_output.audit===aud&&U.eq(C.construction.builder_output,G.complete_output));
 const get=(o,path)=>path.slice(0,-1).reduce((v,k)=>v[k],o);
 const oldRecipe=JSON.parse(JSON.stringify(R));
 for(const op of [...K.operations].reverse()){const o=get(oldRecipe,op.path),k=op.path.at(-1);if(!U.eq(o[k],op.after))throw Error("metadata after");if(op.op==="add")delete o[k];else o[k]=op.before;}
 const oldRaw=U.canonical(oldRecipe);
 ck("all five parent-metadata operations invert to exact old recipe",K.operations.length===5&&pinId(oldRaw,K.old)&&U.eq(K.selected,I.recipe.pin));
 const forward=JSON.parse(oldRaw);for(const op of K.operations){const o=get(forward,op.path),k=op.path.at(-1);if(op.op==="replace"&&!U.eq(o[k],op.before))throw Error("metadata before");o[k]=op.after;}
 ck("metadata-only forward restores complete selected recipe",U.canonical(forward)===I.recipe.raw&&oldRecipe.inputs.source===R.inputs.source&&oldRecipe.inputs.audit===R.inputs.audit&&U.eq(oldRecipe.inputs.generation,R.inputs.generation));
 ck("metadata correction preserves source audit builder checker and author result identities",U.eq(K.source_unchanged,C.source)&&U.eq(K.audit_unchanged,C.audit)&&U.eq(K.generator_unchanged,C.construction.builder)&&U.eq(K.checker_unchanged,C.construction.checker)&&U.eq(K.author_result_unchanged,C.construction.author_result_pin));
 const ep=(new Function(R.complete_endpoint_parser+";return endpointRecords;"))();
 const author=(new Function(R.complete_checker))()(R.inputs,U,ep);
 ck("author29 reproduction is exact but credited separately",author.author_checks===29&&author.all_checks_pass&&pinId(U.canonical(author),R.expected_result)&&U.eq(author,C.construction.author_result));
 ck("source-only actions and inherited pending boundaries remain",C.native.status==="NOT_RUN"&&Object.values(C.actions).every(v=>v===false)&&P.independent_review.status==="PENDING"&&G.native==="NOT_RUN"&&V.native.status==="NOT_RUN");
 return {schema:"P196_C253_ACTUAL106_INDEPENDENT_REVIEW_V1",reviewer:"/root/boundary_physical",status:checks.every(x=>x.pass)?"GENUINE_CONSUMER_SOURCE_API_PASS_NATIVE_PENDING":"FINDINGS",subject:I.subject.pin,source:C.source,audit:C.audit,checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,authorship:{source_author:"/root",width_donor_author:"/root/boundary_physical",width_independent_authority:I.width_peer.pin,author29_credit:"SEPARATE_NOT_RECOUNTED"},native:"NOT_RUN",actions:{original_endpoint:0,opaque_body:0,native:0,ref:0,control:0}};
}