function verifyFreeBitSevenCellOriginal18(I) {
  const U=Function(I.utility_factory)(),P=Function(I.parser+"\nreturn {declaration,parseExpression,flattenRight,maskComments};")();
  const checks=[],id=s=>U.rawIdentity(U.utf8Encode(s)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function ck(name,condition){checks.push({name,passed:!!condition});}
  const files=Object.fromEntries(I.files.map(f=>[f.role,f])),api=JSON.parse(files.api.body),cl=JSON.parse(files.closure.body),contract=JSON.parse(files.contract.body);
  for(const f of I.files){const x=id(f.body);ck("file:"+f.role,x.bytes===f.bytes&&x.sha256===f.sha256&&x.computed_git_blob===f.git_blob);}
  const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),rows=new Map(cl.rows.map(r=>[r.module,r])),edges=[];
  for(const [m,s] of Object.entries(I.sources)){
    const r=rows.get(m),x=id(s),im=imports(s);
    ck("source:"+m,!!r&&x.bytes===r.bytes&&x.sha256===r.sha256&&x.computed_git_blob===r.computed_git_blob);
    ck("imports:"+m,!!r&&eq(r.imports,im));
    for(const dep of im){ck("closed:"+m+"->"+dep,dep==="Std"||typeof I.sources[dep]==="string");if(I.sources[dep])edges.push({from:m,to:dep});}
  }
  ck("41nodes",Object.keys(I.sources).length===41&&rows.size===41&&cl.nodes===41);
  ck("58edges",edges.length===58&&cl.edges===58&&eq(edges,cl.project_edges));
  const order=cl.topological_modules;ck("topologyComplete",order.length===41&&new Set(order).size===41&&Object.keys(I.sources).every(m=>order.includes(m)));
  for(const e of edges)ck("topological:"+e.from+"->"+e.to,order.indexOf(e.to)<order.indexOf(e.from));
  ck("selected820f",id(I.sources["P196Research82.Source35OriginalRowIdentification"]).computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492");
  ck("historicalFailureQualified",cl.historical_row_source==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4"&&cl.historical_row_status.includes("KNOWN_NATIVE_FAILURE"));
  const pins={root_source:"326d61591477623776a28961356b11a95c041c88",root_audit:"db60508453b3c2e3836f4c1f59cb5b93ec85cc15",generic_source:"06e14a58accf6654e54a5b02b28f4517b761e0b5",generic_audit:"61b4ccfef94de380cac44128908ce821f45bf177",actual_source:"c3f1614498d3c8e4d15bf6011cdbdb8edd1fc8e1",actual_audit:"8dabc0847b775b0204a4ccabac8b2932c2e81251"};
  for(const [r,p] of Object.entries(pins))ck("selected:"+r,id(files[r].body).computed_git_blob===p);
  const declarations={};let arity=0;
  for(const ep of api.endpoints){
    const s=files[ep.role+"_source"].body,a=files[ep.role+"_audit"].body,d=P.declaration(s,ep.name),ex=d.header.replace("theorem "+ep.name,"example");declarations[ep.role]=d;arity+=d.arguments.length;
    ck("header:"+ep.role,ep.full_header===d.header&&ep.result===d.result&&eq(ep.arguments,d.arguments)&&ep.arity===d.arguments.length);
    ck("auditHeader:"+ep.role,ep.full_example_header===ex&&a.includes(ex+" :="));
    ck("endpointPool:"+ep.role,I.sources[ep.module]===s&&eq(ep.source,id(s))&&eq(ep.audit,id(a)));
    ck("auditImport:"+ep.role,eq(imports(a),[ep.module]));
    ck("prints:"+ep.role,a.includes("#print axioms "+ep.qualified_name)&&s.includes("#print axioms "+ep.name));
    const mask=P.maskComments(s).replace(/#print axioms[^\n]*/g,"");
    ck("noEscape:"+ep.role,!/\b(?:sorry|admit|axiom|native_decide|run_tac|by_contra)\b/.test(mask));
    ck("oneEndpoint:"+ep.role,[...mask.matchAll(/^theorem\s+/gm)].length===1);
  }
  ck("scope3Full55",api.endpoints.length===3&&arity===55&&eq(api.endpoints.map(e=>e.arity),[18,19,18])&&api.scope.new_modules===3);
  ck("authorship",api.scope.authors.root.modules===1&&api.scope.authors.current_gaps.modules===2);
  const root=files.root_source.body,generic=files.generic_source.body,actual=files.actual_source.body;

  ck("literalRoot18Call",generic.includes("free_bit_sixth_eighteen_forces_nongrowing_predecessor\n    u t U T a b hu hWidth hEdge ha hb hT h0 h1 h2 h3 h4 h5"));
  ck("rootFullAudit",files.root_audit.body.includes("free_bit_sixth_eighteen_forces_nongrowing_predecessor\n    u t U T a b hu hWidth hEdge ha hb hT h0 h1 h2 h3 h4 h5"));
  ck("genericFullAudit",files.generic_audit.body.includes("u t U T a b hu hWidth hEdge ha hb hT h0 h1 h2 h3 h4 h5 h6"));
  ck("rootCompleteProfile",root.includes("NongrowingTenFourSevenProfile u U a b")&&root.includes("u t U T a b hu hWidth hEdge ha hb h0 h1 h2 h3 h4"));
  ck("rootDelayedEmission",root.includes("folded_delay_update u U 4")&&root.includes("folded_emission_overflow u U 5")&&root.includes("(7 + 9 * e + z) % 10 ≤ 8 := by omega")&&root.includes("Nat.mod_lt _ (by decide)"));
  const helper=api.helper_reuse.literal_body;
  ck("donorIdentity",id(I.donors.old15).computed_git_blob==="9cecbcd9c235635855d4747c426b4ffc9fe69f8c");
  ck("literalHelper",I.donors.old15.includes(helper)&&generic.includes(helper));
  ck("physicalCellLaws",helper.includes("folded_carry_transition u U i hi hu.2.2.2.1")&&helper.includes("next_column_no_overflow u U i hi hu.2.2.2.1 hNG")&&helper.includes("U-1-i = U-(i+1)"));
  const ds=generic.indexOf("def FreeBitEarlierSevenCellProfile"),de=generic.indexOf("\n\nprivate theorem",ds),def=generic.slice(ds,de);
  ck("definitionLiteral",def===api.profile_definition);
  ck("sixArms",P.flattenRight(P.parseExpression(def.slice(def.indexOf(":=")+2)).root,"∨").length===6);
  ck("heldDiagnostic",id(I.diagnostic).computed_git_blob==="767477d0c417a909a2cb1d8b037cff7d3e8b18ff");
  const diag=JSON.parse(I.diagnostic),traces=diag.rows.flatMap(r=>r.g===0?r.traces.traces.map(t=>({a:r.a,b:r.b,coeff:t.input,low:t.low,high:t.high,target:r.target})):[]);
  ck("sixFixedTraces",traces.length===6&&eq(traces,api.profiles));
  ck("diagnosticOnly",diag.status==="COMPUTATIONAL_DIAGNOSTIC_NOT_LEAN_VERIFIED"&&diag.rows.every(r=>r.traces.global_word_realization===false&&r.traces.lean_verified===false));
  const coeffs=[[5,2,3,12,4,9,4],[5,2,3,12,9,8,9],[5,2,3,12,9,8,14],[5,6,13,11,14,8,9],[5,6,13,11,14,8,14],[5,6,18,1,14,18,14]],bits=[[0,0],[0,0],[0,0],[1,0],[1,0],[1,1]],list=x=>"["+x.join(", ")+"]";
  const expectedDef="def FreeBitEarlierSevenCellProfile (u : Nat → Nat) (U a b : Nat) : Prop :=\n  "+traces.map(c=>"(a = "+c.a+" ∧ b = "+c.b+" ∧\n    [u 0, u 1, u 2, u 3, u 4, u 5, u 6] = "+list(c.coeff)+" ∧\n    [carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5, carry u 6, carry u 7] = "+list(c.low)+" ∧\n    [carry u U, carry u (U-1), carry u (U-2), carry u (U-3), carry u (U-4), carry u (U-5), carry u (U-6), carry u (U-7)] = "+list(c.high)+")").join(" ∨\n  ");
  ck("allVectors",def===expectedDef);
  const dist={"00":0,"01":0,"10":0,"11":0};
  for(let n=0;n<traces.length;n++){const r=traces[n];dist[""+r.a+r.b]++;
    ck("coefficients:"+n,eq(r.coeff,coeffs[n]));ck("bits:"+n,eq([r.a,r.b],bits[n]));
    ck("bounds:"+n,r.coeff.length===7&&r.low.length===8&&r.high.length===8&&r.low[0]===0&&r.high[0]===0&&r.coeff.every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&[...r.low,...r.high].every(x=>x===0||x===1));
    ck("target:"+n,eq(r.target,[10,4+9*r.a,7+9*r.b,4,9,18,9]));
    for(let j=0;j<7;j++)ck("physicalFixedCell:"+n+":"+j,r.low[j+1]===Math.floor((r.coeff[j]+r.low[j])/10)&&r.high[j]===Math.floor((r.coeff[j]+r.high[j+1])/10)&&r.target[j]+10*(r.low[j+1]+r.high[j])===2*r.coeff[j]+r.low[j]+r.high[j+1]);
  }
  ck("bitDistribution",eq(dist,api.scope.bit_distribution));

  const branchStart=generic.indexOf("rcases hProfile with hA | hB | hC | hD | hE | hF"),branches=generic.slice(branchStart).split(/\n  · /).slice(1);
  ck("sixOldArms",branchStart>=0&&branches.length===6);
  const portModes=[[0,0],[1,0],[0,1],[1,0],[0,1],[1,1]],rightCounts=[0,3,0,7,0,5],leftCounts=[1,2,0,2,0,0];
  for(let n=0;n<6;n++){const s=branches[n],tag="ABCDEF"[n];
    ck("armOrigin:"+tag,s.includes(":= h"+tag));
    ck("oldPhysicalPorts:"+tag,s.includes("carry u 5 = "+portModes[n][0])&&s.includes("carry u (U-5) = "+portModes[n][1]));
    ck("normalizedCell:"+tag,s.includes("rw [hL5] at hLow6 hEmit5")&&s.includes("rw [hH5] at hHigh5 hEmit5"));
    ck("disjunctionRoute:"+tag,(s.match(/apply Or.inr/g)||[]).length===rightCounts[n]&&(s.match(/apply Or.inl/g)||[]).length===leftCounts[n]);
  }
  ck("twoPhysicalContradictions",branches[2].includes("exfalso\n    omega")&&branches[4].includes("exfalso\n    omega"));
  ck("AExactCells",branches[0].includes("u 5 = 9 ∧ carry u 6 = 0 ∧ carry u (U-6) = 0")&&branches[0].includes("u 6 = 4 ∧ carry u 7 = 0 ∧ carry u (U-7) = 1"));
  for(const n of [1,3])ck("twoExtensions:"+n,branches[n].includes("u 5 = 8 ∧ carry u 6 = 0 ∧ carry u (U-6) = 1")&&branches[n].includes("u 6 = 9 ∧ carry u (U-7) = 1")&&branches[n].includes("u 6 = 14 ∧ carry u (U-7) = 1")&&branches[n].includes("carry u 7 = 0 ∨ carry u 7 = 1"));
  ck("FExactCells",branches[5].includes("u 5 = 18 ∧ carry u 6 = 1 ∧ carry u (U-6) = 1")&&branches[5].includes("u 6 = 14 ∧ carry u 7 = 1 ∧ carry u (U-7) = 0"));
  ck("allSixBitWitnesses",(generic.match(/refine ⟨haCase, hbCase, \?_, \?_, \?_⟩/g)||[]).length===6);
  ck("sixFullCoefficientExtensions",(generic.match(/xs \+\+ \[u 5, u 6\]/g)||[]).length===6);
  ck("sixFullLowExtensions",(generic.match(/xs \+\+ \[carry u 6, carry u 7\]/g)||[]).length===6);
  ck("sixFullHighExtensions",(generic.match(/xs \+\+ \[carry u \(U-6\), carry u \(U-7\)\]/g)||[]).length===6);
  for(const fragment of ["hu.2.2.1 5","hu.2.2.1 6","carry_bounded u U hu.2.2.1 6","carry_bounded u U hu.2.2.1 7","carry_bounded u U hu.2.2.1 (U-6)","carry_bounded u U hu.2.2.1 (U-7)"])ck("boundedPhysicalContext:"+fragment,generic.includes(fragment));
  const parentMod="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestIncomingProfile",parent=P.declaration(I.sources[parentMod],"original88_retained_oldest_actual_predecessor"),ad=declarations.actual;
  ck("parentBridgeIdentity",id(I.sources[parentMod]).computed_git_blob==="9a4afcdee918bf435a4b7f03c88b5c27d1ff2167");
  ck("unchangedActual18Caller",ad.arguments.length===18&&ad.prefix.replace("original88_retained_oldest_six_predecessor_profiles","NAME")===parent.prefix.replace("original88_retained_oldest_actual_predecessor","NAME"));
  const oldBlocks=P.flattenRight(P.parseExpression(parent.result).root,"∧"),newBlocks=P.flattenRight(P.parseExpression(ad.result).root,"∧");
  ck("fourWholeActualBlocks",oldBlocks.length===4&&newBlocks.length===4);
  for(let j=0;j<3;j++)ck("literalActualOldBlock:"+j,oldBlocks[j].raw===newBlocks[j].raw);
  function flat(n,out=[]){
    if(n.kind==="∃"){for(const g of n.binder.match(/\([^()]*\)/g)||[n.binder]){const s=g.replace(/^\(/,"").replace(/\)$/,""),at=s.indexOf(":");if(at<0)throw Error("binder");for(const name of s.slice(0,at).trim().split(/\s+/))out.push({kind:"witness",name,type:s.slice(at+1).trim()});}return flat(n.body,out);}
    if(n.kind==="∧"){out.push({kind:"fact",raw:n.left.raw});return flat(n.right,out);}out.push({kind:"fact",raw:n.raw});return out;
  }
  const oldTerms=flat(oldBlocks[3]),newTerms=flat(newBlocks[3]);
  ck("168To173",oldTerms.length===168&&newTerms.length===173);
  for(let j=0;j<168;j++)ck("sameActualTerm:"+j,eq(oldTerms[j],newTerms[j]));
  ck("same14Witnesses",oldTerms.filter(x=>x.kind==="witness").length===14&&eq(oldTerms.filter(x=>x.kind==="witness"),newTerms.filter(x=>x.kind==="witness")));
  ck("completeActualTermInventory",eq(api.actual_fourth_terms,newTerms));
  const added=["7 ≤ U","U = V","carry (columnSum u U) U = 0","NongrowingTenFourSevenProfile (columnSum u U) U a b","FreeBitEarlierSevenCellProfile (columnSum u U) U a b"];
  for(let j=0;j<5;j++)ck("actualNewField:"+j,newTerms[168+j].kind==="fact"&&newTerms[168+j].raw===added[j]);
  const labels=oldTerms.map((x,j)=>x.kind==="witness"?x.name:"hRetained"+String(j).padStart(3,"0"));
  ck("sameTupleDestruct",actual.includes("obtain ⟨"+labels.join(", ")+"⟩ := hSelected"));
  ck("sameTupleConstruct",actual.includes("exact ⟨hPrior, hAge, hFirst, "+labels.join(", ")+", hU7, hUV, hNG, hFive, hSeven⟩"));

  const requiredFacts={
    73:"a ≤ 1",74:"b ≤ 1",83:"columnSum v V 3 = 4",84:"columnSum v V 4 = 9",
    106:"columnSum v V 5 = 18",146:"columnSum v V 6 = 9",159:"24 ≤ V",
    164:"Admissible U (columnSum u U)",165:"nextWidth (columnSum u U) U = V",
    166:"∀ j, j < V → nextColumns (columnSum u U) U j = columnSum v V j"
  };
  for(const [n,s] of Object.entries(requiredFacts))ck("actualPortBinding:"+n,oldTerms[Number(n)].raw===s);
  ck("actualFull19SameCall",actual.includes("free_bit_seventh_nine_six_predecessor_profiles\n      (columnSum u U) (columnSum v V) U V a b\n      hRetained164 hRetained165 hRetained166 hRetained073 hRetained074 hV7\n      hv0 hv1 hv2 hRetained083 hRetained084 hRetained106 hRetained146"));
  ck("singleGenericApplication",actual.split("free_bit_seventh_nine_six_predecessor_profiles").length-1===1);
  ck("actualDerivedRoom",actual.includes("have hV7 : 7 ≤ V := Nat.le_trans (by decide) hRetained159"));
  for(let j=0;j<3;j++)ck("actualOldHead:"+j,actual.includes("congrArg (fun xs : List Nat => xs.getD "+j+" 0) hRetained077"));
  ck("noNewRepresentative",!actual.includes("canonical_exists")&&!actual.includes("canonical_step_pair_predecessor"));
  const caller="t K e13 f13 u17c v17c w17c H17c x13 p14c q15c r16c a17c hK hRows he hPrefix hwOne";
  ck("unchangedParentApplication",actual.includes("ZeroGapOriginal88OldestIncomingProfile.original88_retained_oldest_actual_predecessor\n      "+caller));
  ck("actualFullAudit",files.actual_audit.body.includes("    "+caller));
  ck("publicDefinitionVisibility",files.generic_audit.body.includes("open "+api.endpoints[1].module)&&files.actual_audit.body.includes("open "+api.endpoints[1].module)&&generic.includes("def FreeBitEarlierSevenCellProfile"));
  let stages=0;
  const pairs=[...I.inverse.creation_pairs,...I.inverse.correspondence_pairs];
  for(const pair of pairs){
    let body=pair.before;
    for(const s of pair.stages){ck("forwardSpan:"+pair.name,body.slice(s.offset,s.offset+s.deleted.length)===s.deleted);body=body.slice(0,s.offset)+s.inserted+body.slice(s.offset+s.deleted.length);stages++;}
    ck("forwardWhole:"+pair.name,body===pair.after);
    for(const s of [...pair.stages].reverse()){ck("inverseSpan:"+pair.name,body.slice(s.offset,s.offset+s.inserted.length)===s.inserted);body=body.slice(0,s.offset)+s.deleted+body.slice(s.offset+s.inserted.length);}
    ck("inverseWhole:"+pair.name,body===pair.before);
    ck("inverseIdentities:"+pair.name,eq(id(pair.before),pair.before_identity)&&eq(id(pair.after),pair.after_identity));
  }
  ck("complete14Pairs",I.inverse.creation_pairs.length===9&&I.inverse.correspondence_pairs.length===5&&pairs.length===14&&stages===14);
  ck("allNineFilesInvert",I.files.length===9&&I.files.every(f=>I.inverse.creation_pairs.some(p=>p.path===f.path&&p.before===""&&p.after===f.body)));
  ck("oldPacketsImmutable",I.inverse.old_packets_changed===false&&I.inverse.original_source_preservation.all_unchanged===true&&contract.old_packets_changed===false);
  ck("sourceOnlyStatus",contract.status==="SOURCE_ONLY_NATIVE_PENDING"&&contract.runtime_admission===null&&contract.native_execution===null&&contract.base===null&&I.inverse.native_executed===false);
  ck("noRealizabilityClaim",contract.nonclaims.includes("No actual196 occurrence or independent realizability of any profile is asserted."));
  return{schema:"p196-free-bit-seven-cell-original18-author-checks-v1",status:checks.every(x=>x.passed)?"PASS_SOURCE_ONLY":"FAIL",passed:checks.filter(x=>x.passed).length,total:checks.length,failed:checks.filter(x=>!x.passed),scope:api.scope,checks,limitations:["Complete source/API/inverse and 42 fixed supplied-cell checks; no Lean execution.","The Root full18 source and audit are included without editing.","No new scalar census, orbit scan, provider/original/ref or workflow action."]};
}
