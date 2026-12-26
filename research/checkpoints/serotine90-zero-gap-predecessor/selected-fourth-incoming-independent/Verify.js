function verifySelectedFourthSuppliers(I){
 const U=Function(I.utility_factory)(),P=Function(I.parser+"\nreturn {declaration,maskComments};")(),checks=[],id=s=>U.rawIdentity(U.utf8Encode(s)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(name,condition){checks.push({name,passed:!!condition});}
 const im=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]),rows=new Map(I.rows.map(r=>[r.module,r])),role=Object.fromEntries(I.endpoints.map(e=>[e.role,e]));let edges=0;
 for(const [m,s] of Object.entries(I.sources)){const r=rows.get(m);ck("sourceIdentity:"+m,!!r&&id(s).bytes===r.bytes&&id(s).computed_git_blob===r.computed_git_blob&&id(s).sha256===r.sha256);ck("sourceImports:"+m,eq(im(s),r.imports));for(const d of im(s)){ck("closed:"+m+"->"+d,d==="Std"||typeof I.sources[d]==="string");if(d!=="Std")edges++;}}
 ck("sevenNodeSevenEdgeClosure",Object.keys(I.sources).length===7&&rows.size===7&&edges===7);
 ck("FoundationExact",id(I.sources["P196.Foundations.LychrelDigitSums"]).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 const sourcePins={bound:"673f66619f52acd35fedf116da3c52bd00d17335",fourthA:"8e81ae330c4849c3a6623618e2087026f863fefb",fourthB:"99c30db544ed06847957e4e47244fbfb1a8883ba"},auditPins={bound:"aec016117c26f5c24601173be1af376c776f2804",fourthA:"406fddba0277c9c735819f6d079d6c8a4dfafc13",fourthB:"f5e402fee4e814a8a0433e45b63e2ced8ad7eb00"};
 let args=0;
 for(const e of I.endpoints){const s=I.sources[e.module],d=P.declaration(s,e.name),a=e.audit_body,mask=P.maskComments(s);args+=d.arguments.length;
 ck("selectedSource:"+e.role,id(s).computed_git_blob===sourcePins[e.role]&&eq(id(s),e.source));
 ck("selectedAudit:"+e.role,id(a).computed_git_blob===auditPins[e.role]&&eq(id(a),e.audit));
 ck("wholePublicType:"+e.role,d.header===e.full_header&&d.result===e.result&&eq(d.arguments,e.arguments)&&d.arguments.length===e.arity);
 ck("wholeImportedHeader:"+e.role,e.full_example_header===d.header.replace("theorem "+e.name,"example")&&a.includes(e.full_example_header+" :="));
 ck("auditImport:"+e.role,eq(im(a),[e.module]));
 ck("auditApplication:"+e.role,a.includes("\n  "+e.name+" "+d.arguments.map(x=>x.name).join(" ")));
 ck("auditAxioms:"+e.role,a.includes("#print axioms "+e.qualified_name));
 ck("ordinarySource:"+e.role,!/\b(?:sorry|admit|axiom|native_decide|run_tac|by_contra)\b/.test(mask.replace(/#print axioms[^\n]*/g,"")));
 ck("singlePublic:"+e.role,[...mask.matchAll(/^theorem\s+/gm)].length===1);
 }
 ck("full7_9_9",eq(I.endpoints.map(e=>e.arity),[7,9,9])&&args===25);
 const f=I.sources["P196.Foundations.LychrelDigitSums"],b=I.sources[role.bound.module],a=I.sources[role.fourthA.module],c=I.sources[role.fourthB.module];
 ck("positiveLeadingDefinition",f.includes("0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18)"));
 for(const name of ["folded_carry_transition","folded_delay_update","folded_emission_overflow","next_column_no_overflow","next_column_overflow_outer","carry_bounded"])ck("FoundationPublic:"+name,P.declaration(f,name).prefix.startsWith("theorem "));
 ck("priorTriplePeer",I.prior_classifier_peer==="8966aedeaabb2726a1c101d699e7818a03d26d3d");

 const h=P.declaration(b,"growing_next_emission");
 ck("growingDelayActualIndex",h.header.includes("nextColumns v V (i+1)")&&h.header.includes("(v i + carry v (V-(i+1))) % 10")&&h.proof.includes("have hIndex : V-1-i = V-(i+1) := by omega"));
 ck("growthFromPositiveHead",b.includes("have hPositive := hv.2.1")&&b.includes("by_cases hNG : carry v V = 0")&&b.includes("next_column_no_overflow v V 0 hv.1 hv.2.2.2.1 hNG"));
 ck("leadingTenLowOne",b.includes("have hv0 : v 0 = 10 := by omega")&&b.includes("have hL1 : carry v 1 = 1 := by omega"));
 ck("actualFirstCellCases",b.includes("(v 1 = 5 ∧ carry v 2 = 0 ∧ carry v (V-1) = 0) ∨")&&b.includes("(v 1 = 14 ∧ carry v 2 = 1 ∧ carry v (V-1) = 1)"));
 ck("actualReflectedThird",b.includes("have hHigh2 := (folded_carry_transition v V 2 (by omega) hv.2.2.2.1).2")&&b.includes("rw [hIndex2] at hHigh2"));
 ck("delayedFourthBound",b.includes("have hDelayedLower : 7 ≤ (v 2 + carry v (V-3)) % 10 := by omega")&&b.includes("have hEmit3 := growing_next_emission v V 2 hv (by omega) hG"));
 ck("full4Room",role.bound.full_header.includes("(hV : 4 ≤ V)")&&b.includes("have hIndex2 : V-1-2 = V-3 := by omega"));
 const helperA=a.slice(a.indexOf("private theorem same_nongrowing_cell_balance"),a.indexOf("\ntheorem ")),helperC=c.slice(c.indexOf("private theorem same_nongrowing_cell_balance"),c.indexOf("\ntheorem "));
 ck("identicalPrivateBalanceCopies",helperA===helperC);
 ck("balanceUsesActualPorts",helperA.includes("folded_carry_transition u U i hi hu.2.2.2.1")&&helperA.includes("next_column_no_overflow u U i hi hu.2.2.2.1 hNG")&&helperA.includes("rw [hIndex] at hHigh hEmit"));
 ck("AFullTripleApplication",a.includes("have hOld := five_leading_selected_triples_nongrowing\n    u t U T hu hWidth hEdge hT hTripleHead"));
 ck("AWholeTripleReturn",a.includes("refine ⟨hOld, ?_⟩")&&role.fourthA.result.includes("(4 ≤ U ∧ U = T ∧ carry u U = 0 ∧\n      FiveLeadingSelectedTripleProfile u t U)"));
 ck("AActualThirdPorts",a.includes("same_nongrowing_cell_balance u U 3 hu (by omega) hNG")&&a.includes("carry u (U-4)"));
 ck("ACase13Initial",a.includes("[2,13,6]")&&a.includes("have hCell3 : u 3 = 5 ∧ carry u 4 = 0 ∧ carry u (U-4) = 1 := by omega"));
 ck("ACase18Initial",a.includes("[2,13,8]")&&a.includes("have hCell3 : u 3 = 10 ∧ carry u 4 = 1 ∧ carry u (U-4) = 1 := by omega"));
 ck("ASameTargetRows",a.includes("have hOut3 : nextColumns u U 3 = 11 := (hEdge 3 (by omega)).trans h3")&&a.includes("have hOut3 : nextColumns u U 3 = 1 := (hEdge 3 (by omega)).trans h3"));
 ck("BInputRoomFromWidth",c.includes("have hm : nextWidth u U ≤ U+1 := by")&&c.includes("have hUThree : 3 ≤ U := by")&&c.includes("have hUFour : 4 ≤ U := by omega"));
 ck("BLeadingGrowthEleven",c.includes("have hu0 : u 0 = 11 := by omega")&&c.includes("(11 + carry u (U-1)) % 10"));
 ck("BSecondGrowthContradiction",c.includes("have hOut1 : nextColumns u U 1 = 13")&&c.includes("have hFirst : (u 1 + carry u 1) % 10 < 10 := Nat.mod_lt _ (by decide)")&&c.includes("rw [hOut1,hDelay] at hEmit1"));
 ck("BWidthNormalization",c.includes("have hUT : U = T := by simpa only [nextWidth,if_pos hNG] using hWidth"));
 ck("BLeadingActualCells",c.includes("u 0 = 1 ∧ carry u 1 = 0 ∧ carry u (U-1) = 0")&&c.includes("u 1 = 6 ∧ carry u 2 = 0 ∧ carry u (U-2) = 1"));
 ck("BCase13FourthTwo",c.includes("u 2 = 13 ∧ carry u 3 = 1 ∧ carry u (U-3) = 0")&&c.includes("u 3 = 2 ∧ carry u 4 = 0 ∧ carry u (U-4) = 0"));
 ck("BCase14FourthFour",c.includes("u 2 = 14 ∧ carry u 3 = 1 ∧ carry u (U-3) = 0")&&c.includes("u 3 = 4 ∧ carry u 4 = 0 ∧ carry u (U-4) = 1"));
 for(const [r,src] of [["fourthA",a],["fourthB",c]]){ck("completeDefinition:"+r,src.includes(I.profiles[r]));ck("profileAuditVisible:"+r,role[r].audit_body.includes("open "+role[r].module));}

 ck("fourFixedProfiles",I.fixed_profiles.length===4);
 for(const r of I.fixed_profiles){const tag=r.role+":"+r.case,def=I.profiles[r.role];ck("fixedShape:"+tag,r.target.length===4&&r.coefficients.length===4&&r.low.length===5&&r.high.length===5);
 ck("coefficientLiteral:"+tag,def.includes("["+r.coefficients.join(",")+"]"));
 ck("lowLiteral:"+tag,def.includes("["+r.low.join(",")+"]"));ck("highLiteral:"+tag,def.includes("["+r.high.join(",")+"]"));
 ck("fixedBounds:"+tag,r.coefficients.every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&r.low.every(x=>x===0||x===1)&&r.high.every(x=>x===0||x===1)&&r.low[0]===0&&r.high[0]===0);
 for(let j=0;j<4;j++){const x=r.coefficients[j],l=r.low[j],l1=r.low[j+1],h0=r.high[j],h1=r.high[j+1],y=r.target[j];ck("lowCell:"+tag+":"+j,Math.floor((x+l)/10)===l1);ck("reflectedCell:"+tag+":"+j,Math.floor((x+h1)/10)===h0);ck("emissionCell:"+tag+":"+j,(x+l)%10+(x+h1)%10===y&&y+10*(l1+h0)===2*x+l+h1);}}
 ck("threeHeaderCorrespondences",I.header_correspondences.length===3);
 for(const x of I.header_correspondences){const e=role[x.role];ck("headerCorrespondenceBound:"+x.role,x.before===e.full_header&&x.after===e.full_example_header&&eq(id(x.before),x.before_identity)&&eq(id(x.after),x.after_identity));ck("headerForward:"+x.role,x.before.slice(x.offset,x.offset+x.deleted.length)===x.deleted&&x.before.slice(0,x.offset)+x.inserted+x.before.slice(x.offset+x.deleted.length)===x.after);ck("headerReverse:"+x.role,x.after.slice(x.offset,x.offset+x.inserted.length)===x.inserted&&x.after.slice(0,x.offset)+x.deleted+x.after.slice(x.offset+x.inserted.length)===x.before);}
 const failed=checks.filter(x=>!x.passed);return {schema:"p196-selected-fourth-independent-checks-v1",status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY",passed:checks.length-failed.length,total:checks.length,failed,scope:{new_modules:3,full_endpoints:3,arities:[7,9,9],explicit_arguments:25,source_nodes:7,project_edges:7,fixed_profile_rows:4,fixed_cells:16},checks,limitations:["Independent source/API read and fixed supplied profile consistency only; no Lean execution.","The16 fixed cells are the four exact public profiles, not a new scalar census or full-row realizability evidence.","No original author inverse or author executable was supplied for reproduction.","No actual196 selector or original18 composition is asserted by these generic lemmas."]};
}
