function verifyOriginal88OldestFirstZeroProfile(I){
 const U=Function(I.utility_factory)(),P=Function(I.parser+"\nreturn {declaration,parseExpression,flattenRight,maskComments};")(),checks=[],id=s=>U.rawIdentity(U.utf8Encode(s)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(name,condition){checks.push({name,passed:!!condition});}
 const f=Object.fromEntries(I.files.map(x=>[x.role,x])),api=JSON.parse(f.api.body),cl=JSON.parse(f.closure.body),ct=JSON.parse(f.contract.body),src=f.source.body,audit=f.audit.body,e=api.endpoint;
 for(const x of I.files){const h=id(x.body);ck("file:"+x.role,h.bytes===x.bytes&&h.sha256===x.sha256&&h.computed_git_blob===x.git_blob);}
 const im=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),rows=new Map(cl.rows.map(r=>[r.module,r])),edges=[];
 for(const [m,s] of Object.entries(I.sources)){const r=rows.get(m),h=id(s);ck("source:"+m,!!r&&h.bytes===r.bytes&&h.sha256===r.sha256&&h.computed_git_blob===r.computed_git_blob);ck("imports:"+m,eq(im(s),r.imports));for(const d of im(s)){ck("closed:"+m+"->"+d,d==="Std"||typeof I.sources[d]==="string");if(I.sources[d])edges.push({from:m,to:d});}}
 ck("52Sources77Edges",Object.keys(I.sources).length===52&&rows.size===52&&cl.nodes===52&&edges.length===77&&cl.edges===77&&eq(edges,cl.project_edges));
 ck("topologicalNodes",cl.topological_modules.length===52&&new Set(cl.topological_modules).size===52&&Object.keys(I.sources).every(m=>cl.topological_modules.includes(m)));
 for(const x of edges)ck("topology:"+x.from+"->"+x.to,cl.topological_modules.indexOf(x.to)<cl.topological_modules.indexOf(x.from));
 ck("selected820f",id(I.sources["P196Research82.Source35OriginalRowIdentification"]).computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492");
 ck("selectedActual",id(src).computed_git_blob==="2223b362e1f991ccdac5739ddadc6d3596aa68c7"&&I.sources[e.module]===src);
 ck("selectedAudit",id(audit).computed_git_blob==="79e959090ee01fabfb14409a3b62d0b4f73a77f0");
 const d=P.declaration(src,e.name),parentModule="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestIncomingBitsZero",ps=I.sources[parentModule],pd=P.declaration(ps,"original88_retained_oldest_incoming_bits_zero");
 ck("parentLiteral",id(ps).computed_git_blob==="536afceb0c9f9c6f2551b8084b217c74e6e27f07");
 ck("same18Caller",d.prefix.replace(e.name,"NAME")===pd.prefix.replace("original88_retained_oldest_incoming_bits_zero","NAME")&&d.arguments.length===18);
 ck("wholeFullType",e.full_header===d.header&&e.result===d.result&&eq(e.arguments,d.arguments)&&e.arity===18&&eq(e.source,id(src))&&eq(e.audit,id(audit)));
 ck("wholeAudit",e.full_example_header===d.header.replace("theorem "+e.name,"example")&&audit.includes(e.full_example_header+" :=")&&eq(im(audit),[e.module]));
 const callers=d.arguments.map(x=>x.name).join(" ");ck("fullAuditApplication",audit.includes("\n    "+callers)&&audit.includes("#print axioms "+e.qualified_name));
 ck("fullParentApplication",src.includes(parentModule+".original88_retained_oldest_incoming_bits_zero\n      "+callers));
 const ob=P.flattenRight(P.parseExpression(pd.result).root,"∧"),nb=P.flattenRight(P.parseExpression(d.result).root,"∧");
 ck("fourBlocks",ob.length===4&&nb.length===4);for(let j=0;j<3;j++)ck("literalOldBlock:"+j,ob[j].raw===nb[j].raw);


 function flat(n,out=[]){if(n.kind==="∃"){for(const g of n.binder.match(/\([^()]*\)/g)||[n.binder]){const s=g.replace(/^\(/,"").replace(/\)$/,""),at=s.indexOf(":");if(at<0)throw Error("binder");for(const name of s.slice(0,at).trim().split(/\s+/))out.push({kind:"witness",name,type:s.slice(at+1).trim()});}return flat(n.body,out);}if(n.kind==="∧"){out.push({kind:"fact",raw:n.left.raw});return flat(n.right,out);}out.push({kind:"fact",raw:n.raw});return out;}
 const old=flat(ob[3]),now=flat(nb[3]);ck("185To188",old.length===185&&now.length===188);for(let j=0;j<185;j++)ck("sameTerm:"+j,eq(old[j],now[j]));
 ck("same16Witnesses",old.filter(x=>x.kind==="witness").length===16&&now.filter(x=>x.kind==="witness").length===16);
 ck("oldAndNewTermsInventoried",eq(old,api.old_fourth_terms)&&eq(now,api.new_fourth_terms));
 const norm=s=>s.replace(/\s+/g,"");
 const expected=[
 "[columnSum u U 0,columnSum u U 1,columnSum u U 2,columnSum u U 3,columnSum u U 4,columnSum u U 5,columnSum u U 6]=[5,2,3,12,4,9,4]",
 "[carry (columnSum u U) 0,carry (columnSum u U) 1,carry (columnSum u U) 2,carry (columnSum u U) 3,carry (columnSum u U) 4,carry (columnSum u U) 5,carry (columnSum u U) 6,carry (columnSum u U) 7]=[0,0,0,0,1,0,0,0]",
 "[carry (columnSum u U) U,carry (columnSum u U) (U-1),carry (columnSum u U) (U-2),carry (columnSum u U) (U-3),carry (columnSum u U) (U-4),carry (columnSum u U) (U-5),carry (columnSum u U) (U-6),carry (columnSum u U) (U-7)]=[0,0,0,1,0,0,0,1]"];
 for(let j=0;j<3;j++)ck("completeAddedList:"+j,now[185+j].kind==="fact"&&norm(now[185+j].raw)===norm(expected[j]));
 const labels=old.map((x,j)=>x.kind==="witness"?x.name:"hRetained"+String(j).padStart(3,"0"));
 ck("completeSameDestruct",src.includes("obtain ⟨"+labels.join(", ")+"⟩ := hSelected"));
 ck("completeSameConstructor",src.includes("exact ⟨hPrior, hAge, hFirst, "+labels.join(", ")+", hUSeven, hULowEight, hUHighEight⟩"));
 const expectedOld={158:"110 ≤ t",167:"23 ≤ U",172:"FreeBitEarlierSevenCellProfile (columnSum u U) U a b",175:"Canonical (orbit 196 (t-23)) z Z",176:"Admissible Z (columnSum z Z)",177:"nextWidth (columnSum z Z) Z = U",178:"∀ j, j < U → nextColumns (columnSum z Z) Z j = columnSum u U j",183:"a = 0",184:"b = 0"};
 for(const [k,s] of Object.entries(expectedOld))ck("physicalOld:"+k,old[Number(k)].raw===s);
 ck("retainedLate110",src.includes("have hLate : 110 ≤ t := hRetained158"));
 ck("uRoomInternallyDerived",src.includes("have hUSix : 6 ≤ U := Nat.le_trans (by decide) hRetained167"));
 ck("badHeadIsImplicationNotCaller",src.includes("have hBad : [columnSum u U 0,columnSum u U 1,columnSum u U 2,\n      columnSum u U 3,columnSum u U 4,columnSum u U 5] = [5,2,3,12,9,8] → False := by\n    intro hBadHead"));


 const helper=api.canonical_helper_copy.body,donor=I.sources["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestIncomingProfile"];
 ck("literalCanonicalHelper",api.canonical_helper_copy.source==="9a4afcdee918bf435a4b7f03c88b5c27d1ff2167"&&id(donor).computed_git_blob===api.canonical_helper_copy.source&&donor.includes(helper)&&src.includes(helper)&&ps.includes(helper));
 ck("twoGenuineHelperCalls",src.split("canonical_step_pair_predecessor").length-1===3);
 ck("rTimeIdentity",src.includes("have hTimeR : (t-24)+1 = t-23 := by omega")&&src.includes("(LychrelCertificates.orbit_add 196 (t-24) 1).symm"));
 ck("sTimeIdentity",src.includes("have hTimeS : (t-25)+1 = t-24 := by omega")&&src.includes("(LychrelCertificates.orbit_add 196 (t-25) 1).symm"));
 ck("rCanonicalSameZ",src.includes("have hzStep : Canonical (step (orbit 196 (t-24))) z Z := by\n      rw [hStepR]\n      exact hRetained175"));
 ck("sCanonicalSameR",src.includes("have hrStep : Canonical (step (orbit 196 (t-25))) r R := by\n      rw [hStepS]\n      exact hrCan"));
 ck("rPositiveActual",src.includes("canonical_step_pair_predecessor (orbit 196 (t-24)) z Z\n        (DecimalDigits.orbit_positive 196 (by decide) (t-24)) hzStep"));
 ck("sPositiveActual",src.includes("canonical_step_pair_predecessor (orbit 196 (t-25)) r R\n        (DecimalDigits.orbit_positive 196 (by decide) (t-25)) hrStep"));
 ck("rFiniteJoin",src.includes("have hrJoin : ∀ j, j < Z → nextColumns (columnSum r R) R j = columnSum z Z j")&&src.includes("exact (hzr j hj).symm"));
 ck("sFiniteJoin",src.includes("have hsJoin : ∀ j, j < R → nextColumns (columnSum s S) S j = columnSum r R j")&&src.includes("exact (hrs j hj).symm"));
 ck("sWidthRoomInternallyDerived",src.includes("have hZLarge : 23 ≤ Z := by omega\n    have hRLarge : 23 ≤ R := by omega\n    have hSSix : 6 ≤ S := by")&&src.includes("have hCap : nextWidth (columnSum s S) S ≤ S+1 := by\n        unfold nextWidth\n        split <;> omega"));
 ck("sameZtoUApplication",src.includes("five_two_three_twelve_nine_eight_incoming_profile\n      (columnSum z Z) (columnSum u U) Z U\n      hRetained176 hRetained177 hRetained178 hUSix hBadHead"));
 ck("wholeZProfile",src.includes("obtain ⟨hZSix,hZU,hzNG,hZCoefficients,hZLow,hZHigh⟩ := hZAll"));
 ck("sameRtoZApplication",src.includes("two_eleven_one_six_four_fourteen_incoming_profile\n      (columnSum r R) (columnSum z Z) R Z\n      hrAdm hrWidth hrJoin hZSix hZCoefficients"));
 ck("wholeRProfile",src.includes("obtain ⟨hRSix,hRZ,hrNG,hRCoefficients,hRLow,hRHigh⟩ := hRAll"));
 for(const [j,v] of [1,5,10,12,11,16].entries()){ck("rHeadProjection:"+j,src.includes("have hr"+j+" : columnSum r R "+j+" = "+v+" :=\n      congrArg (fun xs : List Nat => xs.getD "+j+" 0) hRCoefficients"));ck("sActualOutput:"+j,src.includes("have hsOut"+j+" : nextColumns (columnSum s S) S "+j+" = "+v+" :=\n      (hsJoin "+j+" (by omega)).trans hr"+j));}
 ck("sameStoRExclusion",src.includes("exact one_five_ten_twelve_eleven_sixteen_false\n      (columnSum s S) S hsAdm hSSix hsOut0 hsOut1 hsOut2 hsOut3 hsOut4 hsOut5"));


 const base="P196.Actual196NongrowthAdjacency.",specs=[
 ["first",base+"ZeroGapFiveTwoThreeTwelveNineEightIncoming","885a898e14b1b7fcb0216c70e3da2270712c9441","five_two_three_twelve_nine_eight_incoming_profile",9,"ca1ecaa46d6d060ce5df688f0ce76f1740fce97a"],
 ["second",base+"ZeroGapTwoElevenOneSixFourFourteenIncoming","b3dc800b43479836f22c9e1a799883470613d0b1","two_eleven_one_six_four_fourteen_incoming_profile",9,"27a78e218a666aaa4998285c69a3cebdf6a6e822"],
 ["bound",base+"ZeroGapOneFiveTenTwelveElevenSixthBound","6d712fe9a494cf1abfe7fff765ea0a2f09a6e005","one_five_ten_twelve_eleven_sixteen_false",10,"fb3b900e905d634ca069bfc0bc3856efd1e5b170"]];
 for(const [role,m,pin,name,arity,aPin] of specs){const s=I.sources[m],sd=P.declaration(s,name),sa=I.supplier_audits[role],h=sd.header.replace("theorem "+name,"example");ck("selectedSupplier:"+role,id(s).computed_git_blob===pin);ck("supplierArity:"+role,sd.arguments.length===arity);ck("supplierFullAudit:"+role,id(sa).computed_git_blob===aPin&&eq(im(sa),[m])&&(sa.includes(h+" :=")||sa.includes(h+":=")));ck("oneSupplierCall:"+role,src.split(name).length-1===1);}
 ck("selectedParentAudit",id(I.supplier_audits.parent).computed_git_blob==="39f7e5d17fe5147735391a85c92286492e64a19b");
 ck("normalizedSupplierSelection",api.transport_packet.selected_index==="04c556b58d0a140a89742954bfc9fd70507b29ef"&&cl.transport_normalization.first===specs[0][2]&&cl.transport_normalization.second===specs[1][2]&&cl.transport_normalization.observed_compiler_failure===false);
 ck("sameFourImports",eq(im(src),[parentModule,specs[0][1],specs[1][1],specs[2][1]]));
 const profileSource=I.sources[base+"ZeroGapFreeBitTenFourSevenSevenCellIncoming"];
 ck("selectedSixProfiles",id(profileSource).computed_git_blob==="06e14a58accf6654e54a5b02b28f4517b761e0b5");
 const ds=profileSource.indexOf("def FreeBitEarlierSevenCellProfile"),bs=profileSource.indexOf(":=",ds)+2,be=profileSource.indexOf("\nprivate theorem",bs),arms=P.flattenRight(P.parseExpression(profileSource.slice(bs,be).trim()).root,"∨").map(n=>P.flattenRight(n,"∧"));
 ck("sixCompleteProfileArms",arms.length===6&&arms.every(a=>a.length===5));
 ck("first00AlreadyFullProfile",arms[0][0].raw==="a = 0"&&arms[0][1].raw==="b = 0"&&arms[0].slice(2).every((f,j)=>norm(f.raw.replace(/\bu\b/g,"(columnSum u U)")).replace(/\(columnSumuU\)/g,"columnSumuU")===norm(expected[j]).replace(/\(columnSumuU\)/g,"columnSumuU")));
 for(let j=1;j<=2;j++){const rhs=arms[j][2].raw.split("=")[1].trim(),a=JSON.parse(rhs);ck("badArmSixPrefix:"+j,arms[j][0].raw==="a = 0"&&arms[j][1].raw==="b = 0"&&eq(a.slice(0,6),[5,2,3,12,9,8]));}
 for(let j=3;j<6;j++)ck("oneBitArm:"+j,arms[j][0].raw==="a = 1");
 const select=src.slice(src.indexOf("  have hFirst00"),src.indexOf("  obtain ⟨hUSeven"));
 ck("sixBranchSelection",select.includes("have hProfiles := hRetained172\n    unfold FreeBitEarlierSevenCellProfile at hProfiles\n    rcases hProfiles with hA | hB | hC | hD | hE | hF"));
 ck("firstArmFullThreeLists",select.includes("· exact hA.2.2"));
 for(const arm of ["B","C"])ck("badArmCompleteProjection:"+arm,select.includes("obtain ⟨_ha,_hb,hCoefficients,_hLow,_hHigh⟩ := h"+arm));
 ck("twoExactPrefixTakes",select.split("congrArg (fun xs : List Nat => xs.take 6) hCoefficients").length-1===2&&select.split("exact False.elim (hBad hBadHead)").length-1===2);
 for(const arm of ["D","E","F"])ck("retainedZeroContradiction:"+arm,select.includes("· have hOne := h"+arm+".1\n      omega"));


 const mask=P.maskComments(src).replace(/#print axioms[^\n]*/g,"");ck("noProofEscape",!/\b(?:sorry|admit|axiom|native_decide|run_tac|by_contra|unsafe)\b/.test(mask));ck("onePublicTheorem",[...mask.matchAll(/^theorem\s+/gm)].length===1);
 ck("auditInheritedNames",audit.includes("open P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSevenCellIncoming")&&audit.includes("open P196.Actual196NongrowthAdjacency.ZeroGapFiveLeadingSelectedTripleIncoming"));
 const inv=I.inverse,cp=inv.creation_pairs,dp=inv.correspondence_pairs,pairs=[...cp,...dp];ck("eightInversePairs",cp.length===5&&dp.length===3&&pairs.length===8&&eq(inv.counts,{whole_creations:5,correspondences:3,total_pairs:8,total_stages:8,total_positions:8}));let stageCount=0;
 for(const p of pairs){let s=p.before;ck("inverseBefore:"+p.name,eq(id(s),p.before_identity));for(const t of p.stages){ck("forwardSpan:"+p.name,s.slice(t.offset,t.offset+t.deleted.length)===t.deleted);s=s.slice(0,t.offset)+t.inserted+s.slice(t.offset+t.deleted.length);stageCount++;}ck("forwardWhole:"+p.name,s===p.after&&eq(id(s),p.after_identity));for(const t of [...p.stages].reverse()){ck("reverseSpan:"+p.name,s.slice(t.offset,t.offset+t.inserted.length)===t.inserted);s=s.slice(0,t.offset)+t.deleted+s.slice(t.offset+t.inserted.length);}ck("reverseWhole:"+p.name,s===p.before);}
 ck("eightInverseStages",stageCount===8);for(const p of cp)ck("completeCreation:"+p.name,p.before===""&&p.after===f[p.name].body&&p.path===f[p.name].path);
 ck("callerInverse",dp[0].before===pd.prefix&&dp[0].after===d.prefix);ck("termInverse",dp[1].before===ob[3].raw&&dp[1].after===nb[3].raw);ck("auditInverse",dp[2].before===d.header&&dp[2].after===e.full_example_header);
 ck("helperInverse",inv.helper_copy.body===helper&&inv.helper_copy.literal===true);
 ck("sourceOnlyBoundary",inv.old_packets_changed===false&&inv.native_executed===false&&ct.old_packets_changed===false&&ct.native_execution===null&&ct.runtime_admission===null&&ct.base===null);
 ck("scopeConsistency",eq(api.scope,ct.scope)&&api.scope.new_modules===1&&api.scope.full_endpoints===1&&api.scope.explicit_arguments===18&&api.scope.source_nodes===52&&api.scope.project_edges===77);
 const failed=checks.filter(x=>!x.passed);return{schema:"p196-original88-oldest-first-zero-profile-author-checks-v1",status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY",passed:checks.length-failed.length,total:checks.length,failed,scope:api.scope,checks,limitations:["Source/API/inverse and finite actual-row interface checks only; no Lean execution.","The selected transports normalize seven opaque-index hypotheses without altering their public types; no observed compiler failure is asserted.","The two internal predecessors are used only to reject the two bad00 profiles.","No new scalar enumeration, native acceptance, original/provider intake, workflow or ref action."]};
}
