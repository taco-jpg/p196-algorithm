function verifyOriginal88OldestBitsZero(I){
 const U=Function(I.utility_factory)(),P=Function(I.parser+"\nreturn {declaration,parseExpression,flattenRight,maskComments};")(),checks=[],id=s=>U.rawIdentity(U.utf8Encode(s)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(name,condition){checks.push({name,passed:!!condition});}
 const f=Object.fromEntries(I.files.map(x=>[x.role,x])),api=JSON.parse(f.api.body),cl=JSON.parse(f.closure.body),ct=JSON.parse(f.contract.body),src=f.source.body,audit=f.audit.body,e=api.endpoint;
 for(const x of I.files){const h=id(x.body);ck("file:"+x.role,h.bytes===x.bytes&&h.sha256===x.sha256&&h.computed_git_blob===x.git_blob);}
 const im=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),rows=new Map(cl.rows.map(r=>[r.module,r])),edges=[];
 for(const [m,s] of Object.entries(I.sources)){const r=rows.get(m),h=id(s);ck("source:"+m,!!r&&h.bytes===r.bytes&&h.sha256===r.sha256&&h.computed_git_blob===r.computed_git_blob);ck("imports:"+m,eq(im(s),r.imports));for(const d of im(s)){ck("closed:"+m+"->"+d,d==="Std"||typeof I.sources[d]==="string");if(I.sources[d])edges.push({from:m,to:d});}}
 ck("48Sources70Edges",Object.keys(I.sources).length===48&&rows.size===48&&cl.nodes===48&&edges.length===70&&cl.edges===70&&eq(edges,cl.project_edges));
 ck("topologicalNodes",cl.topological_modules.length===48&&new Set(cl.topological_modules).size===48&&Object.keys(I.sources).every(m=>cl.topological_modules.includes(m)));
 for(const x of edges)ck("topology:"+x.from+"->"+x.to,cl.topological_modules.indexOf(x.to)<cl.topological_modules.indexOf(x.from));
 ck("selected820f",id(I.sources["P196Research82.Source35OriginalRowIdentification"]).computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492");
 ck("selectedActual",id(src).computed_git_blob==="536afceb0c9f9c6f2551b8084b217c74e6e27f07"&&I.sources[e.module]===src);
 ck("selectedAudit",id(audit).computed_git_blob==="39f7e5d17fe5147735391a85c92286492e64a19b");
 const d=P.declaration(src,e.name),parentModule="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88SecondOldestIncomingProfile",ps=I.sources[parentModule],pd=P.declaration(ps,"original88_retained_second_oldest_actual_predecessor");
 ck("parentLiteral",id(ps).computed_git_blob==="ef1cda32bf1471e8140bc936d9fcffa5b2fdee81");
 ck("same18Caller",d.prefix.replace(e.name,"NAME")===pd.prefix.replace("original88_retained_second_oldest_actual_predecessor","NAME")&&d.arguments.length===18);
 ck("wholeFullType",e.full_header===d.header&&e.result===d.result&&eq(e.arguments,d.arguments)&&e.arity===18&&eq(e.source,id(src))&&eq(e.audit,id(audit)));
 ck("wholeAudit",e.full_example_header===d.header.replace("theorem "+e.name,"example")&&audit.includes(e.full_example_header+" :=")&&eq(im(audit),[e.module]));
 const callers=d.arguments.map(x=>x.name).join(" ");ck("fullAuditApplication",audit.includes("\n    "+callers)&&audit.includes("#print axioms "+e.qualified_name));
 ck("fullParentApplication",src.includes(parentModule+".original88_retained_second_oldest_actual_predecessor\n      "+callers));
 const ob=P.flattenRight(P.parseExpression(pd.result).root,"∧"),nb=P.flattenRight(P.parseExpression(d.result).root,"∧");
 ck("fourBlocks",ob.length===4&&nb.length===4);for(let j=0;j<3;j++)ck("literalOldBlock:"+j,ob[j].raw===nb[j].raw);

 function flat(n,out=[]){if(n.kind==="∃"){for(const g of n.binder.match(/\([^()]*\)/g)||[n.binder]){const s=g.replace(/^\(/,"").replace(/\)$/,""),at=s.indexOf(":");if(at<0)throw Error("binder");for(const name of s.slice(0,at).trim().split(/\s+/))out.push({kind:"witness",name,type:s.slice(at+1).trim()});}return flat(n.body,out);}if(n.kind==="∧"){out.push({kind:"fact",raw:n.left.raw});return flat(n.right,out);}out.push({kind:"fact",raw:n.raw});return out;}
 const old=flat(ob[3]),now=flat(nb[3]);ck("183To185",old.length===183&&now.length===185);for(let j=0;j<183;j++)ck("sameTerm:"+j,eq(old[j],now[j]));
 ck("same16Witnesses",old.filter(x=>x.kind==="witness").length===16&&now.filter(x=>x.kind==="witness").length===16);
 ck("oldAndNewTermsInventoried",eq(old,api.old_fourth_terms)&&eq(now,api.new_fourth_terms));
 ck("twoActualBitFacts",eq(now.slice(183),[{kind:"fact",raw:"a = 0"},{kind:"fact",raw:"b = 0"}]));
 const labels=old.map((x,j)=>x.kind==="witness"?x.name:"hRetained"+String(j).padStart(3,"0"));
 ck("completeSameDestruct",src.includes("obtain ⟨"+labels.join(", ")+"⟩ := hSelected"));
 ck("completeSameConstructor",src.includes("exact ⟨hPrior, hAge, hFirst, "+labels.join(", ")+", haZero, hbZero⟩"));
 ck("actualABound",old[73].raw==="a ≤ 1"&&src.includes("have haBound : a ≤ 1 := hRetained073"));
 ck("retainedLate110",old[158].raw==="110 ≤ t"&&src.includes("have hLate : 110 ≤ t := hRetained158"));
 ck("sameUWidth23",old[167].raw==="23 ≤ U"&&src.includes("have hUFour : 4 ≤ U := Nat.le_trans (by decide) hRetained167"));
 ck("actualFreeProfiles",old[172].raw==="FreeBitEarlierSevenCellProfile (columnSum u U) U a b"&&src.split("have hProfiles := hRetained172").length-1===2);
 const expectedOld={175:"Canonical (orbit 196 (t-23)) z Z",176:"Admissible Z (columnSum z Z)",177:"nextWidth (columnSum z Z) Z = U",178:"∀ j, j < U → nextColumns (columnSum z Z) Z j = columnSum u U j",179:"4 ≤ Z",180:"Z = U"};
 for(const [k,s] of Object.entries(expectedOld))ck("physicalOld:"+k,old[Number(k)].raw===s);

 const helper=api.canonical_helper_copy.body,donor=I.sources["P196.Actual196NongrowthAdjacency.ZeroGapOriginal88OldestIncomingProfile"];
 ck("literalCanonicalHelper",api.canonical_helper_copy.source==="9a4afcdee918bf435a4b7f03c88b5c27d1ff2167"&&id(donor).computed_git_blob===api.canonical_helper_copy.source&&donor.includes(helper)&&src.includes(helper)&&ps.includes(helper));
 ck("twoGenuineHelperCalls",src.split("canonical_step_pair_predecessor").length-1===3);
 ck("rTimeIdentity",src.includes("have hTimeR : (t-24)+1 = t-23 := by omega")&&src.includes("(LychrelCertificates.orbit_add 196 (t-24) 1).symm"));
 ck("sTimeIdentity",src.includes("have hTimeS : (t-25)+1 = t-24 := by omega")&&src.includes("(LychrelCertificates.orbit_add 196 (t-25) 1).symm"));
 ck("rCanonicalSameZ",src.includes("have hzStep : Canonical (step (orbit 196 (t-24))) z Z := by\n        rw [hStepR]\n        exact hRetained175"));
 ck("sCanonicalSameR",src.includes("have hrStep : Canonical (step (orbit 196 (t-25))) r R := by\n        rw [hStepS]\n        exact hrCan"));
 ck("rPositiveActual",src.includes("canonical_step_pair_predecessor (orbit 196 (t-24)) z Z\n          (DecimalDigits.orbit_positive 196 (by decide) (t-24)) hzStep"));
 ck("sPositiveActual",src.includes("canonical_step_pair_predecessor (orbit 196 (t-25)) r R\n          (DecimalDigits.orbit_positive 196 (by decide) (t-25)) hrStep"));
 ck("rFiniteJoin",src.includes("have hrJoin : ∀ j, j < Z → nextColumns (columnSum r R) R j = columnSum z Z j")&&src.includes("exact (hzr j hj).symm"));
 ck("sFiniteJoin",src.includes("have hsJoin : ∀ j, j < R → nextColumns (columnSum s S) S j = columnSum r R j")&&src.includes("exact (hrs j hj).symm"));
 ck("sWidthRoomInternallyDerived",src.includes("have hZLarge : 23 ≤ Z := by omega\n      have hRLarge : 23 ≤ R := by omega\n      have hSFour : 4 ≤ S := by")&&src.includes("have hCap : nextWidth (columnSum s S) S ≤ S+1 := by\n          unfold nextWidth\n          split <;> omega"));

 const selectedSuppliers={
 "P196.Actual196NongrowthAdjacency.ZeroGapOneSixHighThirdFourthBound":"673f66619f52acd35fedf116da3c52bd00d17335",
 "P196.Actual196NongrowthAdjacency.ZeroGapFiveSixSelectedFourthIncoming":"8e81ae330c4849c3a6623618e2087026f863fefb",
 "P196.Actual196NongrowthAdjacency.ZeroGapTwoThirteenSelectedFourthIncoming":"99c30db544ed06847957e4e47244fbfb1a8883ba",
 "P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSevenCellIncoming":"06e14a58accf6654e54a5b02b28f4517b761e0b5"};
 for(const [m,pin] of Object.entries(selectedSuppliers))ck("selectedSupplier:"+m,id(I.sources[m]).computed_git_blob===pin);
 ck("independentSupplier165",api.root_supplier_peer==="b35a08a41b5bd55c9782481345aa2594d0d3bfac");
 ck("aContradictionBranch",src.includes("by_cases ha0 : a = 0\n    · exact ha0\n    · have haOne : a = 1 := by omega"));
 const hu=src.slice(src.indexOf("      have hHeadU"),src.indexOf("      have hFourthZ")).split(/\n        · /).slice(1);
 ck("sixUHeadBranches",hu.length===6);for(let j=0;j<3;j++)ck("zeroArmContradiction:"+j,hu[j].includes("have hOldA := h"+"ABC"[j]+".1\n          omega"));
 for(let j=3;j<6;j++){const values=j===5?[5,6,18,1]:[5,6,13,11],s=hu[j];ck("uHeadOrigin:"+j,s.includes(":= h"+"ABCDEF"[j]));for(let k=0;k<4;k++)ck("uHeadProjection:"+j+":"+k,s.includes("columnSum u U "+k+" = "+values[k])&&s.includes("congrArg (fun xs : List Nat => xs.getD "+k+" 0) hCoefficients"));ck("uHeadCorrelatedBranch:"+j,s.includes(j===5?"Or.inr ⟨h2, h3⟩":"Or.inl ⟨h2, h3⟩"));}
 ck("sameZtoUApplication",src.includes("five_six_selected_fourth_nongrowing\n        (columnSum z Z) (columnSum u U) Z U\n        hRetained176 hRetained177 hRetained178 hUFour hHeadU"));
 ck("sameRtoZApplication",src.includes("two_thirteen_selected_fourth_nongrowing\n        (columnSum r R) (columnSum z Z) R Z\n        hrAdm hrWidth hrJoin hRetained179 hHeadZ"));
 for(const [row,start,end,values] of [["z","      have hHeadZ","      have hFourthR",[[2,13,6,5],[2,13,8,10]]],["r","      have hHeadR","      obtain ⟨hr0",[[1,6,13,2],[1,6,14,4]]]]){const bs=src.slice(src.indexOf(start),src.indexOf(end)).split(/\n        · /).slice(1);ck("twoCorrelatedHeads:"+row,bs.length===2);for(let j=0;j<2;j++){ck("headOrigin:"+row+j,bs[j].includes(":= h"+"AB"[j]));for(let k=0;k<4;k++)ck("headProjection:"+row+j+":"+k,bs[j].includes("columnSum "+row+" "+row.toUpperCase()+" "+k+" = "+values[j][k])&&bs[j].includes("congrArg (fun xs : List Nat => xs.getD "+k+" 0) hCoefficients"));}}
 ck("actualOutput012",src.includes("(hsJoin 0 (by omega)).trans hr0")&&src.includes("(hsJoin 1 (by omega)).trans hr1")&&src.split("(hsJoin 2 (by omega)).trans hr2").length-1===2);
 ck("sameStoRBound",src.includes("one_six_high_third_forces_fourth_at_least_seven\n        (columnSum s S) S hsAdm hSFour hsOut0 hsOut1 hsOut2"));
 ck("actualFourthContradiction",src.includes("have hsOut3 := hsJoin 3 (by omega)\n      rw [hsOut3] at hBound\n      rcases hRCases with ⟨hr2, hr3⟩ | ⟨hr2, hr3⟩ <;> omega"));
 const hb=src.slice(src.indexOf("  have hbZero"));for(const c of "ABCDE")ck("bZeroArm:"+c,hb.includes("· exact h"+c+".2.1"));ck("bOneArmContradiction",hb.includes("· have hOldA := hF.1\n      omega"));
 for(const name of ["five_six_selected_fourth_nongrowing","two_thirteen_selected_fourth_nongrowing","one_six_high_third_forces_fourth_at_least_seven"])ck("oneSupplierCall:"+name,src.split(name).length-1===1);

 const mask=P.maskComments(src).replace(/#print axioms[^\n]*/g,"");ck("noProofEscape",!/\b(?:sorry|admit|axiom|native_decide|run_tac|by_contra|unsafe)\b/.test(mask));ck("onePublicTheorem",[...mask.matchAll(/^theorem\s+/gm)].length===1);
 ck("auditInheritedNames",audit.includes("open P196.Actual196NongrowthAdjacency.ZeroGapFreeBitTenFourSevenSevenCellIncoming")&&audit.includes("open P196.Actual196NongrowthAdjacency.ZeroGapFiveLeadingSelectedTripleIncoming"));
 const inv=I.inverse,cp=inv.creation_pairs,dp=inv.correspondence_pairs,pairs=[...cp,...dp];ck("eightInversePairs",cp.length===5&&dp.length===3&&pairs.length===8&&eq(inv.counts,{whole_creations:5,correspondences:3,total_pairs:8,total_stages:8,total_positions:8}));let stageCount=0;
 for(const p of pairs){let s=p.before;ck("inverseBefore:"+p.name,eq(id(s),p.before_identity));for(const t of p.stages){ck("forwardSpan:"+p.name,s.slice(t.offset,t.offset+t.deleted.length)===t.deleted);s=s.slice(0,t.offset)+t.inserted+s.slice(t.offset+t.deleted.length);stageCount++;}ck("forwardWhole:"+p.name,s===p.after&&eq(id(s),p.after_identity));for(const t of [...p.stages].reverse()){ck("reverseSpan:"+p.name,s.slice(t.offset,t.offset+t.inserted.length)===t.inserted);s=s.slice(0,t.offset)+t.deleted+s.slice(t.offset+t.inserted.length);}ck("reverseWhole:"+p.name,s===p.before);}
 ck("eightInverseStages",stageCount===8);for(const p of cp)ck("completeCreation:"+p.name,p.before===""&&p.after===f[p.name].body&&p.path===f[p.name].path);
 ck("callerInverse",dp[0].before===pd.prefix&&dp[0].after===d.prefix);ck("termInverse",dp[1].before===ob[3].raw&&dp[1].after===nb[3].raw);ck("auditInverse",dp[2].before===d.header&&dp[2].after===e.full_example_header);
 ck("helperInverse",inv.helper_copy.body===helper&&inv.helper_copy.literal===true);

 ck("sourceOnlyBoundary",inv.old_packets_changed===false&&inv.native_executed===false&&ct.old_packets_changed===false&&ct.native_execution===null&&ct.runtime_admission===null&&ct.base===null);
 ck("scopeConsistency",eq(api.scope,ct.scope)&&api.scope.new_modules===1&&api.scope.full_endpoints===1&&api.scope.explicit_arguments===18&&api.scope.source_nodes===48&&api.scope.project_edges===70);
 const failed=checks.filter(x=>!x.passed);return{schema:"p196-original88-oldest-bits-zero-author-checks-v1",status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY",passed:checks.length-failed.length,total:checks.length,failed,scope:api.scope,checks,limitations:["Source/API/inverse and finite actual-row interface checks only; no Lean execution.","Root supplier165 is referenced without duplicate generic proof review or scalar enumeration.","The two internal predecessors are used only under the rejected a=1 branch.","No later00-case transport, native acceptance, original/provider intake, workflow or ref action."]};
}
