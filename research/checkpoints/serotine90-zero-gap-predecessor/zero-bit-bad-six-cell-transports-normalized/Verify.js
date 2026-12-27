function verifyZeroBitBadProfileTransports(I){
 const U=Function(I.utility_factory)(),P=Function(I.parser+"\nreturn {declaration,maskComments};")(),checks=[],id=s=>U.rawIdentity(U.utf8Encode(s)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(name,condition){checks.push({name,passed:!!condition});}
 const f=Object.fromEntries(I.files.map(x=>[x.role,x])),api=JSON.parse(f.api.body),cl=JSON.parse(f.closure.body),ct=JSON.parse(f.contract.body),im=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
 for(const x of I.files){const h=id(x.body);ck("file:"+x.role,h.bytes===x.bytes&&h.sha256===x.sha256&&h.computed_git_blob===x.git_blob);}
 const rows=new Map(cl.rows.map(r=>[r.module,r])),edges=[];
 for(const [m,s] of Object.entries(I.sources)){const r=rows.get(m),h=id(s);ck("source:"+m,!!r&&h.bytes===r.bytes&&h.sha256===r.sha256&&h.computed_git_blob===r.computed_git_blob);ck("imports:"+m,eq(im(s),r.imports));for(const d of im(s)){ck("closed:"+m+"->"+d,d==="Std"||typeof I.sources[d]==="string");if(I.sources[d])edges.push({from:m,to:d});}}
 ck("sixSourcesSixEdges",Object.keys(I.sources).length===6&&rows.size===6&&cl.nodes===6&&edges.length===6&&cl.edges===6&&eq(edges,cl.project_edges));
 ck("wholeTopology",cl.topological_modules.length===6&&new Set(cl.topological_modules).size===6&&Object.keys(I.sources).every(m=>cl.topological_modules.includes(m)));
 for(const x of edges)ck("topological:"+x.from+"->"+x.to,cl.topological_modules.indexOf(x.to)<cl.topological_modules.indexOf(x.from));

 const pins={first_source:"885a898e14b1b7fcb0216c70e3da2270712c9441",first_audit:"ca1ecaa46d6d060ce5df688f0ce76f1740fce97a",second_source:"b3dc800b43479836f22c9e1a799883470613d0b1",second_audit:"27a78e218a666aaa4998285c69a3cebdf6a6e822"};
 for(const [role,pin] of Object.entries(pins))ck("selected:"+role,id(f[role].body).computed_git_blob===pin);
 let arities=0;
 for(const e of api.endpoints){const s=f[e.role+"_source"].body,a=f[e.role+"_audit"].body,d=P.declaration(s,e.name);arities+=d.arguments.length;
 ck("wholeType:"+e.role,d.header===e.full_header&&d.result===e.result&&eq(d.arguments,e.arguments)&&e.arity===9&&d.arguments.length===9);
 ck("exactCallerNames:"+e.role,eq(d.arguments.map(x=>x.name),["u","t","U","T","hu","hWidth","hEdge","hT","hHead"]));
 ck("finiteCaller:"+e.role,d.arguments[7].type==="6 ≤ T"&&d.arguments[6].type==="∀ i, i < T → nextColumns u U i = t i");
 ck("auditHeader:"+e.role,e.full_example_header===d.header.replace("theorem "+e.name,"example")&&a.includes(e.full_example_header+" :="));
 ck("auditApplication:"+e.role,a.includes(e.name+" u t U T hu hWidth hEdge hT hHead")&&a.includes("#print axioms "+e.qualified_name)&&eq(im(a),[e.module]));
 ck("apiIdentities:"+e.role,eq(id(s),e.source)&&eq(id(a),e.audit)&&I.sources[e.module]===s);
 const mask=P.maskComments(s).replace(/#print axioms[^\n]*/g,"");ck("ordinaryProof:"+e.role,!/\b(?:sorry|admit|axiom|native_decide|run_tac|by_contra|unsafe)\b/.test(mask));ck("onePublic:"+e.role,[...mask.matchAll(/^theorem\s+/gm)].length===1);
 }
 ck("fullTwoNine",arities===18&&api.scope.new_modules===2&&api.scope.actual_compositions===0);

 const first=f.first_source.body,second=f.second_source.body,aba=I.sources["P196.Actual196NongrowthAdjacency.ZeroGapFiveLeadingSelectedTripleIncoming"],clock=I.clock_donor;
 ck("publicAba7Exact",id(aba).computed_git_blob==="aba7fafec1e6aa64aa35cb1242b0c9f38fea5ade");
 ck("clockDonorExact",id(clock).computed_git_blob==="5207a3b59edc247497c92b80195729de356335ed"&&eq(id(clock),api.clock_public_boundary.source));
 ck("clockNotImported",cl.provenance_only_donor.is_project_import===false&&eq(im(second),["P196.Foundations.LychrelDigitSums"]));
 for(const name of ["all_clock_eleven_eighteen_impossible","two_incoming_two_eleven_clock"])ck("clockPublicBoundary:"+name,api.clock_public_boundary.public_headers.includes(P.declaration(clock,name).header));
 const oldClock=P.declaration(clock,"two_incoming_two_eleven_clock");ck("twoEdgePublicObligation",oldClock.arguments.length===11&&oldClock.header.includes("(hv : Admissible V v) (hq : Admissible Q q)")&&oldClock.header.includes("(hvq : ∀ i, i < Q → nextColumns v V i = q i)"));
 let copyCount=0;ck("sixLiteralHelpers",api.literal_helper_copies.length===6);
 for(const x of api.literal_helper_copies){const donor=x.source==="5207a3b59edc247497c92b80195729de356335ed"?clock:aba;ck("literalDonor:"+x.name,donor.slice(x.donor_offset,x.donor_offset+x.body.length)===x.body&&eq(id(x.body),x.identity));for(const r of x.target_roles){copyCount++;ck("literalTarget:"+r+":"+x.name,f[r+"_source"].body.slice(x.target_offsets[r],x.target_offsets[r]+x.body.length)===x.body);}}
 ck("sevenLiteralCopies",copyCount===7);
 ck("firstPublicApplication",first.includes("five_leading_selected_triples_nongrowing\n    u t U T hu hWidth hEdge (by omega) ⟨h0, Or.inl ⟨h1,h2⟩⟩"));
 ck("firstSameTripleSelection",first.includes("· exact hA.2.2")&&first.includes("· have hx := hB.1\n      omega")&&first.includes("· have hx := hC.1\n      omega"));
 ck("firstSameActualPorts",first.includes("congrArg (fun xs : List Nat => xs.getD 3 0) hLowPorts")&&first.includes("congrArg (fun xs : List Nat => xs.getD 3 0) hHighPorts"));
 ck("firstFullListAppend",first.includes("xs ++ [u 3,u 4,u 5]")&&first.includes("xs ++ [carry u 4,carry u 5,carry u 6]")&&first.includes("xs ++ [carry u (U-4),carry u (U-5),carry u (U-6)]"));
 ck("secondPreGrowthRoom",second.includes("have hUFive : 5 ≤ U := by")&&second.includes("have hCap : nextWidth u U ≤ U+1 := by"));
 ck("secondLiteralGrowingHeadUse",second.includes("obtain ⟨hu0,hu1⟩ := growing_two_eleven_head\n        u U hu (by omega) hG hOut0 hOut1"));
 ck("secondActualDelayedThird",second.includes("growing_successor_emission u U 1 hu (by omega) hG")&&second.includes("(u 2 + carry u 2) % 10 + (u 1 + carry u (U-2)) % 10 at hEmit2")&&second.includes("rw [hOut2,hu1] at hEmit2\n      omega"));
 ck("secondActualHighBound",second.includes("have bH2 := carry_bounded u U hu.2.2.1 (U-2) (Nat.sub_le U 2)"));
 ck("secondWidthNormalization",second.includes("have hUT : U = T := by simpa only [nextWidth,if_pos hNG] using hWidth"));
 ck("secondLiteralNongrowingHeadUse",second.includes("nongrowing_two_eleven_head u U hu (by omega) hNG hOut0 hOut1"));

 const expected=[
 {target:[5,2,3,12,9,8],coefficients:[2,11,1,6,4,14],low:[0,0,1,0,0,0,1],high:[0,1,0,0,0,1,0]},
 {target:[2,11,1,6,4,14],coefficients:[1,5,10,12,11,16],low:[0,0,0,1,1,1,1],high:[0,0,1,1,1,1,1]}];
 for(let r=0;r<2;r++){const e=api.endpoints[r],s=f[e.role+"_source"].body,x=expected[r];
 for(const k of ["target","coefficients","low","high"])ck("fixedProfile:"+e.role+":"+k,eq(e[k],x[k]));
 ck("fullTargetLiteral:"+e.role,e.full_header.includes("[t 0,t 1,t 2,t 3,t 4,t 5] = ["+e.target.join(",")+"]"));
 for(const k of ["coefficients","low","high"])ck("fullResultLiteral:"+e.role+":"+k,e.result.includes("["+e[k].join(",")+"]"));
 ck("actualBounds:"+e.role,e.coefficients.every(n=>n>=0&&n<=18)&&e.coefficients[0]>0&&e.low.every(n=>n===0||n===1)&&e.high.every(n=>n===0||n===1));
 ck("sixWidthReturn:"+e.role,e.result.startsWith("6 ≤ U ∧ U = T ∧ carry u U = 0 ∧")&&s.includes("have hUSix : 6 ≤ U := by omega"));
 for(let j=0;j<6;j++){ck("headProjection:"+e.role+":"+j,s.includes("have h"+j+" : t "+j+" = "+e.target[j])&&s.includes("congrArg (fun xs : List Nat => xs.getD "+j+" 0) hHead"));const c=e.coefficients[j],l=e.low[j],ln=e.low[j+1],h=e.high[j],hn=e.high[j+1],y=e.target[j];ck("fixedLow:"+e.role+":"+j,Math.floor((c+l)/10)===ln);ck("fixedHigh:"+e.role+":"+j,Math.floor((c+hn)/10)===h);ck("fixedEmission:"+e.role+":"+j,(c+l)%10+(c+hn)%10===y&&y+10*(ln+h)===2*c+l+hn);}
 for(let j=r===0?3:2;j<6;j++){const n=j+1;ck("newCellBound:"+e.role+":"+j,s.includes("have b"+j+" := hu.2.2.1 "+j+" (by omega)")&&s.includes("carry_bounded u U hu.2.2.1 "+n+" (by omega)")&&s.includes("carry_bounded u U hu.2.2.1 (U-"+n+") (Nat.sub_le U "+n+")"));ck("newCellPhysical:"+e.role+":"+j,s.includes("same_nongrowing_cell_balance u U "+j+" hu (by omega) hNG")&&s.includes("rw [hL"+j+"] at hLow"+n+" hEmit"+j)&&s.includes("rw [hH"+j+"] at hHigh"+j+" hEmit"+j));ck("newCellExact:"+e.role+":"+j,s.includes("have hCell"+j+" : u "+j+" = "+e.coefficients[j]+" ∧ carry u "+n+" = "+e.low[n]+" ∧\n      carry u (U-"+n+") = "+e.high[n]+" := by omega"));}
 ck("completeReturn:"+e.role,s.includes("refine ⟨hUSix,hUT,hNG,?_,?_,?_⟩"));
 }

 const inv=I.inverse,hist=inv.historical_creation,pairs=[...hist.creation_pairs,...hist.correspondence_pairs,...inv.successor_pairs];
 ck("complete16Pairs",hist.creation_pairs.length===7&&hist.correspondence_pairs.length===2&&inv.successor_pairs.length===7&&pairs.length===16);
 let stageCount=0;for(const p of pairs){let s=p.before;ck("inverseBefore:"+p.name+":"+p.before.length,eq(id(s),p.before_identity));for(const t of p.stages){ck("forwardSpan:"+p.name+":"+t.offset,s.slice(t.offset,t.offset+t.deleted.length)===t.deleted);s=s.slice(0,t.offset)+t.inserted+s.slice(t.offset+t.deleted.length);stageCount++;}ck("forwardWhole:"+p.name+":"+p.before.length,s===p.after&&eq(id(s),p.after_identity));for(const t of [...p.stages].reverse()){ck("reverseSpan:"+p.name+":"+t.offset,s.slice(t.offset,t.offset+t.inserted.length)===t.inserted);s=s.slice(0,t.offset)+t.deleted+s.slice(t.offset+t.inserted.length);}ck("reverseWhole:"+p.name+":"+p.before.length,s===p.before);}
 ck("eighteenInverseStages",stageCount===18);const oldFiles=Object.fromEntries(hist.creation_pairs.map(x=>[x.name,x.after]));
 for(const p of inv.successor_pairs)ck("wholeSuccessor:"+p.name,p.before===oldFiles[p.name]&&p.after===f[p.name].body&&p.path===f[p.name].path);
 let inserted=0,commands=0;
 for(const role of ["first","second"]){const p=inv.successor_pairs.find(x=>x.name===role+"_source"),start=role==="first"?3:2;ck("sourceSpanCount:"+role,p.stages.length===6-start);
 for(let k=0;k<p.stages.length;k++){const j=start+k,n=j+1,t=p.stages[k];inserted++;commands+=(t.inserted.match(/^  change /gm)||[]).length;
 const exact="  change carry u "+n+" = (u "+j+" + carry u "+j+") / 10 at hLow"+n+"\n"+
 "  change carry u (U-"+j+") = (u "+j+" + carry u (U-"+n+")) / 10 at hHigh"+j+"\n"+
 "  change nextColumns u U "+j+" + 10 * (carry u "+n+" + carry u (U-"+j+")) =\n"+
 "    2 * u "+j+" + carry u "+j+" + carry u (U-"+n+") at hEmit"+j+"\n";
 ck("onlyDefinitionalNormalization:"+role+j,t.deleted===""&&t.inserted===exact);}
 const e=api.endpoints.find(x=>x.role===role);ck("publicTypeUnchanged:"+role,P.declaration(p.before,e.name).header===P.declaration(p.after,e.name).header);}
 ck("sevenSpans21Changes",inserted===7&&commands===21);

 const oldApi=JSON.parse(oldFiles.api),oldClosure=JSON.parse(oldFiles.closure);
 for(const e of oldApi.endpoints)e.source=id(f[e.role+"_source"].body);
 ck("apiOnlyTwoSourceIdentities",eq(oldApi,api));
 for(const e of api.endpoints){const row=oldClosure.rows.find(x=>x.module===e.module);Object.assign(row,id(f[e.role+"_source"].body));}
 ck("closureOnlyTwoSourceIdentities",eq(oldClosure,cl));
 for(const role of ["first_audit","second_audit","contract"]){const p=inv.successor_pairs.find(x=>x.name===role);ck("literalUnchanged:"+role,p.before===p.after&&p.stages.length===0);}
 for(let j=0;j<2;j++)ck("historicalFullHeaderStillSelected:"+j,hist.correspondence_pairs[j].before===api.endpoints[j].full_header&&hist.correspondence_pairs[j].after===api.endpoints[j].full_example_header);
 ck("helperJournal",eq(hist.literal_helper_copies,api.literal_helper_copies));
 ck("honestNormalizationFinding",inv.finding.observed_compiler_failure===false&&inv.source_math_headers_and_audits_changed===false&&inv.native_executed===false);
 ck("sourceOnlyBoundary",ct.old_packets_changed===false&&ct.native_execution===null&&ct.runtime_admission===null&&ct.base===null&&cl.native_admission===null);
 ck("scopeAgreement",eq(ct.scope,api.scope)&&api.scope.explicit_arguments===18&&api.scope.actual_compositions===0);
 const failed=checks.filter(x=>!x.passed);return{schema:"p196-zero-bit-bad-six-profile-normalized-author-checks-v1",status:failed.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY",passed:checks.length-failed.length,total:checks.length,failed,scope:api.scope,checks,limitations:["Saved source/API, declaration-copy, fixed-profile and full inverse checks only; no Lean execution.","The seven normalization spans address a source-review risk, not an observed compiler failure.","The12 supplied cells are not a new scalar census or full-row realization.","No actual196 attachment, provider/original intake, accepted-proof replay, workflow or ref action."]};
}
