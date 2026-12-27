return function checkResidualThirdColumnSeven(i){
 const {U,X}=new Function(i.helper_code+"return {U,X};")();
 const checks=[], findings=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(id,ok,detail){if(!ok)throw Error(id+": "+JSON.stringify(detail));checks.push({id,pass:true,detail});}
 const out=new Function(i.builder)()(i.build_input);
 for(const [k,v]of Object.entries(out))ck("output."+k,eq(U.pin(v),i.expected_outputs[k]),U.pin(v));
 for(const [k,g]of Object.entries(i.expected_context_pins))ck("context."+k,U.pin(i.context[k]).git_blob===g,U.pin(i.context[k]));
 const peer=JSON.parse(i.context.parent_review);
 ck("peer.status",peer.status==="PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING"&&peer.passed===289&&peer.findings.length===14,{status:peer.status,passed:peer.passed,findings:peer.findings.length});
 ck("peer.currentSource",eq(peer.source_pins.actual_source,U.pin(i.build_input.parent_source)),peer.source_pins.actual_source);
 ck("peer.currentAudit",eq(peer.source_pins.actual_audit,U.pin(i.build_input.parent_audit)),peer.source_pins.actual_audit);
 const gs=X.signature(out.generic_source,"residual_third_column_seven"),ga=X.signature(out.generic_audit,"",true);
 const as=X.signature(out.actual_source,"actual196_older_third_column_seven"),aa=X.signature(out.actual_audit,"",true);
 const ps=X.signature(i.build_input.parent_source,"actual196_older_third_seventh_exclusion"),pa=X.signature(i.build_input.parent_audit,"",true);
 ck("generic.arity",U.args(gs.header,"residual_third_column_seven").length===26,U.args(gs.header,"residual_third_column_seven"));
 ck("actual.arity",U.args(as.header,"actual196_older_third_column_seven").length===24,U.args(as.header,"actual196_older_third_column_seven"));
 ck("generic.literalAudit",gs.binders===ga.binders&&gs.result===ga.result,{source_header:U.pin(gs.header),audit_header:U.pin(ga.header)});
 ck("actual.originalDomain",as.binders===ps.binders&&aa.binders===pa.binders,{source:U.pin(as.binders),audit:U.pin(aa.binders)});
 const srcParts=X.split(X.strip(as.result),"∧"),auditParts=X.split(X.strip(aa.result),"∧");
 ck("actual.wholeParent",srcParts.length===2&&X.strip(srcParts[0])===X.strip(ps.result),U.pin(ps.result));
 ck("actual.wholeParentAudit",auditParts.length===2&&X.strip(auditParts[0])===X.strip(pa.result),U.pin(pa.result));
 const applied=X.subst(i.build_input.generic_result,{x:"(columnSum x T)",w:"(columnSum w Q)",v:"(columnSum v R)",s:"(columnSum s P)",m:"(columnSum m N)",P:"T",Q:"Q"});
 const extra=" ∧\n                  (wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14] →\n                    "+applied+")";
 const oldSrcTail=X.split(X.strip(ps.result),"∧").at(-1),oldAuditTail=X.split(X.strip(pa.result),"∧").at(-1);
 ck("actual.exactTailInverse",srcParts[1].split(extra).length===2&&srcParts[1].replace(extra,"")===oldSrcTail,{added_bytes:U.pin(extra).bytes,whole_prior_tail:U.pin(oldSrcTail)});
 ck("actual.auditTailInverse",auditParts[1].split(extra).length===2&&auditParts[1].replace(extra,"")===oldAuditTail,{added_bytes:U.pin(extra).bytes,whole_prior_literal_tail:U.pin(oldAuditTail)});
 ck("actual.noNewPublicGuard",!as.binders.includes("hGroup")&&!as.binders.includes("hM11"),as.binders);
 ck("actual.sameWitnessRefinement",out.actual_source.includes("hQT, hClocks, hNT, hLT, hForbidden, hSurvives, ?_"),"All old X fields re-used before appended guarded result");
 ck("actual.parentCallOnce",(out.actual_source.match(/ActualElevenOlderThirdSeventhExclusion\.actual196_older_third_seventh_exclusion/g)||[]).length===1,"one unchanged24-argument call");
 ck("actual.genericCallOnce",(out.actual_source.match(/exact ResidualThirdColumnSeven\.residual_third_column_seven/g)||[]).length===1,"one26-argument physical application");
 const calls=["(columnSum x T) (columnSum w Q) (columnSum v R) (columnSum s P) (columnSum m N)","T Q hxAdm hwAdm hvAdmQ hsAdmQ (by omega) hQT","hXGrow hWRecord.2.2.2.1 hvZeroQ hsZeroQ","(fun i hi => hXW i (by omega)) hWV hVS hSM","hGroup hVPrefix hSPrefix hM5 hLast"];
 calls.forEach((s,n)=>ck("actual.callPorts."+n,out.actual_source.includes(s),s));
 const oldD=U.declarations(i.context.helper_source),newD=U.declarations(out.generic_source);
 for(const n of ["ng_emission","growing_emission_five","growing_emission_six"])ck("literalHelper."+n,oldD[n].text===newD[n].text,U.pin(newD[n].text));
 for(const s of ["column_equation","back_column_equation","carry_bounded","backCarry_bounded","output_bounded","folded_emission_overflow"])ck("Foundation.api."+s,i.context.foundation.includes("theorem "+s+" "),s);
 ck("Foundation.admissible",i.context.foundation.includes("0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18)"),"actual coefficient bound plus reflected symmetry");
 ck("source.noAxiomShortcut",![out.generic_source,out.actual_source,out.generic_audit,out.actual_audit].some(s=>/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s)),"No placeholders, unsafe evaluator, or unavailable bare tactic");
 ck("source.noCensusImport",out.generic_source.startsWith("import P196.Foundations.LychrelDigitSums\n")&&(out.generic_source.match(/^import /gm)||[]).length===1,"Foundation-only generic");
 const pair=X.parseLiteral(i.build_input.parent_source,"survivingPairs"),quad=X.parseLiteral(i.context.W_parent_source,"fiveQuadruples");
 const wp=[1,6,8,5,6,14],mp=[10,11,8,5,15,15],sp=[5,5,14,2,7,17],vp=[2,12,16,10,13,8];
 ck("table.quadruple",quad.filter(p=>eq(p[3],wp)).length===1&&quad.filter(p=>eq(p[3],wp)).every(p=>eq(p[0],mp)&&eq(p[1],sp)&&eq(p[2],vp)),quad.filter(p=>eq(p[3],wp)));
 ck("table.lastX",pair.filter(p=>eq(p[0],wp)).length===3&&pair.filter(p=>eq(p[0],wp)).every(p=>p[1][4]===4&&p[1][5]===9),pair.filter(p=>eq(p[0],wp)));
 ck("table.all19Retained",pair.length===19&&srcParts[1].includes("survivingPairs"),{count:pair.length,no_pair_deletion:true});
 for(const q of ["x","w","v","s"])for(const n of [6,7]){
   const L=q==="x"?"P":"Q";
   ck("index.low."+q+n,out.generic_source.includes("change 10 * carry "+q+" "+(n+1)+" ≤ "+q+" "+n+" + carry "+q+" "+n),{current:n,next:n+1});
   ck("index.back."+q+n,out.generic_source.includes("change 10 * backCarry "+q+" "+L+" "+n+" ≤ "+q+" "+n+" + backCarry "+q+" "+L+" "+(n+1)),{current:n,next:n+1});
 }
 for(const q of ["w","v","s"])for(const n of [6,7])ck("index.ng."+q+n,out.generic_source.includes("change nextColumns "+q+" Q "+n+" + 10 * (carry "+q+" "+(n+1)+" + backCarry "+q+" Q "+n+")"),{current:n,next:n+1});
 for(const s of ["hSRecord.1.2.2.1 i (by omega)","hVRecord.2.2.2.1 i (by omega)","hWRecord.2.2.1 i (by omega)","hWRecord.2.1.symm","simpa only [hPQ]","simpa only [hRQ]"])ck("actual.widthTransport."+s,out.actual_source.includes(s),s);
 ck("actual.oldProjectionMap",i.context.parent_projections.length===12,i.context.parent_projections);
 const meta=JSON.parse(out.endpoints);
 ck("metadata.arities",eq(meta.public_arguments,[26,24])&&meta.modules.every((x,n)=>x.arguments.length===[26,24][n]),meta.public_arguments);
 ck("metadata.sourceOnly",meta.status==="SOURCE_ONLY_UNCOMPILED_AUTHOR_DATA_NOT_PEER"&&meta.native===0&&meta.M6_zero_retained&&meta.no_global_group_elimination,meta.status);
 const math=new Function(i.math_program)()();
 const mathRaw=JSON.stringify(math,null,2)+"\n";
 ck("data.exactReproduction",eq(U.pin(mathRaw),i.expected_math),U.pin(mathRaw));
 ck("data.pinnedScope",eq(math.base,{m:mp,s:sp,v:vp,w:wp,xs:[[10,5,3,11,4,9],[10,5,12,2,4,9],[10,5,12,11,4,9]]}),math.base);
 ck("data.initialCuts",eq(math.initial.edges.map(x=>[x.low[6],x.back[6]]),[[1,1],[0,0],[1,0]]),math.initial.edges.map(x=>[x.low[6],x.back[6]]));
 ck("data.counts",math.column6.rows.length===40&&math.column7.rows.length===688,{six:40,seven:688});
 const six=math.column6.rows,seven=math.column7.rows;
 const val=(arr,k)=>[...new Set(arr.map(x=>x[k]))].sort((a,b)=>a-b);
 ck("data.X6Set",eq(val(six,"X6"),[9,11,12,13,14]),val(six,"X6"));
 ck("data.W6Set",eq(val(six,"W6"),[1,2,3,4,9]),val(six,"W6"));
 ck("data.omittedOneRetained",six.some(a=>a.W6===1&&a.M6===0&&a.X6===11),six.find(a=>a.W6===1));
 ck("data.localNinePresentBefore7",six.some(a=>a.M6===9),six.filter(a=>a.M6===9));
 ck("data.localNineAbsentAfter7",seven.every(a=>a.six.M6!==9),{none_after_column7:true});
 const extending=new Set(seven.map(a=>JSON.stringify(a.six)));
 ck("data.extendingCount",extending.size===34,extending.size);
 for(let n=0;n<seven.length;n++){
   const z=seven[n],a=z.six;
   let ok=z.W7===(z.X7+a.low7.X)%10+(a.X6+a.back7.X)%10;
   for(const [q,t]of [["W","V"],["V","S"],["S","M"]]){
     ok=ok&&z[t+"7"]===(z[q+"7"]+a.low7[q])%10+(z[q+"7"]+z.back8[q])%10;
     ok=ok&&Math.floor((z[q+"7"]+z.back8[q])/10)===a.back7[q];
     ok=ok&&z.low8[q]===Math.floor((z[q+"7"]+a.low7[q])/10);
   }
   ok=ok&&Math.floor((z.X7+z.back8.X)/10)===a.back7.X&&z.low8.X===Math.floor((z.X7+a.low7.X)/10);
   ok=ok&&[z.X7,z.W7,z.V7,z.S7,z.M7].every(x=>0<=x&&x<=18)&&a.M6!==9;
   if(a.M6===0)ok=ok&&a.X6===11&&a.W6===1&&a.V6===4&&a.S6===9&&z.W7===9&&z.V7===9&&z.S7===9&&z.M7===0&&z.X7===7+9*a.back7.X&&z.low8.X===a.back7.X&&eq([z.low8.W,z.low8.V,z.low8.S],[0,0,1])&&eq([z.back8.W,z.back8.V,z.back8.S],[1,1,1]);
   if(a.X6===14)ok=ok&&a.M6===18&&z.X7===9&&z.W7===4&&a.back7.X===0&&z.back8.X===0&&eq([z.low8.X,z.low8.W,z.low8.V,z.low8.S],[1,0,0,1])&&z.V7===8+z.back8.W&&z.S7===16+2*z.back8.W+z.back8.V&&z.M7===13+4*z.back8.W+2*z.back8.V+z.back8.S&&z.back8.W+z.back8.V<=1&&13<=z.M7&&z.M7<=18;
   ck("data.column7."+n,ok,{six_index:six.findIndex(a0=>eq(a0,a)),X7:z.X7,back8:z.back8});
 }
 ck("data.zeroNotVacuous",seven.filter(a=>a.six.M6===0).length===4,{count:4});
 ck("data.fourteenNotVacuous",seven.filter(a=>a.six.X6===14).length===6,{count:6});
 findings.push(...[
 "Generic full26 is Foundation-only; actual full24 has no added public premise.",
 "Entire current group2 parent source type and expanded imported type retained by exact inverses.",
 "All SAME J/K/M/S/V/W/X records, both F5 alternatives, and free global M-back6 retained.",
 "Only the existing M1=11/W-prefix14 group receives the new guarded result.",
 "The three old emission helper bodies are byte-exact copies; no duplicate scalar census.",
 "Known column5 equations force all initial cut6 pairs without external cut assumptions.",
 "W6=1/X6=11/M6=0 is retained; the preliminary four-value W6 set was incomplete.",
 "M6=9 yields the exact column7 upper/lower contradiction W7≤2 and W7≥3.",
 "M6=0 gives the conditional repeated-nine/next-zero frame; no whole-word realization is claimed.",
 "X6=14 gives the full bounded next frame and M6=18; all low/back correlations are actual.",
 "All literal numeral carry indices receive explicit change normalization before omega.",
 "Supplemental40/688-state DATA is local and is not consumed by the Lean source.",
 "The actual wrapper reuses canonical admissibility and exact existing width/pointwise transports.",
 "No canonical witness is reselected; all old fields are reconstructed from the same obtained witnesses.",
 "Full26 and full24 audits contain complete literal intended types and exact theorem applications.",
 "The unrelated L18 center and growing-parity obligations are neither assumed nor duplicated.",
 "Parent independent289+14 is bound verbatim; its pending native status is not promoted.",
 "This is author source/data evidence only; no peer/kernel/native/admission claim."
 ]);
 return{schema:"p196-residual-third-column7-author-report-v1",status:"PASS_AUTHOR_SOURCE_DATA_NATIVE_PENDING",passed:checks.length,findings,checks,source_pins:Object.fromEntries(Object.entries(out).map(([k,v])=>[k,U.pin(v)])),full_contracts:{generic:gs.header,generic_audit:ga.header,actual:as.header,actual_audit:aa.header},math_pin:U.pin(mathRaw),math_counts:{column6:six.length,column7:seven.length,extending_column6:extending.size,zero_cases:4,fourteen_cases:6},reused_parent:{report:U.pin(i.context.parent_review),passed:289,findings:14},qualification:{author_only:true,source_only:true,independent_peer:false,native:0,host:0,provider_original:0,ref:0,admission:false,fixed15_unchanged:true,no_global_group_elimination:true}};
};