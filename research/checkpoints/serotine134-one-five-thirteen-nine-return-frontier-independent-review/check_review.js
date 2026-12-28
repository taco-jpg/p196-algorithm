
function checkTask42CurrentReview(I,B,H){
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const J=n=>JSON.parse(B[n]),can=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(can).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+can(x[k])).join(",")+"}",eq=(a,b)=>can(a)===can(b);
 const source=B.source,audit=B.audit,old=B.old_source,A=J("api"),OA=J("old_api"),frames=J("frames").frames,donors=J("donor_compatibility").declarations;
 function declarations(s){const m=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_']+)/gm)],out=[];for(let n=0;n<m.length;n++){let end=n+1<m.length?m[n+1].index:s.indexOf("\nend ",m[n].index);if(end<0)end=s.length;const body=s.slice(m[n].index,end).replace(/\n\/--[\s\S]*$/,"").trimEnd();let e=body.indexOf(":= by");if(e<0)e=body.indexOf(":=");out.push({name:m[n][3],private:!!m[n][1],kind:m[n][2],body,header:body.slice(0,e),raw:body.slice(m[n][0].length,e),proof:body.slice(e)});}return out;}
 const ds=declarations(source),os=declarations(old),by=Object.fromEntries(ds.map(x=>[x.name,x])),oby=Object.fromEntries(os.map(x=>[x.name,x]));
 ck("source/currentPin",eq(H(source),I.source_pin));ck("source/originalPin",eq(H(old),I.original_source_pin));
 ck("audit/originalPin",eq(H(audit),I.audit_pin));ck("audit/currentCopyLiteral",B.audit_copy===audit);
 ck("source/exact50Declarations",ds.length===50&&os.length===50);ck("source/exactEightPublic",ds.filter(x=>!x.private).length===8);
 ck("source/wholeOrderLiteral",eq(ds.map(x=>x.name),os.map(x=>x.name)));
 for(const d of ds)ck("declaration/header/"+d.name,d.header===oby[d.name].header);
 ck("declaration/exact42LiteralBodies",ds.filter(d=>d.body===oby[d.name].body).length===42);
 ck("declaration/exactChangedBodies",eq(ds.filter(d=>d.body!==oby[d.name].body).map(d=>d.name),["five_two_forces_nongrowing","two_eleven_small_third_forces_nongrowing","ten_four_eighteen_forces_nongrowing","incoming_ten_four_thirteen_eighteen_prefix","ten_four_nine_zero_forces_nongrowing","incoming_five_two_nine_zero_profile","one_five_thirteen_nine_width_eight","actual196_one_five_thirteen_nine_incoming"]));
 ck("declaration/sevenPublicProofsLiteral",ds.filter(d=>!d.private&&d.proof===oby[d.name].proof).length===7);
 ck("compatibility/exact12Frames",frames.length===12&&frames.filter(f=>f.kind==="explicit_decidable_cases").length===11);
 let forward=old;
 for(let n=0;n<frames.length;n++){
  const f=frames[n];ck("frame/"+n+"/oldOffset",old.slice(f.offset_utf16,f.offset_utf16+f.before.length)===f.before);ck("frame/"+n+"/newOffset",source.slice(f.current_offset_utf16,f.current_offset_utf16+f.after.length)===f.after);
  ck("frame/"+n+"/uniqueBefore",forward.split(f.before).length-1===1);forward=forward.replace(f.before,f.after);
  if(f.kind==="explicit_decidable_cases"){
   const before=f.before.split("\n"),after=f.after.split("\n"),indent=/^\s*/.exec(before[0])[0];
   ck("frame/"+n+"/sameProposition",after[0]===indent+"by_cases "+f.binder+" : "+f.proposition);
   ck("frame/"+n+"/positiveAndFalseElim",after[1]===indent+"· exact "+f.binder&&after[2]===indent+"· apply False.elim");
   ck("frame/"+n+"/wholeNegativeBody",after.slice(3).map(l=>l?l.slice(2):"").join("\n")===before.slice(1).join("\n"));
  }else ck("frame/"+n+"/onlyRedundantDecide",f.before.replace("    decide\n","")===f.after&&f.after==="    rw [hp39,hl3,hb1]\n");
 }
 ck("repair/wholeForward",forward===source);let reverse=source;for(const f of [...frames].reverse()){ck("repair/uniqueInverse/"+f.old_line,reverse.split(f.after).length-1===1);reverse=reverse.replace(f.after,f.before);}
 ck("repair/wholeInverse",reverse===old);ck("repair/exact812Bytes",H(source).bytes-H(old).bytes===812);
 ck("repair/noByContra",!/\bby_contra\b/.test(source)&&old.match(/\bby_contra\b/g).length===11);ck("repair/noStandaloneDecide",!/^\s+decide\s*$/m.test(source));
 ck("source/noProofEscape",!/^\s*(?:axiom|constant|unsafe|opaque)\b/m.test(source)&&!/\b(?:sorry|admit|native_decide)\b/.test(source));
 ck("source/exactImports",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier"]));
 ck("source/literalOptions",eq([...source.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...old.matchAll(/^set_option .+$/gm)].map(x=>x[0])));

 ck("api/numericEight",A.explicit_imported_types===8&&typeof A.explicit_imported_types==="number"&&A.full_type_count===8&&A.full_endpoint_count===8);
 const pub=ds.filter(d=>!d.private),eps=pub.map(d=>I.module+"."+d.name),examples=[...audit.matchAll(/^example\b/gm)],expectedRaw=[198,212,181,197,222,223,1073,3981],expectedArgs=[7,8,7,8,9,9,9,9];
 ck("api/exactEightAuditExamples",examples.length===8);
 for(let n=0;n<pub.length;n++){
  const d=pub[n],ep=eps[n],start=examples[n].index+7,end=audit.indexOf(":= by",start),raw=audit.slice(start,end),header=d.raw.slice(0,d.raw.indexOf(":\n")),args=[...header.matchAll(/\(([A-Za-z0-9_ ]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
  const proof=audit.slice(end+5,n+1<examples.length?examples[n+1].index:audit.indexOf("#print axioms",end)).trim().replace(/\s+/g," ");
  ck("api/"+d.name+"/rawType",d.raw===raw&&H(raw).bytes===expectedRaw[n]);
  ck("api/"+d.name+"/allFourMaps",A.raw_public_types[ep]===d.raw&&A.raw_expanded_types[ep]===raw&&A.full_public_types[ep]===d.raw.trim()&&A.full_expanded_types[ep]===raw.trim());
  ck("api/"+d.name+"/oldFourMaps",["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"].every(k=>A[k][ep]===OA[k][ep]));
  ck("api/"+d.name+"/callerOrder",eq(args,A.argument_order[ep])&&A.explicit_argument_counts[ep]===expectedArgs[n]&&args.length===expectedArgs[n]);
  ck("api/"+d.name+"/wholeAuditProof",proof==="exact "+ep+" "+args.join(" "));
 }
 for(const body of [source,audit])ck("api/prints/"+(body===source?"source":"audit"),eq([...body.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),eps));
 ck("donors/exact28",donors.length===28&&donors.filter(x=>x.literal_current).length===25);
 for(const d of donors){
  ck("donor/"+d.name+"/oldBody",eq(H(oby[d.name].body+"\n\n"),d.original_body));
  ck("donor/"+d.name+"/currentBody",eq(H(by[d.name].body+"\n\n"),d.current_body));
  ck("donor/"+d.name+"/literalQualification",(by[d.name].body===oby[d.name].body)===d.literal_current);
  const role=I.donor_roles[d.original_donor.commit];ck("donor/"+d.name+"/wholeOrigin",!!role&&H(B[role]).git_blob===d.original_donor_source.git_blob&&B[role].includes(oby[d.name].body));
 }
 const supplier=declarations(B.supplier_task26).find(d=>d.name==="actual196_five_two_nine_return_frontier"),composition=A.full_history_composition;
 ck("composition/fullSupplierType",supplier.raw===composition.supplier_raw_type&&H(supplier.raw).bytes===1906);
 const conclusion=supplier.raw.slice(supplier.raw.indexOf(":\n")+2).trim(),map={k:"((k-1)-1)",W:"(W-1)",v:"0",d:"q",p:"r",s:"s",q:"z"},shifted=conclusion.replace(/\b(k|W|v|d|p|s|q)\b/g,x=>map[x]);
 ck("composition/captureAvoidingFullConclusion",conclusion===composition.supplier_full_conclusion&&shifted===composition.supplier_shifted_full_conclusion);
 const parent=by.actual196_one_five_thirteen_nine_incoming.raw,child=by.actual196_one_five_thirteen_nine_return_frontier.raw;
 ck("composition/fullParentPrefix",child===parent.slice(0,-composition.parent_trailing_separator.length)+composition.appended_text);
 ck("composition/entireSupplierInsideChild",child.includes(shifted)&&child.endsWith(" ∧ s = 1) "));
 ck("composition/exactTypeGrowth",H(parent).bytes===1073&&H(child).bytes===3981&&H(child).bytes-H(parent).bytes===2908);
 const proof=by.actual196_one_five_thirteen_nine_return_frontier.proof;
 const flow=["actual196_one_five_thirteen_nine_incoming k W d hcanon hW h0 h1 h2 h3","actual_positive_clock (k-1) (W-1) p hcanP","actual_predecessor (k-1) (W-1) p hkP hcanP","incoming_ten_four_eighteen_nine_profile (columnSum q J) J 0 haQ hJ","have hJW : J = W-1 := by simpa only [nextWidth,if_pos hngQ] using hnextQ","FiveTwoNineReturnFrontier.actual196_five_two_nine_return_frontier","((k-1)-1) (W-1) 0 q hcanQ","rcases hcases with hregular | hwrapped","have hzero_one := hwrapped.2.1","hpreR,hlowR,hhighR,hcases,hs1"];
 for(let n=0;n<flow.length;n++)ck("composition/completeFlow/"+n,proof.includes(flow[n]));

 const incoming=by.actual196_one_five_thirteen_nine_incoming.body;
 const incomingFlow=["one_five_thirteen_nine_width_eight (columnSum d W) W haD hW h1 h2 h3","actual_predecessor k W d hk hcanon hW","have hplus : L+1 = W","have hLW : L = W-1","one_five_thirteen_nine_fourth_scalar (q 3) b c t hx3 hbb hcb htb hcb' hback3 he3","actual196_ten_thirteen_eighteen_impossible (k-1) (W-1) p hcanP","actual196_ten_four_nine_zero_impossible (k-1) (W-1) p hcanP","actual196_ten_four_eighteen_zero_impossible (k-1) (W-1) p hcanP","have ht1 : t = 1 := by omega","have hWeq : W = 8","have hcentral := ha.2.2.2.2 3","change q 3 % 2 = 0 at hcentral","hW9,hk,by omega,p,hcanP,ha,hg,hnext,hjoin","[0,1,0,1,1]","[1,0,1,1,1]"];
 for(let n=0;n<incomingFlow.length;n++)ck("incoming/fullSameRowFlow/"+n,incoming.includes(incomingFlow[n]));
 const cap=by.admissible_one_five_ten_fourth_le_sixteen.body;
 ck("cap16/physicalStatement",cap.includes("nextColumns p L 3 ≤ 16")&&cap.includes("(6+9*b+c)%10 ≤ 7")&&cap.includes("Nat.mod_lt (p 3+carry p 3)"));
 for(const name of ["actual196_ten_four_nine_zero_impossible","actual196_ten_four_eighteen_zero_impossible"]){
  const body=by[name].body;
  for(const s of ["actual_predecessor k W d hk hcanon hW","actual_predecessor (k-1) W p hkP hcanP hW","actual_predecessor ((k-1)-1) W q hkQ hcanQ hW","have hLW : L = W","have hJW : J = W"])ck("actualChain/"+name+"/"+s,body.includes(s));
 }
 ck("nineZero/sameTerminalClock",by.actual196_ten_four_nine_zero_impossible.body.includes("(((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr.2.2.1"));
 ck("eighteenZero/physicalContradictionOnActualPredecessor",by.actual196_ten_four_eighteen_zero_impossible.body.includes("no_admissible_into_two_eleven_four_zero (columnSum r M) M haR hM"));
 ck("eighteenZero/wrapRetainedBeforeCut",by.incoming_five_two_nine_zero_profile.body.includes("4+5*s")&&by.incoming_five_two_nine_zero_profile.body.includes("ng_one_zero_zero_impossible"));
 ck("width/reflectionAndCentralParity",["W = 5 ∨ W = 6 ∨ W = 7","ha.2.2.2.1 1","ha.2.2.2.1 2","ha.2.2.2.2 3"].every(s=>by.one_five_thirteen_nine_width_eight.body.includes(s)));
 const dep=J("review_task26");
 ck("dependency/task26GenuineStatus",dep.status==="SOURCE_API_PASS_NATIVE_PENDING"&&dep.checks_failed===0&&dep.native_acceptance===false);
 ck("dependency/task26ExactSource",dep.source_origin_commit===I.dependency_preflight_obligations.task26_source&&["bytes","sha256","git_blob"].every(k=>dep.source[k]===H(B.supplier_task26)[k]));
 ck("dependency/task26FullRawType",Object.values(dep.raw_public_types).includes(supplier.raw));
 const task26lines=B.supplier_task26.split("\n").flatMap((s,n)=>/\bby_contra\b/.test(s)?[n+1]:[]);
 ck("dependency/task26PendingTwoSites",eq(task26lines,[156,181])&&eq(task26lines,I.dependency_preflight_obligations.task26_by_contra_lines)&&I.dependency_preflight_obligations.qualified_native_pending===true);
 ck("foundation/exactRequiredAPIs",["representation_next","canonical_exists","numeric196_width_bounds","decimalLength_of_canonical","carry_bounded"].every(n=>B.foundation.includes(n)));
 ck("prefix/exactOuterLowerBound",B.prefix_obstruction.includes("theorem no_overflow_outer_ge_two"));
 ck("history/priorReviewIncomplete",J("progress").status==="INCOMPLETE_BLOCKED_SOURCE_REVIEW");
 const binding=J("actual_binding"),m=I.actual_metadata;
 ck("identity/bindingActualSource",binding.core===I.reviewed_commit&&binding.tree===I.source_tree);
 ck("identity/actualSourceMetadata",m.core.sha===I.reviewed_commit&&m.core.tree.sha===I.source_tree);
 ck("identity/docsSoleSourceParent",m.docs.parents.length===1&&m.docs.parents[0].sha===I.reviewed_commit);
 ck("identity/finalSoleDocsParent",m.final.sha===I.author_final&&m.final.parents.length===1&&m.final.parents[0].sha===m.docs.sha);
 for(const [n,pin] of [["OneFiveThirteenNineReturnFrontier.lean.txt",I.source_pin],["ImportedAudit.lean.txt",I.audit_pin]]){const row=m.pair.find(r=>r.name===n);ck("identity/actualPair/"+n,!!row&&row.type==="file"&&row.sha===pin.git_blob&&row.size===pin.bytes);}
 ck("identity/receiptOnlyFinal",m.final_diff.files.length===1&&m.final_diff.files[0].status==="added"&&m.final_diff.files[0].filename===I.current_prefix+"/PUBLICATION_READBACK.json");
 return {schema:"p196-task42-independent-source-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,full_type_count:8,raw_type_bytes:expectedRaw,caller_counts:expectedArgs,scalar_enumerations:0,author_suites_replayed:0,lean_processes:0};
}
