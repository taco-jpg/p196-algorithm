function verifyB16Q14DH16SuccessorSource(input,U) {
  const checks=[],recovery=[];
  function check(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
  function compact(s){return s.replace(/\s+/g," ").trim();}
  function id(body){return U.rawIdentity(U.utf8Encode(body,33554432));}
  function sameRecord(a,b){return a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;}
  function whole(w){return typeof w?.body==="string"&&sameRecord(id(w.body),w.record);}
  function statement(source,name){
    const marker="theorem "+name+"\n",start=source.indexOf(marker);
    if(start<0)throw Error("Missing theorem "+name);
    const h=start+marker.length,c=source.indexOf(" :\n",h),r=c+3,p=source.indexOf(" := by\n",r),e=source.indexOf("\n#print axioms",p);
    if(c<0||p<0||e<0)throw Error("Incomplete theorem "+name);
    return {header:source.slice(h,c).trim(),result:source.slice(r,p).trim(),proof:source.slice(p+7,e).trim()};
  }
  function binders(header){
    let depth=0,start=-1;const names=[];
    for(let i=0;i<header.length;i++){
      if(header[i]==="("){if(depth===0)start=i+1;depth++;}
      else if(header[i]===")"){depth--;if(depth===0){const g=header.slice(start,i),c=g.indexOf(":");if(c<0)throw Error("Binder colon");names.push(...g.slice(0,c).trim().split(/\s+/));}}
    }
    if(depth!==0)throw Error("Binder balance");return names;
  }
  function count(body,needle){return body.split(needle).length-1;}
  check("Exact new source-input schema",input.schema==="p196-b16-q14-dh16-successor60-source-input-v1");
  for(const key of ["source","audit","inverse","operand_map","history","paused_work","utility"])check("Whole supplied "+key,whole(input[key]));
  for(const [pin,w] of Object.entries(input.dependency_pool)){const pass=whole(w)&&w.record.computed_git_blob===pin;recovery.push({git_blob:pin,pass});}
  check("Complete dependency recovery88",recovery.length===88&&recovery.every(x=>x.pass));
  check("Selected source/audit records",sameRecord(input.selected.source,input.source.record)&&sameRecord(input.selected.audit,input.audit.record));
  const source=input.source.body,audit=input.audit.body,map=JSON.parse(input.operand_map.body),inv=JSON.parse(input.inverse.body),history=JSON.parse(input.history.body);
  const I=input.interface,parent=input.dependency_pool["25f409a3148d9f5435d2de8fa020334987d627fa"].body;
  const now=statement(source,I.name),old=statement(parent,"three_growing_zero_following_b_sixteen_fourteen_next");
  check("Literal original60 header",now.header===old.header);
  check("Exact ordered original60 names",JSON.stringify(binders(now.header))===JSON.stringify(I.args)&&I.args.length===60);
  check("Whole selected parent result first",now.result.startsWith("("+old.result+") ∧"));
  check("Full source result equals explicit map",compact(now.result)===compact(I.result)&&compact(map.new_result)===compact(I.tail));
  check("Returned D_H16 inlet",now.result.includes("(d (i+4)=16 →")&&!now.header.includes("(hDH :"));
  check("No added guardH or room premise",now.header===old.header&&map.new_guard_hypotheses===0&&map.new_room_hypotheses===0);
  const parentCallee="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFourteenNext.three_growing_zero_following_b_sixteen_fourteen_next";
  const parentCall=now.proof.slice(now.proof.indexOf(parentCallee)+parentCallee.length,now.proof.indexOf("\n  refine")).trim();
  check("Exact sole parent60 application",count(now.proof,parentCallee)===1&&compact(parentCall)===I.args.join(" "));
  check("Leading exact12 application",compact(now.proof).includes(map.leading.callee+" "+map.leading.ordered_arguments.join(" "))&&map.leading.ordered_arguments.length===12);
  check("One selected public theorem",(source.match(/^theorem /gm)||[]).length===1);
  check("Only two selected imports",JSON.stringify((source.match(/^import .+$/gm)||[]).map(x=>x.slice(7)))===JSON.stringify(map.imports));
  check("Source-only options retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)&&audit.includes(x)));
  check("No proof escape",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(source));
  check("Public proof has no arithmetic solver",!/\b(omega|simp_all|aesop|linarith|nlinarith)\b/.test(now.proof));
  check("One source and one audit axiom query",count(source,"#print axioms")===1&&count(audit,"#print axioms")===1);
  const examples=audit.split("\nexample\n").slice(1);
  check("Three explicit imported audits",examples.length===3);
  const expectedCounts=[60,61,62];
  examples.forEach((ex,j)=>{
    const c=ex.indexOf(" :\n"),header=ex.slice(0,c).trim(),p=ex.indexOf(" :=",c),type=ex.slice(c+3,p).trim();
    const names=binders(header);
    check("Audit"+expectedCounts[j]+" full ordered header",names.length===expectedCounts[j]&&JSON.stringify(names.slice(0,60))===JSON.stringify(I.args)&&header.startsWith(old.header));
    check("Audit"+expectedCounts[j]+" complete theorem application",compact(ex).includes(I.fq+" "+I.args.join(" ")));
    check("Audit"+expectedCounts[j]+" exact type",compact(type)===compact(j===0?I.result:j===1?I.tail:I.guard_output));
  });
  check("Full61 audit explicitly applies returned inlet",audit.includes(").2 hDH"));
  check("Full62 audit explicitly applies guard projection",audit.includes("rcases h.2 hDH with ⟨_,_,_,_,_,_,_,_,_,_,hGuard⟩")&&audit.includes("exact hGuard hGuardH"));
  check("Audit imports only selected source",audit.startsWith("import "+I.namespace+"\n")&&(audit.match(/^import /gm)||[]).length===1);
  check("Nine literal adapter records",map.copied_declarations.length===9);
  for(const x of map.copied_declarations){
    const donor=input.dependency_pool[x.donor.computed_git_blob];
    check("Literal adapter "+x.name,!!donor&&donor.body.includes(x.body.trim())&&count(source,x.body.trim())===1&&sameRecord(id(x.body),x.record));
  }
  check("Exactly37 new helper records",map.new_helper_assessments.length===37);
  for(const x of map.new_helper_assessments){
    const head=x.body.slice(0,x.body.indexOf(" := by"));
    const n=[...head.matchAll(/\(([^():]+?)\s*:\s*Nat\)/g)].flatMap(m=>m[1].trim().split(/\s+/)).length;
    check("Opaque scalar helper "+x.name,sameRecord(id(x.body),x.record)&&count(source,x.body)===1&&n===x.nat_argument_count&&n<=5&&/\bomega\b/.test(x.body));
    check("Manual inlet assessment "+x.name,x.status==="MANUAL_SOURCE_IMPLICATION_CHECKED_NOT_COMPILED"&&typeof x.assessment==="string"&&x.assessment.length>0&&now.proof.includes(x.name+" "));
  }
  check("Only listed private declarations",(source.match(/^private (?:theorem|def) /gm)||[]).length===46);
  check("Whole inverse counts2/2/2",inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.pairs.length===2);
  for(const [pin,w] of Object.entries(inv.pool))check("Whole inverse body "+pin,whole(w)&&pin===w.record.computed_git_blob);
  for(const pair of inv.pairs){
    const st=pair.stages[0],b=inv.pool[st.before].body,a=inv.pool[st.after].body,pos=st.positions[0];
    check("Creation "+pair.role+" exact boundary",pair.stages.length===1&&st.positions.length===1&&b===""&&pos.before_start===0&&pos.after_start===0&&pos.removed==="");
    check("Creation "+pair.role+" forward",b.slice(0,pos.before_start)+pos.inserted+b.slice(pos.before_start+pos.removed.length)===a);
    check("Creation "+pair.role+" inverse",a.slice(0,pos.after_start)+pos.removed+a.slice(pos.after_start+pos.inserted.length)===b);
    check("Creation "+pair.role+" selected",sameRecord(pair.after,input.selected[pair.role])&&a===input[pair.role].body);
  }
  const sourceInlets=[
    ["Exact H predecessor selection","rcases hRows with h10 | h11 | h14 | h15",true],
    ["Parent D_H16 reflected inlet","hSixteen hDH",true],
    ["SAME A_H/E_H relation","simpa only [hEH] using hAH",true],
    ["Exact E current low at H","ScalarColumn 9 0 (carry e (i+5))",true],
    ["Exact E current low and reflected at K","ScalarColumn (e (i+5)) 0 (carry e (i+6))",true],
    ["SAME E growing map at K","growing_balance e (L+2) (i+5) he hKPos hEKR hEG",true],
    ["SAME A growing map at K","growing_balance a (L+1) (i+5) ha hKPos hAKR hAG",true],
    ["Leading A0 projection","(admissible_last a L ha).trans hLeading.2.1",true],
    ["Terminal growth at K=L","simpa only [boundary_successor_index L i hLast] using hAG",true],
    ["Strict room follows explicit boundary","small_strict_room (i+5) L hKLe hKNotLast",true],
    ["F high phase CURRENT low window","simpa only [hHighF.2.1] using hFcK.2.2.2.2.2.2.1",true],
    ["SAME F map after strict room","growing_balance f L (i+5) hf hKPos hKR hFG",true],
    ["A next current low1","ScalarColumn (a (i+5)) 1 (carry a (i+6))",true],
    ["D next current low1/reflected0","ScalarColumn (d (i+5)) 1 (carry d (i+6))",true],
    ["U next current low1/free reflected","ScalarColumn (u (i+5)) 1 (carry u (i+6))",true],
    ["R next current low0/free reflected","ScalarColumn (r (i+5)) 0 (carry r (i+6))",true],
    ["Exact D map at K","nongrowing_balance d (L+3) (i+5) hd hDKR hDNG",true],
    ["Exact U map at K","nongrowing_balance u (L+3) (i+5) hu hDKR hUNG",true],
    ["Guard supplied only inside returned implication","intro hGuard",true],
    ["Guard uses current carryS_H1","simpa only [hLSH] using hGuard",true]
  ];
  for(const [name,text,present] of sourceInlets)if(present)check(name,now.proof.includes(text));
  check("All proof column ranges come from H<L",now.proof.includes("successor_indices L i hHR")&&now.proof.indexOf("have hKR")<now.proof.indexOf("have hFMapK"));
  check("Two K rows and both F pairs literal",I.rows.includes("(f (i+5)=3 ∨ f (i+5)=12)")&&I.rows.includes("(f (i+5)=4 ∨ f (i+5)=13)")&&I.rows.includes("d (i+5)=0")&&I.rows.includes("d (i+5)=9"));
  check("Q_H14/15/16 literal",I.tail.includes("(q (i+4)=14 ∨ q (i+4)=15 ∨ q (i+4)=16)"));
  check("D_K0 implies Q_H14 literal",I.tail.includes("(d (i+5)=0 → q (i+4)=14)"));
  check("Q_H15/16 implies D_K9 literal",I.tail.includes("((q (i+4)=15 ∨ q (i+4)=16) → d (i+5)=9)"));
  check("No next S/V reflected value is assigned",!/(?:backCarry [sv] \(L\+4\) \(i\+6\))=[01]/.test(I.tail));
  check("Guard does not enter original60 header",!now.header.includes("DoubleLowGuard (s (i+4))")&&I.guard.startsWith("_root_.Direct196Nongrowth.DoubleLowGuard (s (i+4))"));
  const pr=JSON.parse(input.dependency_pool[map.parent.closed_peer_review].body),lr=JSON.parse(input.dependency_pool[map.leading.peer_review].body);
  check("Closed parent exact selected source",pr.selected.source.computed_git_blob===map.parent.source&&pr.status==="PASS_SOURCE_ONLY_UNCOMPILED_NO_SELECTED_CORRECTION");
  check("Closed leading exact source-only record",lr.selected.source.computed_git_blob===map.leading.source&&lr.status==="PASS_SOURCE27_AND_MANUAL_REVIEW_NATIVE_UNRUN"&&lr.native_result===null);
  check("Original paused pair is honestly NULL",history.original_paused_lean_pair===null&&input.paused_work.body.includes('"source_authored_before_pause": false'));
  check("Corrected construction ordering retained",history.construction_attempts[2].status==="COMPLETE_WHOLE_GIT_READBACK"&&history.construction_attempts[3].status==="ABORTED_BEFORE_DISPATCH"&&whole(history.metadata_correction.prior_history));
  check("No source gate before this invocation",history.source_checker_invocations===0&&history.metadata_correction.source_checker_invocations_before_correction===0);
  check("No native or old operations",Object.entries(input.operations).every(([k,v])=>k==="source_comparison_only"?v===true:v===0));
  check("Native result/axioms/object remain NULL",input.reuse.new_lean_native_result===null&&input.reuse.observed_axioms===null&&input.reuse.object===null);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-b16-q14-dh16-successor60-author-source-checks-v1",status:failed.length?"FAIL_SOURCE_COMPARISON":"PASS_SOURCE_ONLY_UNCOMPILED",selected:input.selected,checks,failed,recovery_body_observations:recovery,source_comparison_count:checks.length,manual_helper_count:map.new_helper_assessments.length,manual_topic_count:map.manual_review_topics.length,source_comparison_invocations:1,native_invocations:0,finite_invocations:0,old_gate_invocations:0,actual_reader_invocations:0,decoder_invocations:0};
}
