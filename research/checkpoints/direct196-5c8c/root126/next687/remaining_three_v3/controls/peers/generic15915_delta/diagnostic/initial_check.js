return function review(I){
  const H=new Function(I.hash_integrity)(),checks=[];
  function check(id,ok,details){checks.push({id,pass:!!ok,details});}
  const O=I.files.original,S=I.files.selected,A=I.files.audit,R=JSON.parse(I.files.repair),F=JSON.parse(I.files.failure_map);
  for(const [k,b] of Object.entries(I.files)){
    check("bytes:"+k,H.utf8(b).length===I.pins[k].bytes,I.pins[k]);
    check("sha256:"+k,H.sha256(b)===I.pins[k].sha256,I.pins[k]);
  }
  let forward=O,inverse=S;
  I.hunks.forEach((h,i)=>{
    check("old-hunk-singleton:"+i,O.split(h.old).length===2,h.old);
    check("new-hunk-singleton:"+i,S.split(h.new).length===2,h.new);
    forward=forward.replace(h.old,h.new);inverse=inverse.replace(h.new,h.old);
  });
  check("whole-forward",forward===S,"Exactly the two supplied replacements.");
  check("whole-inverse",inverse===O,"The complete original source is reconstructed.");
  check("byte-delta",H.utf8(S).length-H.utf8(O).length===185,185);
  check("imports",O.match(/^import .+$/gm).join("\n")===S.match(/^import .+$/gm).join("\n"),S.match(/^import .+$/gm));
  const pd=s=>s.slice(s.indexOf("def OneFiveNineFifteenEarlierAt"),s.indexOf("\ntheorem previous_one_five_nine_fifteen"));
  const th=s=>s.slice(s.indexOf("theorem previous_one_five_nine_fifteen"),s.indexOf(" := by\n",s.indexOf("theorem previous_one_five_nine_fifteen"))+6);
  check("predicate-literal",pd(O)===pd(S),pd(S));
  check("public-theorem-type-literal",th(O)===th(S),th(S));
  check("private-scalar-type-literal",O.slice(O.indexOf("private theorem saturated_fifteen_cell"),O.indexOf(" := by",O.indexOf("private theorem saturated_fifteen_cell")))===S.slice(S.indexOf("private theorem saturated_fifteen_cell"),S.indexOf(" := by",S.indexOf("private theorem saturated_fifteen_cell"))),"The scalar statement itself is unchanged.");
  check("axiom-prints-literal",JSON.stringify(O.match(/^#print axioms .+$/gm))===JSON.stringify(S.match(/^#print axioms .+$/gm)),S.match(/^#print axioms .+$/gm));
  check("audit-pinned",H.sha256(A)===R.unchanged_audit.sha256&&H.utf8(A).length===R.unchanged_audit.bytes&&I.pins.audit.git_blob===R.unchanged_audit.git_blob,R.unchanged_audit);
  const predicateBody=pd(S).split(": Prop :=\n")[1].trim();
  check("expanded-predicate-audit",A.includes(predicateBody+")) := rfl"),"The full unchanged predicate body is the audit equality RHS.");
  check("theorem-audit",A.includes(th(S).replace("theorem previous_one_five_nine_fifteen","example").replace(" := by"," :=\n  previous_one_five_nine_fifteen t n d can head")),"The complete public theorem assertion is checked.");
  check("repair-original-pin",JSON.stringify(R.original_source)===JSON.stringify({bytes:I.pins.original.bytes,sha256:I.pins.original.sha256,git_blob:I.pins.original.git_blob}),R.original_source);
  check("repair-selected-pin",JSON.stringify(R.selected_source)===JSON.stringify({bytes:I.pins.selected.bytes,sha256:I.pins.selected.sha256,git_blob:I.pins.selected.git_blob}),R.selected_source);
  check("diff-two-hunks",(I.files.diff.match(/^@@ /gm)||[]).length===2,I.pins.diff);
  check("failed-original-retained",F.original_session===39998&&F.accepted_targets===0&&F.completion===null&&F.raw_object===null&&F.later_targets==="NOT_RUN_NO_ATTEMPT",F.status);
  check("failure-two-diagnostics",I.files.failure_log.includes(":26:32: error: omega")&&I.files.failure_log.includes(":164:36: error: unsolved goals"),I.pins.failure_log);
  check("failure-cut-target",I.files.failure_log.includes("⊢ (4 + 9 * a + 0) % 10 = (4 + 9 * a) % 10"),"Nat.add_zero exactly normalizes the displayed goal.");
  check("failure-not-acceptance",I.files.failure_log.includes("sorryAx")&&R.native_actions===0,"Original failed axiom output remains failed evidence.");
  const solutions=[],byBit=[];
  let count=0;
  for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let f=0;f<2;f++){
    const xs=[];
    for(let x=0;x<=18;x++){count++;if(Math.floor((x+f)/10)===c&&15===(x+b)%10+(5+9*b+c)%10){solutions.push({b,c,f,x});xs.push(x);}}
    byBit.push({b,c,f,xs});
  }
  check("scalar-domain-complete",count===152&&byBit.length===8,{count,byBit});
  check("scalar-unique",JSON.stringify(solutions)===JSON.stringify([{b:0,c:1,f:1,x:9}]),solutions);
  check("bounded-conclusion",solutions.every(s=>s.b===0&&s.c===1&&s.x===9&&s.f===1),"Independent original-equation enumeration; not a Canonical-occurrence test.");
  check("bit-splits-all",["b","c","f"].every(x=>S.includes("rcases (show "+x+"=0 ∨ "+x+"=1 by omega) with rfl | rfl")),"All three bits split before the modular arithmetic tactic.");
  check("no-new-admission",!/(^|\s)(sorry|admit|axiom)(\s|$)/m.test(S),"No new admission/custom axiom token.");
  const assessments=[
    {id:"scope",finding:"No public hypothesis, conclusion, predicate field, witness, width, clock, port, cut, or import changes."},
    {id:"scalar",finding:"The eight bit substitutions reduce all variable-bit products and numerical modulo terms; 152 original-equation cases have the unique solution b=0,c=1,x=9,f=1. This assesses mathematics/source form, not successful Lean execution."},
    {id:"cut2",finding:"The failure displayed (4+9*a+0)%10=(4+9*a)%10. Rewriting q1 and Nat.add_zero is precisely the missing normalization and changes no physical cut."},
    {id:"qualification",finding:"The original failed invocation and later NOT_RUN targets remain literal. The selected source is independently delta-reviewed but uncompiled. Prior whole-source review is not repeated."}
  ];
  return {schema:"p196.generic15915.independent-two-hunk-review.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_DELTA_NATIVE_PENDING":"SOURCE_DELTA_FINDING",reviewer:"issue_frontier",candidate_author:"Root",disclosure:"Reviewer authored some inherited Ten utilities, but authored neither this generic15915 candidate nor its selected repair. This narrow review does not claim a new independent proof of inherited suppliers.",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,assessments,original:I.pins.original,selected:I.pins.selected,audit:I.pins.audit,whole_original_reconstructed:inverse===O,whole_selected_reconstructed:forward===S,native_actions:0,checker_actions:0,provider_replays:0,source_mutations:0};
};