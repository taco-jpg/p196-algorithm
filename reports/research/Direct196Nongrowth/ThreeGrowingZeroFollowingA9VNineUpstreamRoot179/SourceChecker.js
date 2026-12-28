function checkV9HLeadingUpstreamSource(I,U) {
  const checks=[];
  function check(name,pass,detail=null){checks.push({name,pass:pass===true,detail});}
  const identity=b=>U.rawIdentity(U.utf8Encode(b,8388608));
  const sameRecord=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
  const norm=s=>s.replace(/\s+/g," ").trim();
  const fixed={
    leading_source:"237a64501bdcf1c3d189ec0a4158da9113407360",
    leading_audit:"c2cdda11d106f2134c221e366f1deb5b8cd5eece",
    upstream_source:"48aa330aad2e7f02d847c4b787b73a0744b977cb",
    upstream_audit:"fff765502ec6b8d2471d45966a6ed61a8bdf6763"
  };
  check("input schema",I.schema==="p196-v9-h-leading-upstream-author-source-input-v1");
  check("four new selected bodies",Object.keys(I.files).length===4);
  for(const [role,git] of Object.entries(fixed)){
    const w=I.files[role];
    check(role+" exact selected identity",w.record.computed_git_blob===git&&I.selected[role]===git&&sameRecord(identity(w.body),w.record));
    check(role+" whole pool join",I.pool[git].body===w.body&&sameRecord(I.pool[git].record,w.record));
    check(role+" no admitted placeholder",!/\b(sorry|admit|axiom)\b/.test(w.body.replace(/^#print axioms .*$/gm,"")));
  }
  check("utility whole exact",I.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa"&&sameRecord(identity(I.utility.body),I.utility.record));
  check("declaration helper whole exact",I.declaration_helper.record.computed_git_blob==="ffe634677926ac12ccb77c1fbb295388affd187e"&&sameRecord(identity(I.declaration_helper.body),I.declaration_helper.record));
  const declaration=Function("return ("+I.declaration_helper.body+")")();
  check("sixteen whole bodies",Object.keys(I.pool).length===16);
  for(const [git,w] of Object.entries(I.pool))check("whole body "+git,sameRecord(identity(w.body),w.record)&&w.record.computed_git_blob===git);
  check("parent59 source pin",I.dependencies.parent59==="c79176010847d089428c5985663ffd05ff2f94b4");
  check("parent59 audit pin",I.dependencies.parent59_audit==="ada21487209bc99c8c846a4f4f3625a514d233ba");
  check("Foundation source pin",I.dependencies.Foundation==="8a865176625283648a8a20dd2411ed77670eb0a2");
  const leading=I.files.leading_source.body,upstream=I.files.upstream_source.body;
  const p=declaration(I.pool[I.dependencies.parent59].body,"three_growing_zero_following_a9_v_nine_successor");
  const d=declaration(upstream,"three_growing_zero_following_a9_v_nine_upstream");
  const two=declaration(leading,"two_growing_leading_columns");
  const three=declaration(leading,"three_growing_leading_columns");
  check("public arities8/12/59",two.args.length===8&&three.args.length===12&&d.args.length===59);
  check("full59 literal parent header",d.header===p.header);
  check("full59 literal whole parent result",d.result.startsWith("("+p.result+") ∧"));
  check("strict H room is conclusion",d.result.includes("i+4<L ∧"));
  check("no added H room caller",!d.header.includes("(hHRoom")&&!d.header.includes("(hFurtherRoom"));
  check("no added H+1 guard caller",!d.header.includes("i+5))\n    (")&&d.args[d.args.length-1]==="hSuccessorGuard");
  check("leading only Foundation import",leading.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
  check("upstream exact three imports",upstream.split("\n").filter(x=>x.startsWith("import ")).join("\n")===[
    "import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineSuccessor",
    "import P196.Direct196Nongrowth.GrowingLeadingColumns",
    "import P196.Direct196Nongrowth.ThreeGrowingZeroFollowingF9Refinement"].join("\n"));
  for(const [role,w] of Object.entries(I.files)){
    for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])
      check(role+" option "+line,w.body.includes(line));
  }
  function examples(body){
    const starts=[...body.matchAll(/^example\b/gm)].map(x=>x.index);
    return starts.map((start,i)=>{
      const sep=body.indexOf(":=",start),end=starts[i+1]??body.indexOf("#print",sep);
      return {type:body.slice(start+"example".length,sep).trim(),call:norm(body.slice(sep+2,end<0?body.length:end))};
    });
  }
  const leadingExamples=examples(I.files.leading_audit.body),upstreamExamples=examples(I.files.upstream_audit.body);
  check("exact three full audit examples",leadingExamples.length===2&&upstreamExamples.length===1);
  const auditRows=[
    [leadingExamples[0],two,"P196.Direct196Nongrowth.GrowingLeadingColumns"],
    [leadingExamples[1],three,"P196.Direct196Nongrowth.GrowingLeadingColumns"],
    [upstreamExamples[0],d,"P196.Direct196Nongrowth.ThreeGrowingZeroFollowingA9VNineUpstream"]
  ];
  for(const [a,t,ns] of auditRows){
    check(t.name+" full audit type",a.type===t.type);
    check(t.name+" every audit argument",a.call===ns+"."+t.name+" "+t.args.join(" "));
    check(t.name+" full audit print",Object.values(I.files).some(w=>w.body.includes("#print axioms "+ns+"."+t.name)));
  }
  function rawDecl(body,name){
    const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(body);
    if(!m)throw Error("missing declaration "+name);
    const tail=body.slice(m.index+m[0].length);
    const k=tail.search(/^(?:private (?:theorem|def)|theorem |#print|end )/m);
    return body.slice(m.index,k<0?body.length:m.index+m[0].length+k).trimEnd()+"\n";
  }
  check("twelve copied declarations",I.copied_declarations.length===12);
  for(const c of I.copied_declarations){
    check("literal copied "+c.name,rawDecl(upstream,c.name)===c.body&&rawDecl(I.pool[c.donor].body,c.name)===c.body&&sameRecord(identity(c.body),c.record));
  }
  const leadingNames=[...leading.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]);
  const upstreamNames=[...upstream.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]).filter(n=>!I.copied_declarations.some(c=>c.name===n));
  check("six new leading and28 upstream helpers",leadingNames.length===6&&upstreamNames.length===28);
  function natArguments(h){
    let count=0;
    for(let k=0;k<h.length;k++)if(h[k]==="("){
      let dep=1,j=k+1;for(;j<h.length&&dep;j++){if(h[j]==="(")dep++;if(h[j]===")")dep--;}
      const g=h.slice(k+1,j-1),c=g.indexOf(":");
      if(g.slice(c+1).trim()==="Nat")count+=g.slice(0,c).trim().split(/\s+/).length;
      k=j-1;
    }
    return count;
  }
  let maxNat=0;
  for(const [body,names] of [[leading,leadingNames],[upstream,upstreamNames]]){
    for(const name of names){
      const h=declaration(body,name);const n=natArguments(h.header);maxNat=Math.max(maxNat,n);
      check("new helper bounded "+name,n<=6&&!/\b(native_decide|sorry|admit)\b/.test(h.proof),{Nat_arguments:n});
    }
  }
  check("maximum new helper Nat arity6",maxNat===6);
  check("public omega and native-decide absent",[two,three,d].every(x=>!/\b(omega|aesop|native_decide)\b/.test(x.proof)));
  check("twenty closed literal decide terms",(d.proof.match(/\bdecide\b/g)||[]).length===20);
  check("reuse existing small-outer supplier",leading.includes("NormalizationBridge.outer_small_no_overflow q L ha hSmall"));
  check("leading three composes two exact calls",three.proof.includes("two_growing_leading_columns f a L hf ha hFG hAG hFA")&&three.proof.includes("two_growing_leading_columns a e (L+1) ha he hAG hEG hAE"));
  const np=norm(d.proof);
  const callRows=[
    ["parent",I.dependencies.parent59,"three_growing_zero_following_a9_v_nine_successor"],
    ["inverse",I.dependencies.inverse47,"three_growing_zero_following_successor_inverse_ports"],
    ["f_bridge",I.dependencies.f_bridge47,"three_growing_zero_following_nine_successor_f_bridge"],
    ["f9_room",I.dependencies.f9_refinement,"three_growing_zero_following_f9_extra_room"],
    ["room26",I.dependencies.room26,"three_growing_nine_small_following_low_carries_and_room"]
  ];
  for(const [role,git,name]of callRows){
    const parent=declaration(I.pool[git].body,name);
    check(role+" literal operand order",JSON.stringify(parent.args)===JSON.stringify(I.operand_map[role])&&np.includes(name+" "+I.operand_map[role].join(" ")));
  }
  check("F9 conditional inlet retained",np.includes("hGuardPrev hNextResidue hNine.1).2"));
  check("new leading exact12 call",np.includes("three_growing_leading_columns f a e L hf ha he hFG hAG hEG hFA hAE"));
  check("strict T precedes F interior at T",d.proof.indexOf("have hTRoom")<d.proof.indexOf("growing_balance f L (i+3)"));
  check("strict H precedes F interior at H",d.proof.indexOf("have hHRoom")<d.proof.indexOf("growing_balance f L (i+4)"));
  check("F18 boundary uses terminal and SAME symmetry",d.proof.includes("hFG.symm.trans hEndZero")&&d.proof.includes("hf.2.2.2.1 (i+3) hTRoom")&&d.proof.includes("hReflect.trans hFZero"));
  check("same E width supplied at H",d.proof.includes("growing_balance e (L+2) (i+4) he hHPositive hEHRoom hEG"));
  check("derived E carry zero precedes reduced map",d.proof.indexOf("have hLENext")<d.proof.indexOf("have hEReduced"));
  check("no following guard consumed in new public proof",!/\bhSuccessorGuard\b/.test(d.proof.slice(d.proof.indexOf("have hRetained"))));
  check("parent result returned whole",d.proof.includes("refine ⟨hRetained,⟨hFZero,hAZero,hEZero⟩,hHRoom"));
  const inv=JSON.parse(I.full_inverse.body);
  check("whole inverse authenticated",sameRecord(identity(I.full_inverse.body),I.full_inverse.record));
  check("four additive creation pairs",inv.pair_count===4&&inv.stage_count===4&&inv.position_count===4&&inv.pairs.length===4);
  for(const p of inv.pairs){
    const w=I.files[p.role],st=p.stages[0],sp=st.spans[0];
    check("creation reversible "+p.role,p.before===null&&p.path===w.path&&sameRecord(p.after,w.record)&&p.stages.length===1&&st.before===null&&sameRecord(st.after,w.record)&&st.spans.length===1&&sp.position===0&&sp.delete_bytes===0&&sp.insert_body_ref===w.record.computed_git_blob&&inv.pool[sp.insert_body_ref].body===w.body);
  }
  check("whole mathematical interface authenticated",sameRecord(identity(I.mathematical_interface.body),I.mathematical_interface.record));
  const math=JSON.parse(I.mathematical_interface.body);
  check("manual34 helper analyses separate",math.manual_helper_arguments.length===34&&math.status==="AUTHOR_SOURCE_ANALYSIS_ONLY_UNCOMPILED");
  check("no added current authority",I.current_execution===null&&I.current_native_result===null&&I.current_object===null&&I.observed_axioms===null);
  check("historical review reused honestly",I.prior_parent_review.status==="CLOSED_SOURCE_ONLY_REUSED_NO_REPLAY"&&I.prior_parent_review.whole_review_body_embedded===false);
  check("whole preparation history authenticated",sameRecord(identity(I.preparation_history.body),I.preparation_history.record));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-v9-h-leading-upstream-author-source-comparisons-v1",status:failed.length?"FAIL_SOURCE_COMPARISONS":"PASS_SOURCE_COMPARISONS_ONLY_NATIVE_UNRUN",checks,failed,selected:fixed,qualification:"Text/byte/interface comparisons and separately recorded manual source analysis; no Lean elaboration, native run, theorem admission, finite diagnostic, or old gate invocation.",invocations:{this_source_comparison:1,lean:0,native:0,finite_search:0,old_gate:0,actual_reader:0,decoder:0},check_count:checks.length};
}
