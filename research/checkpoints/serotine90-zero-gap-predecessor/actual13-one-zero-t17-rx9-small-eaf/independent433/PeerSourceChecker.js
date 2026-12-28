function reviewActualRX9EAF433(I,U){
  const A=I.author_input,checks=[];
  const rec=x=>({bytes:x.bytes,computed_git_blob:x.computed_git_blob,sha256:x.sha256});
  const same=(a,b)=>JSON.stringify(rec(a))===JSON.stringify(rec(b));
  const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const req=(name,ok,detail=null)=>checks.push({name,pass:!!ok,detail});
  const roles=A.roles,pool=A.pool,C=I.config;
  const whole=role=>pool[roles[role]].body;
  const parse=Function(whole("declaration_parser")+";return declaration;")();
  const span=Function(whole("span_parser")+";return declarationSpan;")();
  const lex=Function(whole("lexical")+";return q14ThreeLexical437;")()();
  const normal=s=>lex.strip(s).replace(/\s+/g,"").replace(/\((N|\d+)\)/g,"$1");
  const instantiate=s=>s.replace(/\bi\s*\+\s*(\d+)\b/g,(_,n)=>String(10+Number(n)))
    .replace(/\bi\s*-\s*1\b/g,"9").replace(/\bL\s*\+\s*4\b/g,"N+1")
    .replace(/\bL\s*\+\s*3\b/g,"N").replace(/\bf\b/g,"ff")
    .replace(/\bL\b/g,"W").replace(/\bi\b/g,"10");
  const eqText=(name,a,b)=>req(name,normal(a)===normal(b),{left_characters:a.length,right_characters:b.length});
  const actualTail=(result)=>{const marker="v 11=9 → q 14=9 →",p=result.indexOf(marker);
    if(p<0||result.indexOf(marker,p+marker.length)>=0)throw Error("non-unique actual branch marker");
    return {prefix:result.slice(0,p+marker.length),body:result.slice(p+marker.length).trim()};};
  req("peer schema",I.schema==="p196-currentgaps433-actual-rx9-eaf-independent-input-v1");
  req("exact complete authored input record",same(I.author_input_record,I.author_input_transport.complete_record));
  req("whole author input retains 197 bodies",Object.keys(pool).length===197&&A.whole_body_count===197);
  for(const [sha,w] of Object.entries(pool)){
    const r=identity(w.body);
    req("whole body "+sha,r.computed_git_blob===sha&&same(r,w.record),rec(r));
  }
  for(const [role,sha] of Object.entries(I.fixed_roles))req("fixed role "+role,roles[role]===sha&&!!pool[sha],sha);
  for(const name of ["author_index","author_review","author_checks"]){
    const w=I[name],r=identity(w.body);
    req("whole external "+name,same(r,w.record),rec(r));
  }
  const review=JSON.parse(I.author_review.body),authorChecks=JSON.parse(I.author_checks.body);
  req("author423 result retained without invocation",review.source_comparison.check_count===423&&review.source_comparison.passed===423&&review.source_comparison.failed===0&&review.source_comparison.invocations===1);
  req("author checks exact result binding",same(review.source_comparison.result,I.author_checks.record));
  req("author input is assembly-only",I.author_input_transport.standalone_blob===false&&I.author_input_transport.parts.length===16);
  req("source-only operation boundary",Object.values(A.operations).every(v=>v===0)&&A.native_result===null&&A.object===null&&A.observed_axioms===null);
  const source=whole("source"),audit=whole("audit"),parentSource=whole("actual_parent_source");
  const p=parse(source,C.endpoint),parent=parse(parentSource,C.parent_endpoint);
  const rx=parse(whole("rx9_source"),C.rx9_endpoint),ea=parse(whole("eaf_source"),C.eaf_endpoint);
  const audits=[],starts=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);
  for(let k=0;k<starts.length;k++){const name="peer_audit_"+k,segment=audit.slice(starts[k],starts[k+1]===undefined?audit.length:starts[k+1]);audits.push(parse(segment.replace(/^example\b/,"theorem "+name),name));}
  req("single selected public endpoint",(source.match(/^theorem \w+/gm)||[]).length===1);
  req("three imported audit examples",audits.length===3);
  req("exact three selected imports",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify([C.parent_module,C.rx9_module,C.eaf_module].map(n=>"import "+n)));
  req("exact audit import",(audit.match(/^import .+$/gm)||[]).length===1&&audit.includes("import "+C.module));
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])
    req("retained source option "+option,source.includes(option)&&parentSource.includes(option));
  req("source namespace",source.includes("namespace "+C.module));
  req("qualified source axiom query",source.includes("#print axioms "+C.endpoint)||source.includes("#print axioms "+C.module+"."+C.endpoint));
  req("qualified imported axiom query",audit.includes("#print axioms "+C.module+"."+C.endpoint));
  const noComments=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  req("no proof placeholder or native evaluator",!/\b(sorry|admit|axiom|native_decide|run_tac|unsafe)\b/.test(noComments.replace(/^#print axioms .+$/gm,"")));
  req("original seven named binders",JSON.stringify(p.args)===JSON.stringify(["t","W","f","ht","hf","hRoom","hPrefix"]));
  req("literal original13 named header",p.header===parent.header);
  const actual=actualTail(p.result),old=actualTail(parent.result);
  req("literal original six arrows and SAME let definitions",actual.prefix===old.prefix);
  req("six original conclusion inlets",p.result.slice(0,p.result.indexOf("let ff")).split("→").length-1===6);
  req("exact prior actual common proof prefix",p.proof.slice(0,p.proof.indexOf("  have hWholeActual :="))===parent.proof.slice(0,parent.proof.indexOf("  have hWholeActual :=")));
  req("seven private helpers only",(source.match(/^private theorem \w+/gm)||[]).length===7);
  for(const name of C.copied_helpers)req("literal copied helper "+name,span(source,name)===span(parentSource,name));
  const helper=parse(source,"scalar_actual_guard_seventeen");
  req("one-Nat guard17 helper arguments",JSON.stringify(helper.args)===JSON.stringify(["W","hRoom"]));
  eqText("guard17 helper literal type",helper.type,"(W : Nat) (hRoom : 18<W) : 17<W+4 ∧ W+4-1-17=W+4-18");
  req("single local helper solver",helper.proof==="omega");
  req("public proof introduces no solver/unfold",!/\b(omega|simp_all|aesop|native_decide|unfold)\b/.test(p.proof));
  req("same raw63 headers",rx.header===ea.header&&rx.args.length===63&&ea.args.length===63);
  req("exact raw argument dictionary has63 entries",Object.keys(I.expected_operands).length===63);
  const rxArgs=lex.call(p.proof,C.rx9_module+"."+C.rx9_endpoint,"\n  have hEAF :=");
  const eaArgs=lex.call(p.proof,C.eaf_module+"."+C.eaf_endpoint,"\n  refine ⟨hRX9.1");
  req("two fully applied63 calls",rxArgs.length===63&&eaArgs.length===63);
  for(let k=0;k<rx.args.length;k++){
    eqText("RX9 operand "+(k+1)+" "+rx.args[k],rxArgs[k],I.expected_operands[rx.args[k]]);
    eqText("EAF operand "+(k+1)+" "+ea.args[k],eaArgs[k],I.expected_operands[ea.args[k]]);
  }
  const parentArgs=lex.call(p.proof,C.parent_module+"."+C.parent_endpoint,"\n  refine ⟨hWholeActual");
  req("complete prior actual15 application",JSON.stringify(parentArgs)===JSON.stringify(I.actual_operands));
  const actualParts=lex.split(actual.body,"∧");
  req("actual result two principal conjuncts",actualParts.length===2);
  eqText("whole actual parent retained",actualParts[0],old.body);
  const outerInlets=lex.split(actualParts[1],"→");
  req("only SH1/SK0 at new conditional boundary",outerInlets.length===3&&normal(outerInlets[0])==="s14=1"&&normal(outerInlets[1])==="s15=0");
  const newBody=lex.split(outerInlets[2],"∧");
  req("shared raw common plus actual refinements",newBody.length===2);
  const rxParts=lex.split(rx.result,"∧"),eaParts=lex.split(ea.result,"∧");
  req("two complete raw conjuncts each",rxParts.length===2&&eaParts.length===2);
  req("identical complete common be01 result",rxParts[0]===eaParts[0]);
  eqText("instantiated common raw result retained",newBody[0],instantiate(rxParts[0]));
  const refined=lex.split(newBody[1],"→");
  req("new DT17/RT8 only returned inlets",refined.length===3&&normal(refined[0])==="d17=17"&&normal(refined[1])==="r17=8");
  const paired=lex.split(refined[2],"∧"),rxConditional=lex.split(rxParts[1],"→"),eaConditional=lex.split(eaParts[1],"→");
  req("paired new refinements",paired.length===2&&rxConditional.length===4&&eaConditional.length===4);
  eqText("entire RX9 conditional consequence",paired[0],instantiate(rxConditional[3]));
  eqText("entire EAF conditional consequence",paired[1],instantiate(eaConditional[3]));
  eqText("same raw guard input",rxConditional[2],eaConditional[2]);
  req("guard17 absent from actual new caller inlets",!refined.slice(0,2).some(s=>s.includes("DoubleLowGuard")));
  req("room derived before guard17",
    p.proof.includes("have hRoom18 : 18<W := (hRX9.1.1.2 hDT).1")&&
    p.proof.indexOf("have hRoom18")<p.proof.indexOf("have hGuardT := hGuards 17"));
  req("guard17 uses one-Nat helper and exact mirror",
    p.proof.includes("rcases scalar_actual_guard_seventeen W hRoom18 with")&&
    p.proof.includes("rw [hMirror17] at hGuardT"));
  req("same actual guard17 normalization",
    p.proof.includes("change _root_.Direct196Nongrowth.DoubleLowGuard (s 17)\n    (carry s 17+backCarry s (N+1) 18)\n    (carry v 17+backCarry v (N+1) 18) at hGuardT"));
  req("exact final raw consequence pair",p.proof.trim().endsWith("exact ⟨hRX9.2 hDT hRT hGuardT,hEAF.2 hDT hRT hGuardT⟩"));
  const be01=parse(whole("be01_source"),"three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r8_no_nine");
  const rt8=parse(whole("rt8_source"),"three_growing_zero_following_a9_v_nine_exceptional_one_zero_t_seventeen_r_eight_guard_next");
  const beParts=lex.split(be01.result,"∧"),rtParts=lex.split(rt8.result,"∧");
  eqText("RX9 common is whole be01",rxParts[0],be01.result);
  eqText("be01 first conjunct is whole RT8",beParts[0],rt8.result);
  const rtConditions=lex.split(rtParts[1],"→"),rtConditionalBody=lex.split(rtConditions[1],"∧");
  req("RT8 room projection is independent of guardT",
    rtConditions.length===2&&normal(rtConditions[0])==="d(i+7)=17"&&normal(rtConditionalBody[0])==="i+8<L");
  for(let k=0;k<audits.length;k++){
    req("audit "+k+" literal named header",audits[k].header===p.header);
    const t=actualTail(audits[k].result);
    req("audit "+k+" literal original actual prefix",t.prefix===actual.prefix);
    const fq=C.module+"."+C.endpoint,at=audits[k].proof.indexOf(fq),nl=audits[k].proof.indexOf("\n",at+fq.length);
    const line=audits[k].proof.slice(nl+1).split("\n")[0].trim();
    req("audit "+k+" complete selected15 call",JSON.stringify(lex.atoms(line))===JSON.stringify(I.actual_operands));
    req("audit "+k+" original6 intros",audits[k].proof.startsWith("intro hPal hF7 hF8 hF9 hF10 hF11\n  dsimp only"));
  }
  eqText("full15 imported result",audits[0].result,p.result);
  const audit17=lex.split(actualTail(audits[1].result).body,"→");
  req("full17 exact two added inlets",audit17.length===3&&normal(audit17[0])==="s14=1"&&normal(audit17[1])==="s15=0");
  const audit17Pair=lex.split(audit17[2],"∧");
  req("full17 pair of whole raw results",audit17Pair.length===2);
  eqText("full17 whole RX9 type",audit17Pair[0],instantiate(rx.result));
  eqText("full17 whole EAF type",audit17Pair[1],instantiate(ea.result));
  req("full17 binds raw guard but uses actual refinement",
    audits[1].proof.includes("have hNew := hActual.2 hSHOne hSKZero")&&
    (audits[1].proof.match(/intro hDT hRT _hGuardT/g)||[]).length===2&&
    audits[1].proof.includes("exact (hNew.2 hDT hRT).1")&&audits[1].proof.includes("exact (hNew.2 hDT hRT).2"));
  const audit19=lex.split(actualTail(audits[2].result).body,"→");
  req("full19 exact four added inlets",audit19.length===5&&["s14=1","s15=0","d17=17","r17=8"].every((s,k)=>normal(audit19[k])===s));
  eqText("full19 entire paired refinement",audit19[4],refined[2]);
  req("full19 exact projection",audits[2].proof.trim().endsWith("exact (hActual.2 hSHOne hSKZero).2 hDT hRT"));
  for(const [role,bodies] of [["creation_inverse",3],["donor_inverse",4]]){
    const inv=JSON.parse(whole(role));
    req(role+" counts",inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.counts.whole_bodies===bodies);
    for(const [sha,w] of Object.entries(inv.pool))req(role+" whole "+sha,identity(w.body).computed_git_blob===sha&&same(identity(w.body),w.record));
    for(const pair of inv.pairs){
      let forward=inv.pool[pair.before.computed_git_blob].body;
      for(const stage of pair.stages){
        req(role+" "+pair.name+" stage before",identity(forward).computed_git_blob===stage.before);
        let shift=0;
        for(const pos of stage.positions){
          const at=pos.offset+shift;
          req(role+" "+pair.name+" removal",pos.unit==="UTF16_CODE_UNITS"&&forward.slice(at,at+pos.removed.length)===pos.removed);
          forward=forward.slice(0,at)+pos.inserted+forward.slice(at+pos.removed.length);
          shift+=pos.inserted.length-pos.removed.length;
        }
        req(role+" "+pair.name+" stage after",identity(forward).computed_git_blob===stage.after);
      }
      req(role+" "+pair.name+" exact final",forward===inv.pool[pair.after.computed_git_blob].body&&same(identity(forward),pair.after));
      let reverse=forward;
      for(const stage of [...pair.stages].reverse()){
        let positions=stage.positions.map((p,k)=>({...p,afterOffset:p.offset+stage.positions.slice(0,k).reduce((n,q)=>n+q.inserted.length-q.removed.length,0)}));
        for(const pos of positions.reverse()){
          req(role+" "+pair.name+" reverse insertion",reverse.slice(pos.afterOffset,pos.afterOffset+pos.inserted.length)===pos.inserted);
          reverse=reverse.slice(0,pos.afterOffset)+pos.removed+reverse.slice(pos.afterOffset+pos.inserted.length);
        }
      }
      req(role+" "+pair.name+" exact reverse",reverse===inv.pool[pair.before.computed_git_blob].body&&same(identity(reverse),pair.before));
    }
  }
  const map=JSON.parse(whole("operand_map")),history=JSON.parse(whole("history"));
  req("exact interface map",map.original_caller_arity===13&&map.raw_caller_arity===63&&JSON.stringify(map.full_audit_arities)==="[15,17,19]"&&map.new_caller_assumptions.length===0);
  req("precomparison authored history retained",history.source_comparison.status==="NOT_DISPATCHED"&&history.source_comparison.invocations===0);
  req("no selected source correction after first pair",A.construction.source_changes_after_first_pair===0);
  req("three closed source dependency peers",Object.keys(A.closed_source_boundaries).length===3);
  req("independence disclosure",I.disclosure.eaf_supplier_authorship===true&&I.disclosure.rt8_supplier_authorship===true&&I.disclosure.adjacent_actual_reviews===true);
  req("thirteen substantive manual review topics",I.manual_topics.length===13);
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-currentgaps433-actual-rx9-eaf-independent-checks-v1",
    status:failed.length?"SOURCE_COMPARISON_REQUIRES_REVIEW":"PASS_INDEPENDENT_SOURCE_ONLY_UNCOMPILED",
    reviewer:"CurrentGaps433",selected:A.selected,whole_body_count:Object.keys(pool).length,
    original_actual_inputs:13,full_audit_applications:[15,17,19],raw_calls:2,raw_arguments_each:63,
    manual_topics:I.manual_topics,checks,passed:checks.length-failed.length,failed,
    invocations:1,operations:{lean:0,native:0,finite_search:0,ancestor_gate_replay:0,accepted_reproof:0,original_intake:0,ref_mutation:0},
    check_count:checks.length};
}
