function verifyLongExitAncestorFilterSource(files,H) {
  const checks=[];
  const check=(name,ok,detail=null)=>checks.push({name,status:ok?"PASS":"FAIL",detail});
  const fp=H.fingerprint, norm=s=>s.replace(/\s+/g,"");
  const json=p=>JSON.parse(files[p]);
  const sameFp=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
  function declarations(t) {
    const starts=[...t.matchAll(/^(private )?(theorem|def|abbrev|lemma) ([A-Za-z0-9_]+)/gm)];
    return starts.map((m,n)=>{
      const end=n+1<starts.length?starts[n+1].index:t.length;
      const block=t.slice(m.index,end).split(/^#print axioms/m)[0].replace(/\nend [^\n]*\n?$/,"");
      const split=block.indexOf(":="),head=block.slice(0,split);
      let depth=0,colon=-1;
      for(let j=0;j<head.length;j++){if("([{".includes(head[j]))depth++;if(")]}".includes(head[j]))depth--;if(head[j]===":"&&depth===0)colon=j;}
      return {name:m[3],private:!!m[1],block,header:head,telescope:head.slice(m[0].length,colon),type:head.slice(colon+1).trim(),proof:block.slice(split+2)};
    });
  }
  function argumentsOf(t) {
    const names=[];let depth=0,start=-1;
    for(let j=0;j<t.length;j++){
      if(t[j]==="("){if(depth===0)start=j+1;depth++;}
      else if(t[j]===")"){depth--;if(depth===0){const b=t.slice(start,j),at=b.indexOf(":");if(at<0)throw Error("binder missing colon");names.push(...b.slice(0,at).trim().split(/\s+/));}}
    }
    if(depth!==0)throw Error("unbalanced telescope");
    return names;
  }
  function expand(t) {
    return t.replace(/\bMatched A V (\((?:i|j) \+ 1\)|i|j|k|36|37) ([A-Za-z0-9_]+)/g,(_,p,b)=>
      "(A "+p+" = "+b+" + 9 * carry A (V - "+p+") ∧ carry A ("+p+" + 1) = carry A (V - "+p+"))")
      .replace(/\b(LowerMismatch|UpperMismatch) A V (\((?:i|j) \+ 1\)|i|j|k|36|37)/g,(_,k,p)=>
      "(A "+p+" = 9 ∧ carry A ("+p+" + 1) = "+(k==="LowerMismatch"?1:0)+" ∧ carry A (V - "+p+") = "+(k==="LowerMismatch"?0:1)+")");
  }
  const git=json("CURRENT_GIT_BINDINGS.json"),side=json("CANDIDATE_SOURCE_READBACK.json");
  const C=json("candidate/SOURCE_CONSTRUCTION.json"),scope=json("candidate/SCOPE_AND_PROVENANCE.json");
  const raw=json("candidate/SOURCE_DATA.json");
  const rows=git.packet_rows, sideRows=new Map(side.files.map(r=>[r.path,r]));
  check("exact candidate commit",git.candidate.sha==="a09232d5f98a9f3ec971481a1be2bdb08615abf1");
  check("exact candidate whole tree",git.candidate.tree==="48ebfa8d028068fdb389d8ce515b82650b299949");
  check("sole actual prior-review-readback parent",JSON.stringify(git.candidate.parents)===JSON.stringify(["cc133b15d11b635e342c64d6d0b560ed92ebb78d"]));
  check("exact current source readback",git.readback.sha==="cba2ece5ef554346bfdfbadf1449ccb343e09447"&&git.readback.tree==="d211da3a028db9c40367da6f4ac46227c6114045"&&JSON.stringify(git.readback.parents)===JSON.stringify([git.candidate.sha]));
  check("complete nontruncated 32-leaf candidate tree",git.packet_truncated===false&&rows.length===32&&side.files.length===32);
  const actualRows=[];
  for(const r of rows){
    const text=files["candidate/"+r.path],b=fp(text),s=sideRows.get(r.path);
    check("complete current body "+r.path,!!s&&b.bytes===r.size&&b.git_blob_sha1===r.sha&&b.mode===r.mode&&sameFp(b,s),b);
    actualRows.push({path:r.path,...b});
  }
  const tree=H.buildGitTree(actualRows,H).sha;
  check("all full bodies reconstruct current packet tree",tree==="df34869964175d4f5eb1122ffee57b7e98d9820c");
  check("exact whole publication additions",git.delta.length===32&&git.delta.every(d=>d.status==="added"&&rows.some(r=>git.candidate_root+"/"+r.path===d.filename&&r.sha===d.sha)));
  check("exact source sidecar additions",git.side_delta.length===2&&git.side_delta.every(d=>d.status==="added"&&d.filename.startsWith(git.readback_root+"/")));
  check("fresh whole Git source exact",sameFp(fp(files["candidate/LowerLongExitAncestorFilter.lean"]),git.fresh_source));
  check("fresh whole Git audit exact",sameFp(fp(files["candidate/LowerLongExitAncestorFilterAudit.lean"]),git.fresh_audit));
  check("fresh whole Git construction exact",sameFp(fp(files["candidate/SOURCE_CONSTRUCTION.json"]),git.fresh_construction));
  check("fresh whole source readback exact",sameFp(fp(files["CANDIDATE_SOURCE_READBACK.json"]),git.fresh_readback));
  const source=files["candidate/LowerLongExitAncestorFilter.lean"],audit=files["candidate/LowerLongExitAncestorFilterAudit.lean"];
  const parent=files["candidate/reference/PARENT_SOURCE.lean"],parentAudit=files["candidate/reference/PARENT_LITERAL_AUDIT.lean"];
  const ds=declarations(source),da=declarations(audit),dp=declarations(parent),dpa=declarations(parentAudit);
  const pub=ds.filter(d=>!d.private),actual=pub.at(-1),actualAudit=da.at(-1),parentActual=dp.at(-1),parentActualAudit=dpa.at(-1);
  check("one inherited import",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(["import LowerLongExitCarryPorts"]));
  check("current source and audit exact construction pins",sameFp(fp(source),C.source)&&sameFp(fp(audit),C.audit));
  check("four public and seven private declarations",pub.length===4&&ds.filter(d=>d.private).length===7);
  check("four complete literal audit declarations",da.length===4&&da.every(d=>!d.private&&d.name.startsWith("literal_")));
  check("no new axiom or admission token",![source,audit].some(t=>/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(t.replace(/^#print axioms.*$/gm,""))));
  check("exact complete generic proof text",source.includes(files["candidate/GENERIC_PROOFS.lean.txt"].trim()));
  const copy=C.copied_private_helpers.whole_source_span;
  check("five whole private helper copies match parent",source.includes(copy)&&parent.includes(copy)&&sameFp(fp(copy),C.copied_private_helpers.binding));
  check("exact copied helper set",JSON.stringify(C.copied_private_helpers.names)===JSON.stringify(["row_bit","row_low","row_high","row_ng","row_grow"]));
  check("actual 51-argument telescope unchanged",argumentsOf(actual.telescope).length===51&&actual.telescope===parentActual.telescope&&actual.telescope===actualAudit.telescope&&actualAudit.telescope===parentActualAudit.telescope);
  check("actual complete argument order unchanged",JSON.stringify(argumentsOf(actual.telescope))===JSON.stringify(C.public_arguments));
  check("entire inherited source conclusion exact",C.parent_source_conclusion===parentActual.type&&actual.type==="("+parentActual.type+") ∧\n    ("+C.new_witness_extension+")");
  check("entire inherited literal conclusion exact",C.parent_literal_conclusion===parentActualAudit.type&&actualAudit.type==="("+parentActualAudit.type+") ∧\n    ("+C.new_literal_witness_extension+")");
  check("complete new literal conclusion exact under definitions",norm(expand(C.new_witness_extension))===norm(C.new_literal_witness_extension));
  check("prior same-witness extension exact prefix",C.new_witness_extension.startsWith(C.prior_witness_extension+" ∧\n")&&parentActual.type.endsWith("("+C.prior_witness_extension+")"));
  const guardPrefix=C.new_witness_extension.slice(0,C.new_witness_extension.indexOf("∃ j base"));
  const priorGuard=C.prior_witness_extension.slice(0,C.prior_witness_extension.indexOf("∃ j base"));
  check("all eight existing returned guards unchanged",guardPrefix===priorGuard&&(guardPrefix.match(/→/g)||[]).length===8);
  check("actual wrapper uses exact prior51 application",actual.proof.includes("P196.Research.LowerLongExitCarryPorts.same_u26_nine_one_fourteen_lower_long_exit_carry_ports "+C.public_arguments.join(" ")));
  check("whole parent retained directly",actual.proof.includes("refine ⟨previous,?_⟩"));
  check("same chosen j base run destructed once",(actual.proof.match(/obtain ⟨j,base,/g)||[]).length===1&&actual.proof.includes("previous.2 headNotEight pTen qEleven uSixteen qTen zeroAt34 lower36 lower37"));
  check("same selected witnesses and all prior fields returned",actual.proof.includes("refine ⟨j,base,after,inner,bound,matchAt,pBase,uBase,backAt,lowAfter,word,run,runU,\n    carries,zeroCase,longResult,shortCases,sixShort,remainingBases,sevenQ,?_,?_⟩"));
  check("base-zero result returned without reconstruction",actual.proof.includes("carries,zeroCase,longResult,shortCases,")&&C.base_zero_branch_retained_verbatim===true);
  const expected=[["same_matched_lower_high_triple_impossible",31],["same_eight_lower_high_exit_next_ports",30],["same_four_lower_exit_next_ports",32]];
  for(const [name,arity] of expected){
    const d=pub.find(x=>x.name===name),a=da.find(x=>x.name==="literal_"+name),m=C.generic_interfaces[name];
    check(name+" exact arity",argumentsOf(d.telescope).length===arity&&argumentsOf(a.telescope).length===arity);
    check(name+" source interface exact",d.telescope===m.telescope&&d.type===m.conclusion);
    check(name+" literal interface exact",a.telescope===m.literal_telescope&&a.type===m.literal_conclusion);
    check(name+" complete definition expansion",norm(expand(d.telescope))===norm(a.telescope)&&norm(expand(d.type))===norm(a.type));
    check(name+" exact literal theorem application",a.proof.includes("("+name+" "+argumentsOf(d.telescope).join(" ")+")"));
    check(name+" explicit interior hypothesis",d.telescope.includes("(room : i + 1 < V)"));
  }
  const mdef=files["candidate/reference/NineMatchedAncestorPorts.lean"],phase=files["candidate/reference/ActualAncestorPhaseClosure.lean"],boundary=files["candidate/reference/UniformOneBoundary.lean"];
  check("exact Matched definition bound",mdef.includes("def Matched (A : Nat → Nat) (V i base : Nat) : Prop :=\n  A i = base + 9 * carry A (V - i) ∧\n  carry A (i + 1) = carry A (V - i)"));
  check("exact lower mismatch definition bound",phase.includes("def LowerMismatch (A : Nat → Nat) (V i : Nat) : Prop :=\n  A i = 9 ∧ carry A (i + 1) = 1 ∧ carry A (V - i) = 0"));
  check("exact upper mismatch definition bound",phase.includes("def UpperMismatch (A : Nat → Nat) (V i : Nat) : Prop :=\n  A i = 9 ∧ carry A (i + 1) = 0 ∧ carry A (V - i) = 1"));
  check("phase supplier retains normal lower upper trichotomy",phase.includes("P (i + 1) = base + nextBase")&&phase.includes("P (i + 1) + 1 = base")&&phase.includes("P (i + 1) = base + 10"));
  check("phase supplier exact explicit base argument",source.includes("same_matched_ancestor_phase_step A P V i base hA room")&&source.includes("same_matched_ancestor_phase_step A P V i 8 hA room")&&source.includes("same_matched_ancestor_phase_step A P V i 4 hA room"));
  check("terminal-room supplier actual header bound",boundary.includes("(hi : i < V) (hA0 : A 0 ≤ 9) (hGrowA : carry A V = 1)\n    (hMatch : Matched A V i base) : i + 1 < V"));
  const eight=pub.find(d=>d.name===expected[1][0]),four=pub.find(d=>d.name===expected[2][0]),impossible=pub.find(d=>d.name===expected[0][0]);
  check("high-triple contradiction retains bounded predecessor and next-U17",impossible.proof.includes("P (i + 1) ≤ base + 10")&&impossible.proof.includes("U (i + 1) ≤ 16")&&impossible.proof.includes("same_high_triple_next_lower"));
  check("base-eight complete three-port conclusion",((eight.type.match(/Matched A V \(i \+ 1\)/g)||[]).length===2)&&eight.type.includes("UpperMismatch A V (i + 1)")&&eight.type.includes("P (i + 1) = 8")&&eight.type.includes("P (i + 1) = 17")&&eight.type.includes("P (i + 1) = 18"));
  check("base-eight matched room derived at next index",eight.proof.includes("matched_terminal_room A V (i + 1) 0 room hHead hGrowA nextMatch")&&eight.proof.includes("matched_terminal_room A V (i + 1) 9 room hHead hGrowA nextMatch"));
  check("base-eight upper room derived by terminal contradiction",eight.proof.includes("by_cases terminal : i + 2 = V")&&eight.proof.includes("rw [terminal,hGrowA] at zero"));
  check("base-four exactly six next alternatives",(four.type.match(/\bP \(i \+ 1\) =/g)||[]).length===6);
  check("base-four next predecessor six values",["4","9","11","12","13","3"].every(v=>four.type.includes("P (i + 1) = "+v+" ∧")));
  check("base-four retains terminal-capable lower mismatch",four.type.includes("LowerMismatch A V (i + 1)")&&!four.type.includes("i + 2 < V"));
  check("base-four retains matched zero",four.type.includes("Matched A V (i + 1) 0"));
  check("base-six only short-exit restriction",C.new_witness_extension.includes("(base = 6 → j ≤ 41)")&&!C.new_witness_extension.includes("base ≠ 6"));
  check("long remaining base set exact",C.new_witness_extension.includes("(41 < j → base = 4 ∨ base = 7 ∨ base = 8)"));
  check("base-seven Q7 exclusion retains two guards",C.new_witness_extension.includes("(41 < j → base = 7 → Q U L j ≠ 7)"));
  check("base-eight Q15 classification retains three guards",C.new_witness_extension.includes("(41 < j → base = 8 → Q U L j = 15 → j + 2 < V"));
  check("base-four classification retains long guard",C.new_witness_extension.includes("(41 < j → base = 4 → carry U (j + 1) = 0"));
  check("all four source axiom queries",pub.every(d=>source.includes("#print axioms "+d.name))&&(source.match(/^#print axioms /gm)||[]).length===4);
  check("all four literal axiom queries",da.every(d=>audit.includes("#print axioms "+d.name))&&(audit.match(/^#print axioms /gm)||[]).length===4);
  const pin=json("candidate/SOURCE_INPUT_BINDINGS.json").bindings;
  for(const [name,b] of Object.entries(pin)){check("exact retained reference "+name,sameFp(fp(files["candidate/reference/"+name]),b));}
  const parentPeer=json("candidate/reference/PARENT_GENUINE_SOURCE_REVIEW.json"),parentSide=json("candidate/reference/PARENT_GENUINE_READBACK.json");
  check("genuine parent approval exact candidate",parentPeer.status==="PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED"&&parentPeer.candidate==="45950fe70eb410ec288389a95c8fab237c1804ee");
  check("genuine parent remains uncompiled",parentPeer.compiled===false&&parentPeer.control_approval===false&&parentPeer.native_calls===0);
  check("genuine parent primary whole sidecar binding",parentSide.source.commit==="e7adf054bdf21f5a6ba7285b5727558cce45eb62"&&parentSide.files.some(x=>x.path==="SOURCE_REVIEW.json"&&sameFp({...x,mode:"100644"},fp(files["candidate/reference/PARENT_GENUINE_SOURCE_REVIEW.json"]))));
  check("fresh genuine parent main and sidecar exact",sameFp(fp(files["candidate/reference/PARENT_GENUINE_SOURCE_REVIEW.json"]),git.fresh_parent_review)&&sameFp(fp(files["candidate/reference/PARENT_GENUINE_READBACK.json"]),git.fresh_parent_readback));
  for(const [prefix,src] of [["ANCESTOR_PHASE","ActualAncestorPhaseClosure.lean"],["BOUNDARY","UniformOneBoundary.lean"]]){
    const report=json("candidate/reference/"+prefix+"_CHECKED_REPORT.json");
    check(prefix+" retained source receipt exact",sameFp(fp(files["candidate/reference/"+src]),report.source)&&report.status==="PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT");
    check(prefix+" saved three-stage object identity",report.stages.length===3&&report.stages.every(s=>s.returncode===0&&s.timed_out===false&&sameFp(s.object,report.object)));
  }
  const failed=json("candidate/reference/CARRIER_FAILED_REPORT.json"),failureScope=json("candidate/reference/CARRIER_FAILED_SCOPE.json");
  check("carrier actual failed stage retained",failed.status==="FAILED"&&failed.stages.length===1&&failed.stages[0].stage==="compile"&&failed.stages[0].timed_out===true&&failed.stages[0].object===null);
  check("carrier failure cause unestablished",failureScope.failure_cause==="UNESTABLISHED"&&failureScope.first_stage.log_binding.bytes===0&&failureScope.outputs.every(x=>x.exists===false));
  check("all four current modules still source-only",JSON.stringify(scope.required_new_compilation_order)===JSON.stringify(["ExistingNeutralBandRunSupplier","LowerFirstExitCarryPorts","LowerLongExitCarryPorts","LowerLongExitAncestorFilter"]));
  check("current scope has no new native or object",scope.native_calls===0&&scope.new_object===null&&scope.new_native_authority===null&&scope.global_pool_admission===false);
  check("no source premise addition or original17 admission",scope.additional_public_premises.length===0&&scope.actual_arguments===51&&scope.original17_composition===false);
  check("no branch closure or cost reset",scope.branch_closure===false&&scope.P196==="UNDECIDED"&&scope.cost_reset===false&&scope.new_charge_seconds==="0");
  check("preserved lower cost ledgers",scope.lower_full_history_lower_bound_seconds==="447.78576110099588"&&scope.lower_comparable_native_seconds==="295.73671175799588"&&scope.historical_first_wrapper_overhead==="UNKNOWN");
  check("separate original153 budget unchanged",scope.original153_separate_ledger.consumed_seconds==="1177.128410577997596"&&scope.original153_separate_ledger.residual_seconds==="22.871589422002404");
  check("author77 retained without executing checker",raw.checks===77&&raw.failed===0&&raw.records.length===77&&raw.records.every(x=>x.status==="PASS"||x.pass===true||x.ok===true));
  const failedChecks=checks.filter(x=>x.status!=="PASS");
  return {schema:1,status:failedChecks.length?"FAIL_INDEPENDENT_CURRENT_DATA":"PASS_INDEPENDENT_CURRENT_DATA",candidate:git.candidate.sha,checks:checks.length,failed:failedChecks.length,records:checks,author_checks_retained_not_rerun:77,native_calls:0,finite_sweeps:0,historical_suites_rerun:0,qualification:"Structural and literal-interface checks accompany a separate full current proof reading; they are not Lean compilation or proof-kernel acceptance."};
}
