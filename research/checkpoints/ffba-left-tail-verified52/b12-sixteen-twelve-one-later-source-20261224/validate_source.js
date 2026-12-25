function validatePacket(files,H){
  const checks=[];const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});};
  const key="RootEightThirteenTwelveSixteenTwelveOneLater.lean",s=files[key];
  const d=JSON.parse(files["dependency_bindings.json"]),f=JSON.parse(files["complete_headers.json"]);
  const core=JSON.parse(files["evidence/accepted514_core.json"]),ins=H.inspectLeanSource(s);
  check("exact current source",H.sha256(s)==="21ca5fb41699527ce171b35a673754b9cecf6244a785005c6f91b1459db025d2");
  check("source byte count",H.utf8(s).length===13869);
  check("eight exact accepted API tuples",d.exact_accepted_api_tuples.length===8);
  check("exact accepted514 core",H.sha256(files["evidence/accepted514_core.json"])==="236f495760932041cca56ded7dfa1f475aa963470c937578cbaa5646d8ef485a");
  check("accepted514 count",core.pairs.length===514);
  check("two direct imports",JSON.stringify(ins.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenTwelveOne","P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeSixPhysical"]));
  check("five declarations",Object.keys(ins.declarations).length===5);
  check("two endpoint audits",ins.audits.length===2&&JSON.stringify(ins.audits)===JSON.stringify(f.audits));
  check("all exact own headers",JSON.stringify(Object.fromEntries(Object.entries(ins.declarations).map(([n,x])=>[n,x.header])))===JSON.stringify(f.all_headers));
  check("Accounting namespace explicitly open",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
  check("bounded resource options retained",s.includes("set_option maxRecDepth 10000")&&s.includes("set_option maxHeartbeats 4000000"));
  check("no proof escape",!/(?:\bsorry\b|\badmit\b|^axiom |native_decide|unsafe|run_tac|evalTactic)/m.test(s));
  const parent=files["support/RootEightThirteenTwelveSixteenTwelveOne.lean"];
  check("exact reviewed parent9de1",H.sha256(parent)==="9de1ed8694889ddb100329ec72ff69e7fc5d7e1c4c1668d6d5415c78abd2f2a4");
  const pi=H.inspectLeanSource(parent),pn="UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_twelve_one";
  check("parent complete public header exact",pi.declarations[pn].header===f.parent_header);
  const extended=f.parent_header.slice(0,-3).replace("theorem returning_phase10_twelve_one_sixteen_twelve_one\n","theorem returning_phase10_twelve_one_sixteen_twelve_one_later\n")+" ∧\n          "+f.append_only_conditional+" :=";
  check("literal75-field header extension",f.current_header===extended);
  check("75 old constructor entries",f.parent_witness_names.length===75);
  check("76 current constructor entries",f.current_witness_names.length===76);
  check("exact old constructor prefix",JSON.stringify(f.current_witness_names.slice(0,75))===JSON.stringify(f.parent_witness_names));
  check("single appended conditional",f.current_witness_names[75]==="hlater1");
  check("same original constructor retained",s.includes("exact ⟨"+f.current_witness_names.join(",")+"⟩"));
  check("one original parent producer call",(s.match(/returning_phase10_twelve_one_sixteen_twelve_one\n      Q h R z hz hrow10 V B htrace/g)||[]).length===1);
  check("same original B and trace raw transport",s.includes("V B hold hB10 hBzero"));
  check("actual same phase12 word",s.includes("Q h (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1) h12"));
  check("same current D12one necessity",s.includes(":= htwelve1 hF16 hd12 hone"));
  check("only Q projection from auxiliary B0",(s.match(/\bB0\b/g)||[]).length===1);
  check("accepted Q-only exclusion invoked once",(s.match(/returning_phase12_two_phase23_six_second_trace Q h P hrow12 h6/g)||[]).length===1);
  check("accepted Q21second10or14 support",s.includes("rcases hnew.2 with ⟨h10,_⟩|⟨h14,_,_⟩ <;> omega"));
  check("existing source state explicit seven branches",s.includes("rcases hs with ⟨h9,_,_,_,_,_⟩|⟨_,_,hr,he,hg,ha⟩|"));
  check("existing later state explicit seven branches",s.includes("rcases hstates with ⟨h3,_,_,_,_,_,_⟩|⟨h3,_,_,_,_,_,_⟩|"));
  check("no new scalar row definition",!/(?:def|abbrev)\s+\w+/.test(s));
  check("same actual source state projection",s.includes("hlater.2.2.2.1 hB10 hBzero"));
  check("same actual later state projection",s.includes("hlater.2.2.2.2.1 hports.2.2.2"));
  check("same actual bounded Q19 projection",s.includes("rcases htrace15 with ⟨_,_,h19,_⟩")&&s.includes("rcases h19 with ⟨h18,_,_⟩")&&s.includes("rcases h18 with ⟨_,_,hQ19,_⟩"));
  check("reverse-one outlet nil boundary",s.includes("have hbad : (0:Nat)=1 :=")&&s.includes("[List.reverse_nil,exitCarry]"));
  check("actual bounded reverse carry",s.includes("exit_bound Y.reverse 0 (by decide)")&&s.includes("(fun y hy => hY y (List.mem_reverse.mp hy))"));
  check("folded actual quotient identity",s.includes("have hq : (x+exitCarry Y.reverse 0)/10=1 :="));
  check("Q19 third lower bound from same tail",s.includes("(Q 19).tail.tail htail hlate.1"));
  check("both Q19 nil and singleton bound branches retained",s.includes("[hword,List.tail_nil,List.not_mem_nil]")&&s.includes("[hword,List.tail_cons,List.tail_nil,List.not_mem_nil]"));
  check("exact two later alternatives",s.includes("(Q 22).tail.headD 0=0 ∧ (Q 23).headD 0=6")&&s.includes("(Q 22).tail.headD 0=1 ∧ (Q 23).headD 0=7"));
  for(const row of d.source_snapshots){
    const t=files[row.path];check("snapshot hash "+row.module,H.sha256(t)===row.source_sha256);
    check("snapshot bytes "+row.module,H.utf8(t).length===row.utf8_bytes);
    if(row.accepted_tuple){
      const actual=core.pairs.find(x=>x.module===row.module);
      check("accepted tuple "+row.module,JSON.stringify(actual)===JSON.stringify(row.accepted_tuple));
      check("accepted source "+row.module,actual.source_sha256===H.sha256(t));
      check("accepted import API "+row.module,JSON.stringify(H.inspectLeanSource(t).imports)===JSON.stringify(actual.imports));
    }
  }
  for(const [name,a] of Object.entries(d.api_headers)){
    check("accepted complete public API "+name,H.inspectLeanSource(files[a.path]).declarations[name].header===a.header);
  }
  const raw=files["support/RootEightPhaseFifteenTwelveOneSecond.lean"];
  check("source-state accepted10/0 row",raw.includes("(10,0,1,7,0,5)"));
  check("later accepted following-zero row",raw.includes("(5,0,11,9,1,9,6)"));
  check("later accepted following-one alternatives",raw.includes("(5,1,12,10,0,0,6)")&&raw.includes("(5,1,12,10,1,1,7)"));
  const edges=files["support/RootEightPhaseTwentyThreeSixEdges.lean"];
  check("accepted phase21 same-word support",edges.includes("A.tail.headD 0=10")&&edges.includes("A.tail.headD 0=14")&&edges.includes("abbrev PhaseTwentyOneSixSecondState"));
  const acceptedPhysical=files["support/RootEightPhaseFifteenTwelveOneSecondPhysical.lean"];
  check("accepted Q19 bounded projection precedent",acceptedPhysical.includes("rcases h19 with ⟨h18,h20,h19heads⟩")&&acceptedPhysical.includes("rcases h18 with ⟨hU,he18,hA,_,hmap18,hWform,_,_,_⟩")&&acceptedPhysical.includes("hUbound hA hWbound"));
  const review=JSON.parse(files["adopted_reviews/twelve_one_tail_review.json"]);
  check("exact parent full review",H.sha256(files["adopted_reviews/twelve_one_tail_review.json"])==="0c4c907f6a681bd7f06cb48668ed16c01d4ea271d3f0fee62b81d3289af76f14");
  check("parent review exact target",review.target.source_sha256===H.sha256(parent));
  check("parent review static-only PASS",review.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API"&&review.native_status==="PENDING");
  check("current carry repair review adopted",H.sha256(files["adopted_reviews/current_carry_successors_root_review.json"])==="4a169c16e593513d0ba5e90ba6dd3cf63c9c21df8222f273f84698ee7cbc1e8d");
  check("no new native or enumeration claim",Object.values(d.execution).every(x=>x===0));
  return {schema:"p196-source-author-text-api-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,scope:"V8 text/hash/API metadata validation only; no Lean/Python/native/proof/intake/object/enumeration execution."};
}
