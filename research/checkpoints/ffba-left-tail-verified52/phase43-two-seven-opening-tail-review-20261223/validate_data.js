function validate(input) {
  const checks=[];
  function check(name,ok,details){checks.push({name,pass:!!ok,...(details===undefined?{}:{details})});}
  const docs=input.documents, manifest=JSON.parse(docs["manifest.json"]), binding=input.publication_binding, actual=input.actual_commit;
  const source=docs["RootEightPhaseFortyThreeTwoSevenOpening.lean"], info=inspectLeanSource(source);
  const dependency=JSON.parse(docs["dependency_bindings.json"]), core=JSON.parse(docs["authority/core605.json"]);
  const headers=JSON.parse(docs["complete_headers.json"]), definitions=JSON.parse(docs["complete_definitions.json"]);
  const apis=JSON.parse(docs["api_contracts.json"]), registry=JSON.parse(docs["registry.json"]);
  const norm=s=>s.replace(/\s+/g,"");
  const pin=s=>({sha256:sha256(s),bytes:utf8(s).length,git_blob:gitBlobOfText(s,utf8)});
  function fullDefinition(s,name) {
    const lines=s.split("\n"), start=lines.findIndex(x=>new RegExp("^(?:def|abbrev) "+name+"\\b").test(x));
    if(start<0)return null;
    let end=start+1;
    for(;end<lines.length;end++)if(/^(?:\/--|\/-!|private theorem |theorem |def |abbrev |macro |namespace |end |#)/.test(lines[end]))break;
    return lines.slice(start,end).join("\n").trimEnd();
  }
  function conjuncts(s) {
    let depth=0,start=0,out=[];
    for(let i=0;i<s.length;i++){const c=s[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(c==="∧"&&depth===0){out.push(s.slice(start,i).trim());start=i+1;}}
    out.push(s.slice(start).trim());return out;
  }
  const sha="1e4381288b750a44560958ff7afcdbf930ace8d64db4915a0a44eec044e35bd8";
  check("exact subject source",JSON.stringify(pin(source))===JSON.stringify({sha256:sha,bytes:12639,git_blob:"354a47cb11033bf3d8033ba5ede0124c8a0fd4c6"}));
  check("source manifest identity",manifest.source.sha256===sha&&manifest.source.bytes===12639&&manifest.source.git_blob===pin(source).git_blob);
  check("author file count",Object.keys(docs).length===41&&manifest.files.length===40&&binding.files.length===41);
  check("author total bytes",Object.values(docs).reduce((n,s)=>n+utf8(s).length,0)===648868);
  check("manifest hash",sha256(docs["manifest.json"])==="ff26d50c8184f753529a9807a2adc85a6ff5415846f2fe7b5bed5bff7c4702b1");
  check("binding hash",sha256(input.publication_binding_text)==="03bf766c35da9cb883cc4f884d973096ba5ccffa66353b4975e7bc6b4d9f739a");
  check("actual commit",actual.sha===binding.commit&&actual.sha==="560bbf2e30e5fd80caa1122ce32beff762ea6100");
  check("actual tree",actual.tree===binding.tree&&actual.tree==="2cbd1f1590f1be197db84c71713f873bbb0859c1");
  check("actual sole parent",actual.parents.length===1&&actual.parents[0]===manifest.publication_parent&&JSON.stringify(actual.parents)===JSON.stringify(binding.parents));
  check("actual added-only scope",actual.files.length===41&&actual.files.every(x=>x.status==="added"&&x.filename.startsWith(binding.prefix+"/")));
  const actualRows=new Map(actual.files.map(x=>[x.filename,x]));
  for(const row of binding.files) {
    const text=docs[row.relative], p=typeof text==="string"?pin(text):{};
    check("full author content: "+row.relative,p.sha256===row.sha256&&p.bytes===row.bytes&&p.git_blob===row.git_blob);
    check("actual Git leaf: "+row.relative,row.path===binding.prefix+"/"+row.relative&&actualRows.get(row.path)?.sha===row.git_blob);
    if(row.relative!=="manifest.json"){
      const m=manifest.files.find(x=>x.path===row.relative);
      check("manifest row: "+row.relative,!!m&&m.sha256===row.sha256&&m.git_blob===row.git_blob&&m.bytes===row.bytes);
    }
  }
  check("direct imports unchanged",JSON.stringify(info.imports)===JSON.stringify(dependency.direct_imports)&&info.imports.length===2);
  check("seven full headers",headers.length===7&&Object.keys(info.declarations).length===7);
  for(const row of headers){check("full theorem header: "+row.short_name,info.declarations[row.name]?.header===row.header&&sha256(row.header)===row.header_sha256);}
  check("four complete definitions",definitions.length===4);
  for(const row of definitions){check("complete definition: "+row.short_name,fullDefinition(source,row.short_name)===row.text&&sha256(row.text)===row.sha256);}
  check("three public endpoints",registry.endpoints.length===3&&info.audits.length===3);
  check("exact public audit order",JSON.stringify(info.audits)===JSON.stringify(registry.endpoints.map(x=>x.name)));
  for(const ep of registry.endpoints)check("registry full type: "+ep.name,ep.header===info.declarations[ep.name]?.header&&ep.private===false);
  check("resource options unchanged",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
  check("no proof holes or introduced axioms",!/\b(?:sorry|admit)\b|^axiom\s/m.test(source));
  check("no by_contra or registered simprocs in rw",!/\bby_contra\b/.test(source)&&!/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Mod|Div|Add)/s.test(source));
  check("no generic filter dependency",!source.includes("FortyNineFiftyTwo")&&!source.includes("01c841"));
  const support=new Map(dependency.support_sources.map(x=>[x.module,x])), accepted=new Map(core.pairs.map(x=>[x.module,x]));
  check("historical core identity",core.accepted_count===605&&core.pairs.length===605&&sha256(docs["authority/core605.json"])==="f9c771457b7aaf543c5b2cad0375943b38c243889f9934631cfb727b540f9c19");
  check("fifteen full supports",support.size===15);
  let acceptedCount=0,pendingCount=0;
  for(const row of support.values()){
    const text=docs[row.path], p=pin(text);
    check("full supplier bytes: "+row.module,p.sha256===row.sha256&&p.bytes===row.bytes&&p.git_blob===row.git_blob);
    if(row.status==="ACCEPTED_ORIGINAL_NO_REPLAY"){
      acceptedCount++;const t=accepted.get(row.module);
      check("accepted exact tuple: "+row.module,!!t&&t.module===row.accepted605_tuple?.module&&t.object_sha256===row.accepted605_tuple?.object_sha256&&t.source_sha256===row.accepted605_tuple?.source_sha256&&JSON.stringify(t.imports)===JSON.stringify(row.accepted605_tuple?.imports)&&t.source_sha256===row.sha256);
      check("accepted import order: "+row.module,JSON.stringify(inspectLeanSource(text).imports)===JSON.stringify(t?.imports));
    }else{
      pendingCount++;
      check("pending source not accepted: "+row.module,row.status==="SOURCE_ONLY_NATIVE_PENDING"&&row.accepted605_tuple===null&&!accepted.has(row.module)&&dependency.pending_modules.includes(row.module));
    }
  }
  check("accepted versus pending support counts",acceptedCount===12&&pendingCount===3);
  check("thirty complete APIs",apis.length===30);
  for(const api of apis){
    const row=support.get(api.module), text=docs[row?.path];
    check("API source identity: "+api.name,!!row&&row.sha256===api.source_sha256&&row.git_blob===api.source_git_blob);
    check("API contract hash: "+api.name,sha256(api.text)===api.text_sha256);
    if(api.kind==="theorem"){
      const ds=Object.entries(inspectLeanSource(text).declarations).filter(([n])=>n.endsWith("."+api.name));
      check("full supplier theorem: "+api.name,ds.length===1&&ds[0][1].header===api.text);
    }else check("full supplier definition: "+api.name,fullDefinition(text,api.name)===api.text);
  }
  const byName=Object.fromEntries(apis.map(x=>[x.name,x]));
  const defBody=name=>byName[name].text.split(":=").slice(1).join(":=").trim();
  const openingFields=conjuncts(defBody("TwoOpeningRefinedTrace"));
  check("opening field7 actual ports",openingFields.length===8&&norm(openingFields[6])===norm("TwoOpeningPorts (Q 43).tail (Q 45).tail"));
  check("opening field6 complete actual source",openingFields[5]==="TwoActualTrace Q");
  const portFields=conjuncts(defBody("TwoOpeningPorts"));
  check("opening port3 same-W formula",portFields.length===4&&norm(portFields[2])===norm("U.tail.headD 0=2*K.tail.headD 0+exitCarry K.tail.tail.reverse 0+4"));
  const laterHeader=byName.returning_phase43_two_later_heads.text;
  const laterReturn=laterHeader.slice(laterHeader.indexOf("Head12CompleteTrace Q")).replace(/\s*:=\s*$/,"");
  const laterAlias=definitions.find(x=>x.short_name==="TwoLaterCompleteTrace").text.split(":=").slice(1).join(":=").trim();
  check("entire later parent result preserved",norm(laterReturn)===norm(laterAlias));
  const laterFields=conjuncts(laterAlias);
  check("later field7 complete same-word source",laterFields.length===8&&laterFields[6]==="TwoLaterActualTrace Q");
  check("later field8 actual head/carry table",norm(laterFields[7])===norm("TwoLaterRows (exitCarry (Q 47).tail.reverse 1) ((Q 47).headD 0) ((Q 48).headD 0) ((Q 49).headD 0) (exitCarry (Q 49).tail.reverse 0)"));
  const actualLater=defBody("TwoLaterActualTrace");
  const actualLaterFields=conjuncts(actualLater.slice(actualLater.indexOf(",")+1));
  check("fifteen later witness fields",actualLaterFields.length===15);
  check("literal same L U W",["Q 43=6::2::L","TwoFollowingSources (2::L) U","U=7::W","Q 45=8::U"].every((x,i)=>norm(actualLaterFields[i])===norm(x)));
  check("true W forward0/reverse1",norm(actualLaterFields[6])===norm("exitCarry W 0=1")&&norm(actualLaterFields[7])===norm("exitCarry W.reverse 1=0"));
  check("literal phase46 raw source",norm(actualLaterFields[12])===norm("SixPhase46Sources W V (Q 47) 1 0"));
  check("literal phase48 raw source",norm(actualLaterFields[13])===norm("SixPhase48Sources (Q 47).tail (Q 48) (Q 49) 1 0"));
  const phase46=defBody("SixPhase46Sources"), phase46Fields=conjuncts(phase46.slice(phase46.indexOf(",")+1));
  check("ten phase46 fields",phase46Fields.length===10);
  check("actual aligned low0/high1",norm(phase46Fields[0])===norm("N=N152CarrySeparation.NeutralRunInverse.aligned W 0 1"));
  check("complete residual and nonempty target boundary",norm(phase46Fields[5])===norm("Z=sixPhase46Residual N c d")&&norm(phase46Fields[7])===norm("2≤Z.length")&&norm(phase46Fields[8])===norm("Z.length=W.length+1"));
  check("full phase46 terminal expression",byName.sixPhase46Residual.text.includes("digits N 1++[4+exitCarry N 1]")&&byName.sixPhase46Residual.text.includes("(2+2*c+d+exitCarry N.reverse 1)"));
  const early=defBody("EarlyTwoSources"), eindex=early.indexOf("∃ a P n D,");
  const eouter=conjuncts(early.slice(0,eindex).trim().replace(/∧\s*$/,"")), einner=conjuncts(early.slice(eindex+"∃ a P n D,".length));
  check("early constructor outer12 inner9",eouter.length===12&&einner.length===9);
  check("neutral true inlet retained",norm(einner[6])===norm("D=N152CarrySeparation.NeutralRunInverse.aligned P (a/10) 1"));
  check("both earlier terminal words retained",norm(eouter[0])===norm("phase40AfterEleven B=C++[10]")&&norm(eouter[1])===norm("phase42AfterTen N=L++[4]"));
  const newBody=definitions.find(x=>x.short_name==="TwoSevenOpeningTrace").text.split(":=").slice(1).join(":=").trim(), newFields=conjuncts(newBody);
  check("complete two parents are first two fields",newFields.length===8&&newFields[0]==="TwoOpeningRefinedTrace Q"&&newFields[1]==="TwoLaterCompleteTrace Q");
  check("physical source keeps explicit head7",headers.filter(x=>x.short_name.startsWith("returning_")).every(x=>x.header.includes("(h49 : (Q 49).headD 0=7)")));
  check("raw preserves full phase46 source first",headers.find(x=>x.short_name==="phase46_seven_low_suffix_opening").header.includes("SixPhase46Sources W V A 1 0 ∧"));
  check("same Q43 transport between independently obtained L witnesses",source.includes("simpa only [h43old,List.tail_cons] using hLphysical"));
  check("actual Q45 W transport",source.includes("simpa only [h45,hUword,List.tail_cons] using hraw.2.2"));
  check("actual Q41 Q42 earlier rows transport",source.includes("simpa only [h41old,h42old,h43old,hCword,hNword,"));
  const continuation=docs[support.get("P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveTwoSecondNineContinuation").path];
  check("accepted caller supports nested Q37 projection",continuation.includes("hprior.1.2.1.2.2.1 hp56")&&source.includes("ht.1.2.1.2.2.1 ht.2.2.2.2.1 hk2 h49"));
  const continuationFields=conjuncts(defBody("SecondNineContinuationTrace"));
  check("continuation field5 p5/6",norm(continuationFields[4])===norm("((Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)"));
  check("original phase12 full word retained",headers.at(-1).header.includes("(hrow12 : Q 12=P++[2])")&&headers.at(-1).header.includes("SecondNineContinuationTrace Q ∧ TwoSevenOpeningTrace Q"));
  check("explicit reverse bounds avoid simp-order issue",(source.match(/List\.mem_reverse\.mp hx/g)||[]).length===2);
  check("no source edit requested",input.semantic_review.result==="PASS_NO_SOURCE_CORRECTION");
  check("seven independent new body findings",input.semantic_review.proof_reviews.length===7&&input.semantic_review.independence.reviewer_authored_subject_bodies===0);
  check("dependency authorship disclosed",input.semantic_review.independence.reviewer_authored_prior_modules.length===2);
  for(const review of dependency.adopted_reviews){
    const text=docs[review.file], r=JSON.parse(text);
    check("full adopted peer: "+review.subject,sha256(text)===review.sha256&&r.status.startsWith("PASS"));
  }
  const prior37=JSON.parse(docs["adopted_peers/two_sources_root_peer.json"]), priorLater=JSON.parse(docs["adopted_peers/later_root_peer.json"]), priorOpen=JSON.parse(docs["adopted_peers/opening_env_peer.json"]);
  check("independent Root authority for Tail producer",prior37.reviewer==="Root"&&prior37.independence.author==="left_tail_research"&&prior37.subject.sha256==="37a08100f4c558a62fc98ea9e8820ab852485af44a7fc193bbef9f60884fe47b");
  check("independent Root authority for Tail later module",priorLater.reviewer==="Root"&&priorLater.independence.author==="left_tail_research"&&priorLater.subject.sha256==="4fb01b5cb2483f0df269033ed12b14ab724db14f9a9b4bb606cc2bff9fbe89f7");
  check("independent Env authority for Root opening",priorOpen.author==="Root"&&priorOpen.reviewer==="environment_recovery"&&priorOpen.subject.sha256==="c1c05c170776ade231bb15ee7afbe0eae86839f12e7e5a9e00fdb2ad15c4a653");
  check("current607 adoption distinguished from605 tuple core",priorLater.foundations.accepted_count===607&&priorLater.foundations.core_sha256===dependency.source_context.reported_core_sha256&&dependency.historical_tuple_authority.count===605);
  const receipt=JSON.parse(docs["accepted604/receipt.json"]),raw=dependency.accepted_raw_604;
  check("genuine604 source/object identity",receipt.source_sha256===raw.source_sha256&&receipt.olean_sha256===raw.object_sha256&&sha256(docs["accepted604/receipt.json"])===raw.original_receipt_sha256);
  check("original604 successful compile and same-object checker",receipt.passed===true&&receipt.source_unchanged===true&&receipt.steps.length===2&&receipt.steps.every(x=>x.exit_code===0));
  check("original604 audit record retained",receipt.axiom_audit_passed===true&&Object.keys(receipt.axioms).length===4);
  const graph=new Map(core.pairs.map(x=>[x.module,x.imports]));
  for(const row of support.values())if(row.status==="SOURCE_ONLY_NATIVE_PENDING")graph.set(row.module,inspectLeanSource(docs[row.path]).imports);
  const seen=new Set(),missing=new Set(),external=new Set();
  function visit(m){if(seen.has(m))return;if(!m.startsWith("P196.")){external.add(m);return;}if(!graph.has(m)){missing.add(m);return;}seen.add(m);for(const n of graph.get(m))visit(n);}
  for(const m of info.imports)visit(m);
  check("complete accepted/pending reachability",missing.size===0&&seen.size===273&&[...seen].filter(x=>accepted.has(x)).length===270);
  check("exact pending dependency set",JSON.stringify([...seen].filter(x=>!accepted.has(x)).sort())===JSON.stringify(dependency.pending_modules.slice().sort()));
  check("external import boundary",JSON.stringify([...external].sort())===JSON.stringify(["Init","Init.Data.List.Nat.TakeDrop","Lean.PrivateName","Std"]));
  check("all new sources remain native pending",binding.native_status==="OWN_AND_TRANSITIVE_PENDING_ROOT_ONLY"&&binding.pending_sources.length===3);
  check("author validation is only adopted metadata",JSON.parse(docs["author_validation.json"]).checks===357&&input.author_validator_rerun===false);
  check("reviewer execution boundary",["compiler_calls","checker_calls","accepted_replays","object_reads","archive_reads","scalar_enumeration_calls"].every(k=>input.execution[k]===0));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-independent-static-validation/v1",status:failed.length?"FAIL":"PASS",checks:checks.length,passed:checks.length-failed.length,failed,records:checks,source_sha256:sha,full_author_files:41,full_supplier_sources:15,accepted_tuple_sources:12,pending_sources:3,complete_APIs:30,theorem_bodies:7,public_endpoints:3,definitions:4,reachable_accepted:270,reachable_pending:3,execution_context:"CLOUD_V8_TEXT_HASH_SCHEMA_ONLY",compiler_calls:0,checker_calls:0,object_reads:0,archive_reads:0,scalar_enumeration_calls:0,accepted_replays:0};
}

