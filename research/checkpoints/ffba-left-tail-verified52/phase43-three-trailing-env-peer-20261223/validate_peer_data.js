function validatePeerData(author,H,D,meta) {
  const checks=[]; const check=(name,pass)=>checks.push({name,pass:!!pass});
  const parse=p=>JSON.parse(author[p]);
  const s=author["RootEightPhaseFortyThreeThreeTrailingSources.lean"];
  const manifest=parse("manifest.json"),deps=parse("dependency_bindings.json");
  const apis=parse("api_contracts.json"),headers=parse("complete_headers.json");
  const definitions=parse("complete_definitions.json"),registry=parse("endpoint_registry.json");
  const core=parse("accepted607/core607.json"),cm=new Map(core.pairs.map(x=>[x.module,x]));
  check("subject source SHA",H.sha256(s)==="63b41f818ae133e97c1f0257776480786b37294cd1f89c4ecc56c6d5844ef14f");
  check("subject source bytes",H.utf8(s).length===14456);
  check("subject Git blob",H.gitBlobOfText(s,H.utf8)==="7a129f27df6c0841cbe677376d391def19f7c80d");
  check("author commit exact",meta.commit.sha==="945e1c7f4e0379ab7f3a834bef38c6c52933f3c9");
  check("author tree exact",meta.commit.commit.tree.sha==="30523e5caad16eac3094836410849bbf5a394ed0");
  check("sole previously reviewed parent",meta.commit.parents.length===1&&meta.commit.parents[0].sha==="4774ff72816b383cf1213beadb0e95cbee093197");
  check("only62 author additions",meta.commit.files.length===62&&meta.commit.files.every(x=>x.status==="added"));
  check("62 full fresh author readbacks",meta.readbacks.length===62&&meta.readbacks.every(x=>x.status==="fulfilled"&&x.pass));
  check("author total bytes853082",Object.values(author).reduce((n,t)=>n+H.utf8(t).length,0)===853082);
  const expected=[...manifest.files,{path:"manifest.json",sha256:"b3e74450db526a7aaf2d078c1e243e996320fc6f0d55b1b96c958908bc28ebdd",bytes:H.utf8(author["manifest.json"]).length}];
  for(const row of expected){
    const t=author[row.path],path=meta.prefix+"/"+row.path;
    check(row.path+" full exact SHA",typeof t==="string"&&H.sha256(t)===row.sha256);
    check(row.path+" exact byte count",typeof t==="string"&&H.utf8(t).length===row.bytes);
    check(row.path+" actual commit blob",typeof t==="string"&&meta.commit.files.some(x=>x.filename===path&&x.sha===H.gitBlobOfText(t,H.utf8)));
    check(row.path+" fresh current content",meta.readbacks.some(x=>x.path===row.path&&x.pass));
  }
  check("core607 SHA fixed",H.sha256(author["accepted607/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
  check("607 unique accepted pairs",core.accepted_count===607&&core.pairs.length===607&&cm.size===607);
  check("original544 failed gate retained",core.original544_whole_gate_passed===false);
  check("new source not accepted",!cm.has(registry.module));
  check("23 full suppliers",deps.sources.length===23);
  check("19 accepted suppliers",deps.sources.filter(x=>x.accepted_tuple).length===19);
  check("four pending suppliers",deps.sources.filter(x=>!x.accepted_tuple).length===4);
  for(const x of deps.sources){
    const path="support/"+x.module.replaceAll(".","/")+".lean",t=author[path];
    check(x.module+" full supplier text",typeof t==="string");
    check(x.module+" supplier SHA",typeof t==="string"&&H.sha256(t)===x.sha256);
    check(x.module+" supplier bytes",typeof t==="string"&&H.utf8(t).length===x.utf8_bytes);
    check(x.module+" supplier Git",typeof t==="string"&&H.gitBlobOfText(t,H.utf8)===x.git_blob);
    if(x.accepted_tuple){
      const c=cm.get(x.module);
      check(x.module+" exact source/object tuple",c&&c.module===x.accepted_tuple.module&&c.source_sha256===x.sha256&&c.source_sha256===x.accepted_tuple.source_sha256&&c.object_sha256===x.accepted_tuple.object_sha256);
      check(x.module+" ordered imports unchanged",c&&JSON.stringify(c.imports)===JSON.stringify(x.accepted_tuple.imports));
      check(x.module+" accepted status",x.status==="ACCEPTED_IN_EXACT607");
      if(typeof x.ordered_index==="number")check(x.module+" declared ordered core position",core.pairs[x.ordered_index]?.module===x.module);
    }else{
      check(x.module+" absent from accepted core",!cm.has(x.module));
      check(x.module+" source-only status",x.status.includes("SOURCE_ONLY")&&x.status.includes("PENDING"));
    }
  }
  check("44 complete contracts",apis.length===44);
  for(const a of apis){
    const dep=deps.sources.find(x=>x.module===a.module),t=author["support/"+a.module.replaceAll(".","/")+".lean"];
    check(a.name+" defining source hash",dep&&dep.sha256===a.source_sha256);
    check(a.name+" defining source Git",dep&&dep.git_blob===a.source_git_blob);
    check(a.name+" exact complete source span",typeof t==="string"&&t.includes(a.full_text));
    if(a.kind==="header")check(a.name+" complete header",D(t,a.name,"header")===a.full_text);
    else if(a.kind==="definition")check(a.name+" complete equation or assignment definition",/^(?:def|abbrev) /.test(a.full_text)&&t.includes(a.full_text));
    else if(a.kind==="body"||a.kind==="theorem")check(a.name+" complete theorem header and exact body span",a.full_text.startsWith(D(t,a.name,"header"))&&t.includes(a.full_text));
    else check(a.name+" macro complete",a.kind==="macro"&&a.full_text.startsWith('macro "'));
  }
  check("all40 inherited contracts byte-identical",meta.previous_apis.length===40&&meta.previous_apis.every(a=>apis.some(b=>b.module===a.module&&b.name===a.name&&b.full_text===a.full_text)));
  check("all8 complete own headers",Object.keys(headers).length===8);
  for(const [qualified,h]of Object.entries(headers)){
    const name=qualified.split(".").at(-1),text=typeof h==="string"?h:(h.header||h.full_text);
    check(name+" exact complete own header",D(s,name,"header")===text);
    check(name+" correct namespace",qualified.startsWith("UniformCapLeftTailDynamics.PhaseFortyThreeThreeTrailingSources."));
  }
  check("8 own proof bodies",(s.match(/^(?:private )?theorem /gm)||[]).length===8);
  check("5 private bodies",(s.match(/^private theorem /gm)||[]).length===5);
  check("3 complete definitions",definitions.length===3);
  for(const d of definitions)check(d.name+" exact definition",D(s,d.name,"body")===d.full_text);
  check("3 endpoint declarations",registry.endpoints.length===3&&registry.expected_in_module_audits===3&&registry.actual_native_audits===0);
  check("registry exact source pins",registry.source_sha256===H.sha256(s)&&registry.source_git_blob===H.gitBlobOfText(s,H.utf8)&&registry.source_bytes===H.utf8(s).length);
  const audits=[...s.matchAll(/^#print axioms ([A-Za-z0-9_]+)$/gm)].map(x=>x[1]);
  check("three exact audit commands",JSON.stringify(audits)===JSON.stringify(registry.endpoints.map(x=>x.name.split(".").at(-1))));
  for(const ep of registry.endpoints)check(ep.name+" complete registry header",D(s,ep.name.split(".").at(-1),"header")===ep.header);
  const prior=parse("prior_result_preservation.json");
  check("old12 new13 fields",prior.old_predicate_count===12&&prior.new_predicate_count===13);
  check("old full header matches reviewed86d",D(author["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeThreeFiveFollowing.lean"],"returning_phase43_three_five_following","header")===prior.old_header);
  check("new complete header exact",D(s,"returning_phase43_three_trailing_sources","header")===prior.new_header);
  check("literal prior result prefix",prior.old_header.slice(prior.old_header.indexOf("    Head12CompleteTrace"),-3)+" ∧ ThreeTrailingTrace Q :="===prior.new_header.slice(prior.new_header.indexOf("    Head12CompleteTrace")));
  check("literal old constructor prefix",s.includes("exact ⟨hHead12,h50,h47,hSix,hThree,hSixRows,hActual,hLater,hHeads,\n    hSeven,hSame,hFollowing,hnew⟩"));
  check("same four literal physical tails",D(s,"ThreeTrailingTrace","body").includes("Phase50TrailingSources (Q 49).tail (Q 50).tail")&&D(s,"ThreeTrailingTrace","body").includes("Phase52TrailingSources (Q 51).tail (Q 52).tail"));
  check("actual J producer reused",s.includes("J Y S hJ hY hJf hYword hmap52"));
  check("actual phase49 tail reused",s.includes("(z::R) X J hD hX hDf hXword hmap50"));
  check("actual forward reset from complete trace",s.includes("using h49fold")&&s.includes("hHead12.2.2.2.2.2.1"));
  check("original complete terminal16 returned",D(s,"phase50_complete_trailing_sources","header").includes("phase50SevenResidual X 15=J++[16] ∧"));
  check("original complete terminal10 returned",D(s,"phase52_complete_trailing_sources","header").includes("phase52FifteenResidual Y=S++[10] ∧"));
  check("true phase50 prefix reverse inlet",D(s,"Phase50TrailingSources","body").includes("aligned P 0 (d/10)"));
  check("true phase52 prefix reverse inlet",D(s,"Phase52TrailingSources","body").includes("aligned P 0 ((j+1)/10)"));
  check("phase50 actual prefix/full carries",D(s,"Phase50TrailingSources","body").includes("exitCarry P 0=1")&&D(s,"Phase50TrailingSources","body").includes("exitCarry X 1=1"));
  check("phase52 actual prefix/full carries",D(s,"Phase52TrailingSources","body").includes("exitCarry P 0=1")&&D(s,"Phase52TrailingSources","body").includes("exitCarry Y 1=1"));
  check("complete generic target append",D(s,"residual_last_cell","header").includes("=T++[terminal]"));
  check("correct final-cell formula",D(s,"residual_last_cell","header").includes("pad+(a+high)%10=terminal"));
  check("accepted Std append call pattern present",s.includes("(l₁' := [pad]) (l₂' := [(a+high)%10]) hlen"));
  check("full accepted standard-call evidence",apis.some(x=>x.name==="phase46_fourteen_prefix"&&x.kind==="body"&&x.full_text.includes("List.zipWith_append")));
  check("no assumed nonempty snoc prefixes",!D(s,"Phase50TrailingSources","body").includes("P≠[]")&&!D(s,"Phase52TrailingSources","body").includes("P≠[]"));
  check("J nil excluded by actual port",D(s,"phase52_complete_trailing_sources","body").includes("have hbad : (0:Nat)=1"));
  check("D nil excluded by terminal16",D(s,"phase50_complete_trailing_sources","body").includes("have hbad : (14:Nat)=16"));
  check("original scope intact",prior.new_header.includes("(h : ReturningLeftCap 0 Q)")&&prior.new_header.includes("(hk3 : (Q 43).tail.headD 0=3)"));
  check("direct import exact",s.startsWith("import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeFiveFollowing\n"));
  check("one direct import",(s.match(/^import /gm)||[]).length===1);
  for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])check(line,s.includes(line));
  check("no proof bypass",!/\b(sorry|admit|native_decide|unsafe)\b/.test(s));
  check("no unsupported tactic",!s.includes("by_contra"));
  const old=author["history/unexecuted_d789_source.lean.txt"];
  check("historical d789 exact SHA",H.sha256(old)==="d789c9797185765a9fa73d49491fd411284b77684f2c01ba559e84215a6a26fe");
  check("whole-source inverse for binder rename",s.replace(/\bheadpad\b/g,"first")===old);
  check("typed intermediate exact inverse",meta.history_delta.exact_inverse===true);
  check("unexecuted author history accurately stated",parse("history/author_preflight.json").observed_compiler_failure===false&&parse("history/author_preflight.json").native_calls===0);
  for(const peer of deps.pending_parent_reviews)check("full adopted parent peer "+peer.path,H.sha256(author[peer.path])===peer.review_sha256);
  check("previous86d full peer exact",H.sha256(author["adopted_five_following/env_peer.json"])==="3c6d4f563d5c77ffe10073dd1fdf8d1c89a6a582bd02a9195a94f5f94bf5a11c");
  check("previous878d full peer exact",H.sha256(author["adopted_same_j/env_peer.json"])==="3e7e9ffa9089cd5d7a38b3a5d650b6a27948b47e7c50c3b5414c9da891666dff");
  check("author231 check report remains PASS",parse("checks.json").status==="PASS_DATA_ONLY"&&parse("checks.json").checks_count===231&&parse("checks.json").checks.every(x=>x.pass));
  check("author-time Root peer owner preserved",manifest.independent_peer_owner==="root");
  check("current delegated reviewer Env recorded separately",meta.current_reviewer==="environment_recovery"&&meta.assigned_by==="root");
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-independent-source-data-validation/v1",status:failed.length?"FAIL":"PASS",checks:checks.length,failures:failed,results:checks,execution:"Pure V8 source/hash/schema checks only. No native import, compiler, checker, object/archive, proof/acceptance replay, scalar enumeration, ref, or runtime operation."};
}