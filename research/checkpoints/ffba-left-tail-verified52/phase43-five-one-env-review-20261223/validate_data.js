function validate(input,H) {
  const checks=[];
  const ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const hash=t=>H.sha256(t),size=t=>H.utf8(t).length,blob=t=>H.gitBlobOfText(t,H.utf8);
  const f=input.author_files,b=input.author_binding,d=JSON.parse(f["dependency_bindings.json"]),ctx=JSON.parse(f["author_context.json"]);
  const man=JSON.parse(f["manifest.json"]),reg=JSON.parse(f["endpoint_registry.json"]),headers=JSON.parse(f["complete_headers.json"]);
  const source=f["RootEightPhaseFortyThreeFiveOneSources.lean"],api=JSON.parse(f["api_contracts.json"]);
  const chain=input.commit_chain,current=chain[0],parent=chain[1],ancestor=chain.at(-1);
  ck("subject fixed SHA256",hash(source)==="1ea4c9605c99fea852386d3205d4c3ba2eef5b66971025ffb20c8bd0833be848");
  ck("subject fixed UTF8 bytes",size(source)===13796);
  ck("subject fixed Git blob",blob(source)==="76d097c1ae4b29b402caf547f42f47d393b2813c");
  ck("author fourteen files",Object.keys(f).length===14&&b.files.length===14);
  ck("author paths unique",new Set(b.files.map(x=>x.path)).size===14);
  ck("actual author commit",current.sha===b.commit&&current.sha==="63931f5bb1d71bac10782de670c2057cc2d21672");
  ck("actual author tree",current.tree===b.tree&&current.tree==="08d3fcca4f0df023bc4dd8ad4fb369ea6772aafa");
  ck("actual author sole parent",eq(current.parents,b.ordered_parents)&&eq(current.parents,[parent.sha]));
  ck("manifest actual parent tree",man.publication_parent===parent.sha&&man.parent_tree===parent.tree);
  ck("current exact fourteen additions",current.files.length===14&&current.files.every(x=>x.status==="added"&&x.filename.startsWith(b.prefix+"/")));
  ck("six immutable ancestry records",chain.length===6);
  for(let i=0;i<chain.length-1;i++){
    ck("ancestor linkage/"+i,eq(chain[i].parents,[chain[i+1].sha]));
    ck("ancestor preserves existing siblings/"+i,chain[i].files.length===input.expected_delta_counts[i]&&chain[i].files.every(x=>x.status==="added"&&x.deletions===0));
  }
  ck("support original exact commit/tree",ancestor.sha==="e7b624a4ae381655f3f0bf55993a562a41df0712"&&ancestor.tree==="e4b3f93341e40829dd29a6b0e91549a46d69522d");
  ck("support original complete added delta",ancestor.files.length===36&&ancestor.files.every(x=>x.status==="added"&&x.filename.startsWith(input.inherited_prefix+"/")));
  let total=0;
  for(const r of b.files){
    const t=f[r.path],a=current.files.find(x=>x.filename===b.prefix+"/"+r.path);
    ck("author exact SHA256/UTF8/"+r.path,typeof t==="string"&&hash(t)===r.sha256&&size(t)===r.bytes);
    ck("author actual path/Git blob/"+r.path,!!a&&a.sha===r.git_blob&&blob(t)===r.git_blob);
    total+=size(t);
  }
  ck("author exact 112681 bytes",total===112681&&total===b.total_bytes);
  ck("manifest thirteen bound payload rows",man.files.length===13);
  for(const r of man.files)ck("manifest content/"+r.path,typeof f[r.path]==="string"&&hash(f[r.path])===r.sha256&&size(f[r.path])===r.bytes);
  ck("manifest source identity",eq(man.source,d.source)&&man.source.sha256===hash(source)&&man.source.git_blob===blob(source));
  ck("source author status stays pending",man.status==="SOURCE_ONLY_NATIVE_PENDING"&&man.source.status==="SOURCE_ONLY_NATIVE_PENDING");
  const imports=Array.from(source.matchAll(/^import\s+(\S+)$/gm),x=>x[1]);
  ck("exact two direct imports",imports.length===2&&eq(imports,d.direct_imports)&&eq(imports,headers.imports));
  ck("no K4 lower/upper or current pending source import",imports.every(x=>x==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixSources"||x==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts"));
  for(const literal of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])
    ck("unchanged finite option/"+literal,source.split(literal).length===2);
  ck("bounded namespace explicitly open",source.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge\n"));
  const noComments=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  ck("no proof holes/custom axioms/evaluator",!/\b(sorry|admit|axiom|unsafe|native_decide)\b|#eval|set_option\s+maxHeartbeats\s+0/.test(noComments));
  const named=Object.entries(headers.declarations);
  ck("seven complete theorem headers",named.length===7&&Array.from(source.matchAll(/^(?:private )?theorem /gm)).length===7);
  ck("five private two public bodies",Array.from(source.matchAll(/^private theorem /gm)).length===5&&Array.from(source.matchAll(/^theorem /gm)).length===2);
  for(const [full,r] of named){
    const short=full.split(".").at(-1),m=new RegExp("^(?:private )?theorem "+short+"\\b","m").exec(source);
    const h=m?source.slice(m.index,source.indexOf(":=",m.index)+2):null;
    ck("complete unchanged header/"+short,h===r.header&&source.indexOf(r.header)===r.start);
  }
  const audits=Array.from(source.matchAll(/^#print axioms ([A-Za-z0-9_]+)$/gm),x=>"UniformCapLeftTailDynamics.PhaseFortyThreeFiveOneSources."+x[1]);
  ck("two exact requested native audits",audits.length===2&&eq(audits,headers.audits)&&eq(audits,reg.endpoints.map(x=>x.name)));
  ck("registry exact source identity",reg.source_sha256===hash(source)&&reg.source_bytes===size(source));
  for(const x of reg.endpoints)ck("registry complete endpoint/"+x.name,headers.declarations[x.name]?.header===x.full_header&&x.native_status==="PENDING");
  const core=JSON.parse(input.accepted_evidence["accepted_context/core583.json"].text);
  const authority=JSON.parse(input.accepted_evidence["accepted_context/review583.json"].text);
  ck("adopted core583 exact count",core.accepted_count===583&&core.pairs.length===583);
  ck("adopted core583 unique ordered tuples",new Set(core.pairs.map(x=>x.module)).size===583);
  ck("author accepted583 exact metadata",ctx.accepted_count===583&&ctx.core_sha256===hash(input.accepted_evidence["accepted_context/core583.json"].text)&&ctx.review_sha256===hash(input.accepted_evidence["accepted_context/review583.json"].text));
  ck("prior original acceptance report retained",authority.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&authority.accepted_count===583&&authority.outputs["core583.json"].sha256===ctx.core_sha256);
  ck("later588 is report-only",ctx.current_root_reported_later_count===588&&ctx.current_root_report_only===true);
  ck("candidate absent from accepted583",!core.pairs.some(x=>x.module===man.source.module));
  ck("thirteen full previously-read suppliers",d.support_sources.length===13&&Object.keys(input.supports).length===13&&ctx.exact_selected_pairs.length===13);
  for(const r of d.support_sources){
    const s=input.supports[r.module],a=ancestor.files.find(x=>x.filename===r.full_path),c=ctx.exact_selected_pairs.find(x=>x.module===r.module);
    ck("supplier SHA256/UTF8/Git/"+r.module,!!s&&hash(s.text)===r.sha256&&size(s.text)===r.bytes&&blob(s.text)===r.git_blob);
    ck("supplier original immutable path/"+r.module,!!a&&a.sha===r.git_blob&&r.source_commit===ancestor.sha&&r.retained_in_parent===parent.sha);
    ck("supplier exact accepted ordered tuple/"+r.module,eq(core.pairs[r.accepted583_ordered_index],r.accepted_tuple)&&r.accepted_tuple.source_sha256===r.sha256);
    ck("supplier author tuple agreement/"+r.module,!!c&&c.ordered_index===r.accepted583_ordered_index&&eq(c.tuple,r.accepted_tuple));
    ck("supplier full direct-import names/"+r.module,eq(Array.from(s.text.matchAll(/^import\s+(\S+)$/gm),x=>x[1]),r.accepted_tuple.imports));
  }
  for(const mod of imports)ck("direct import previously accepted/"+mod,!!d.support_sources.find(x=>x.module===mod&&x.direct_import===true));
  ck("six original metadata records retained",d.accepted_evidence.length===6&&Object.keys(input.accepted_evidence).length===6);
  for(const r of d.accepted_evidence){
    const s=input.accepted_evidence[r.path],a=ancestor.files.find(x=>x.filename===r.full_path);
    ck("prior metadata exact bytes/"+r.path,!!s&&hash(s.text)===r.sha256&&size(s.text)===r.bytes&&blob(s.text)===r.git_blob);
    ck("prior metadata exact ancestry/"+r.path,!!a&&a.sha===r.git_blob&&r.source_commit===ancestor.sha&&r.retained_in_parent===parent.sha);
  }
  ck("nineteen complete accepted API records",api.length===19);
  for(const a of api){const s=input.supports[a.module];
    ck("complete supplier declaration/"+a.name,!!s&&s.text.includes(a.text)&&hash(a.text)===a.sha256&&s.sha256===a.source_sha256&&s.git_blob===a.source_git_blob);
  }
  const receipt=JSON.parse(input.accepted_evidence["accepted_context/phase47_578/receipt.json"].text);
  const ports=core.pairs.find(x=>x.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts");
  ck("actual accepted port source/object receipt",receipt.source_sha256===ports.source_sha256&&receipt.olean_sha256===ports.object_sha256&&receipt.passed===true&&receipt.source_unchanged===true);
  ck("actual port prior compile/replay metadata",receipt.steps.length===2&&receipt.steps[0].name==="compile"&&receipt.steps[1].name==="official_kernel_replay"&&receipt.steps.every(x=>x.exit_code===0));
  ck("actual port prior three audits metadata",Object.keys(receipt.axioms).length===3&&receipt.axiom_audit_passed===true);
  ck("historical578 acceptance retained",JSON.parse(input.accepted_evidence["accepted_context/phase47_578/accepted_review.json"].text).accepted_count===578);
  const required=[
    "phase44AfterTwelve (11::N)=5::fiveOneResidual N",
    "(1+exitCarry N.reverse 0)::(digits N.reverse 0).reverse",
    "(hWr : exitCarry W.reverse 1=1)",
    "have hWne : W≠[] := by\n      intro hnil\n      rw [hnil] at hWf",
    "have hlength : N.length+1=W.length+1",
    "have hNne : N≠[]",
    "have hlq : (l+c)/10=1",
    "let D := N152CarrySeparation.NeutralRunInverse.aligned P (l/10) 0",
    "have hNrq : exitCarry N.reverse 0=(n+exitCarry D.reverse 0)/10",
    "have hPf : exitCarry P 1=0",
    "N152CarrySeparation.NeutralRunInverse.aligned P 1 0",
    "fiveOneResidual N=W++[16]",
    "(W.headD 0=9 → exitCarry W.tail.reverse 1=1)",
    "have hsourcesKeep := hsources",
    "have hsame : U1=U := (List.cons.inj (h45p.symm.trans h45)).2",
    "subst U1",
    "(Q 43).tail.headD 0=5 →",
    "exitCarry (Q 43).tail.tail.reverse 0=1 →",
    "hL hN hLr hLf hU hUne hUf hU5 hfull",
    "exact ⟨hprior.1,hprior.2.1,hprior.2.2,hsourcesKeep,hnew⟩"
  ];
  for(const t of required)ck("reviewed exact word/port/"+t,source.includes(t));
  const rows=[
    "(l=13 ∧ c=1 ∧ n=7 ∧ r=0 ∧ w=9)",
    "(l=14 ∧ c=0 ∧ n=8 ∧ r=0 ∧ w=10)",
    "(l=18 ∧ c=0 ∧ n=16 ∧ r=1 ∧ w=9)",
    "(l=18 ∧ c=1 ∧ n=17 ∧ r=1 ∧ w=10)"
  ];
  for(const row of rows)ck("exact correlated row/"+row,source.includes(row));
  ck("actual low inlet retained at provisional stage",source.includes("aligned P (l/10) 0")&&source.includes("have hld : l/10=1 := by omega"));
  const raw=source.slice(source.indexOf("abbrev FiveOneSources"),source.indexOf("theorem phase44_five_one_sources"));
  ck("raw four witness and eighteen fields",raw.includes("∃ (l : Nat) (P N W : List Nat)")&&(raw.match(/∧/g)||[]).length===17);
  ck("full old physical predicate prefix",source.includes("Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧\n      FortyThreeSixSourceTrace Q ∧ FortyThreeFiveOneTrace Q"));
  const supportBinding=JSON.parse(f["adopted_support_publication_binding.json"]);
  ck("adopted complete support publication unchanged",supportBinding.commit===ancestor.sha&&supportBinding.tree===ancestor.tree);
  ck("old namespace-failure source/log/receipt preserved",chain[4].files.filter(x=>x.filename.includes("/history/")).length>=3);
  ck("peer reuses prior exact full support review",input.support_reuse_review.sha256==="b34ab9dea082e19e4c1d33210f1aabf1db6962f1b9692bfa7570b7c10240a590");
  ck("two fallback texts complete and hash matched",input.patch_recoveries.length===2&&input.patch_recoveries.every(x=>x.pin.text===f[x.name]&&hash(x.pin.text)===x.record.sha256&&blob(x.pin.text)===x.actual_git_blob));
  ck("all fourteen actual content readbacks retained",input.readbacks.length===14&&input.readbacks.every(x=>(x.exact===true||x.full_readback===true)&&hash(f[x.path])===x.sha256&&size(f[x.path])===x.bytes&&blob(f[x.path])===x.git_blob));
  ck("review scope data only",Object.values(input.scope).every(x=>x===0));
  return {schema:"p196-independent-static-source-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,subject_sha256:hash(source)};
}
