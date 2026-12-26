function validate(input,H) {
  const checks=[];
  const ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
  const hash=t=>H.sha256(t),size=t=>H.utf8(t).length,blob=t=>H.gitBlobOfText(t,H.utf8);
  const f=input.author_files,b=input.author_binding,d=JSON.parse(f["dependency_bindings.json"]),ctx=JSON.parse(f["author_context.json"]);
  const man=JSON.parse(f["manifest.json"]),reg=JSON.parse(f["endpoint_registry.json"]),headers=JSON.parse(f["complete_headers.json"]);
  const source=f["RootEightPhaseFortyThreeFiveZeroSources.lean"],api=JSON.parse(f["api_contracts.json"]).contracts;
  const current=input.commits.current,parent=input.commits.parent,ancestor=input.commits.ancestor;
  ck("subject fixed SHA256",hash(source)==="a84b7a557db7bf9177385aff102bff23702efa5d321586f5500138a2d00942af");
  ck("subject fixed UTF8 bytes",size(source)===9553);
  ck("subject fixed Git blob",blob(source)==="1881951bf4135972174a482b3e38a1bfbdb13f97");
  ck("author fifteen current files",Object.keys(f).length===15&&b.files.length===15);
  ck("author file paths unique",new Set(b.files.map(x=>x.path)).size===15);
  ck("current actual commit",current.sha===b.commit&&current.sha==="c5b10bf3f0b466b4379a970ad7afa6fce39b800c");
  ck("current actual tree",current.tree===b.tree&&current.tree==="5c847d796da556d347756534755c3ea26667c765");
  ck("current sole parent",eq(current.parents,[b.sole_parent])&&eq(current.parents,[parent.sha]));
  ck("parent actual tree",parent.tree===b.parent_tree&&parent.tree==="2ecebe0091e9d4d0caca430d55ec06743153efd9");
  ck("parent sole ancestor",eq(parent.parents,[ancestor.sha])&&ancestor.sha==="e7b624a4ae381655f3f0bf55993a562a41df0712");
  ck("ancestor actual tree",ancestor.tree==="e4b3f93341e40829dd29a6b0e91549a46d69522d");
  ck("current exact added-only delta",current.files.length===15&&current.files.every(x=>x.status==="added"&&x.filename.startsWith(b.prefix+"/")));
  ck("parent exact added-only independent delta",parent.files.length===9&&parent.files.every(x=>x.status==="added"&&x.filename.startsWith(input.parent_review_prefix+"/")));
  ck("ancestor 36 added-only source packet",ancestor.files.length===36&&ancestor.files.every(x=>x.status==="added"&&x.filename.startsWith(input.inherited_prefix+"/")));
  let total=0;
  for(const r of b.files){
    const t=f[r.path],a=current.files.find(x=>x.filename===r.full_path);
    ck("author UTF8/SHA256/"+r.path,typeof t==="string"&&size(t)===r.bytes&&hash(t)===r.sha256);
    ck("author actual path/blob/"+r.path,!!a&&a.sha===r.git_blob&&blob(t)===r.git_blob);
    total+=size(t);
  }
  ck("author total original bytes",total===109170&&total===b.total_bytes);
  ck("author manifest actual row count",man.files.length===14);
  for(const r of man.files)ck("manifest content/"+r.path,typeof f[r.path]==="string"&&hash(f[r.path])===r.sha256&&size(f[r.path])===r.bytes);
  ck("manifest source fixed",eq(man.source,d.source)&&eq(man.source,headers.source));
  ck("manifest historical native pending",man.status==="SOURCE_ONLY_NATIVE_PENDING"&&d.source.status==="SOURCE_ONLY_NATIVE_PENDING");
  const imports=Array.from(source.matchAll(/^import\s+(\S+)$/gm),x=>x[1]);
  ck("exact two direct imports",eq(imports,d.direct_imports)&&eq(imports,headers.imports)&&imports.length===2);
  ck("no K4 module dependency",imports.every(x=>!x.includes("FourFollowing")&&!x.includes("FourTailUpper")&&!x.includes("FourExclusion")));
  for(const literal of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])
    ck("fixed option/"+literal,source.split(literal).length===2);
  ck("bounded namespace explicitly open",source.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge\n"));
  const noComments=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  ck("no proof hole/custom axiom/unsafe evaluator",!/\b(sorry|admit|axiom|unsafe|native_decide)\b|#eval|set_option\s+maxHeartbeats\s+0/.test(noComments));
  const named=Object.entries(headers.declarations);
  ck("all six theorem headers",named.length===6);
  for(const [full,r] of named){
    const short=full.split(".").at(-1),m=new RegExp("^(?:private )?theorem "+short+"\\b","m").exec(source);
    const h=m?source.slice(m.index,source.indexOf(":=",m.index)+2):null;
    ck("complete header/"+short,h===r.header&&source.indexOf(r.header)===r.start);
  }
  const audits=Array.from(source.matchAll(/^#print axioms ([A-Za-z0-9_]+)$/gm),x=>"UniformCapLeftTailDynamics.PhaseFortyThreeFiveZeroSources."+x[1]);
  ck("two exact in-module audit requests",audits.length===2&&eq(audits,headers.audits)&&eq(audits,reg.endpoints.map(x=>x.name)));
  ck("registry source/bytes current",reg.source_sha256===hash(source)&&reg.source_bytes===size(source));
  for(const x of reg.endpoints)ck("registry whole endpoint/"+x.name,headers.declarations[x.name]?.header===x.header&&x.native_status==="PENDING");
  const core=JSON.parse(input.accepted_evidence["accepted_context/core583.json"].text);
  const authority=JSON.parse(input.accepted_evidence["accepted_context/review583.json"].text);
  ck("accepted583 exact count",core.accepted_count===583&&core.pairs.length===583);
  ck("accepted583 unique modules",new Set(core.pairs.map(x=>x.module)).size===583);
  ck("accepted context no new acceptance",ctx.accepted_count===583&&ctx.core_sha256===hash(input.accepted_evidence["accepted_context/core583.json"].text)&&ctx.review_sha256===hash(input.accepted_evidence["accepted_context/review583.json"].text));
  ck("accepted original review adoption",authority.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&authority.accepted_count===583&&authority.outputs["core583.json"].sha256===ctx.core_sha256);
  ck("later Root count explicitly report-only",ctx.current_root_reported_later_count===587&&ctx.current_root_report_only===true);
  ck("all thirteen accepted support identities",d.support_sources.length===13&&Object.keys(input.supports).length===13&&ctx.exact_selected_pairs.length===13);
  for(const r of d.support_sources){
    const s=input.supports[r.module],a=ancestor.files.find(x=>x.filename===r.full_path),c=ctx.exact_selected_pairs.find(x=>x.module===r.module);
    ck("support exact content/"+r.module,!!s&&hash(s.text)===r.sha256&&size(s.text)===r.bytes&&blob(s.text)===r.git_blob);
    ck("support exact ancestor path/"+r.module,!!a&&a.status==="added"&&a.sha===r.git_blob&&r.source_commit===ancestor.sha&&r.retained_in_parent===parent.sha);
    ck("support ordered accepted tuple/"+r.module,eq(core.pairs[r.accepted583_ordered_index],r.accepted_tuple)&&r.accepted_tuple.source_sha256===r.sha256);
    ck("support author context agreement/"+r.module,!!c&&c.ordered_index===r.accepted583_ordered_index&&eq(c.tuple,r.accepted_tuple));
    ck("support full textual imports/"+r.module,eq(Array.from(s.text.matchAll(/^import\s+(\S+)$/gm),x=>x[1]),r.accepted_tuple.imports));
  }
  for(const mod of imports)ck("direct import previously accepted/"+mod,!!d.support_sources.find(x=>x.module===mod&&x.direct_import===true));
  ck("all six original metadata texts",d.accepted_evidence.length===6&&Object.keys(input.accepted_evidence).length===6);
  for(const r of d.accepted_evidence){
    const s=input.accepted_evidence[r.path],a=ancestor.files.find(x=>x.filename===r.full_path);
    ck("accepted metadata exact bytes/"+r.path,!!s&&hash(s.text)===r.sha256&&size(s.text)===r.bytes&&blob(s.text)===r.git_blob);
    ck("accepted metadata actual ancestor/"+r.path,!!a&&a.sha===r.git_blob&&r.source_commit===ancestor.sha&&r.retained_in_parent===parent.sha);
  }
  ck("19 complete accepted API snapshots",api.length===19);
  for(const a of api){
    const s=input.supports[a.module];
    ck("API exact complete declaration/"+a.name,!!s&&s.text.includes(a.text)&&hash(a.text)===a.sha256&&s.sha256===a.source_sha256&&s.git_blob===a.source_git_blob);
  }
  const receipt=JSON.parse(input.accepted_evidence["accepted_context/phase47_578/receipt.json"].text);
  const ports=core.pairs.find(x=>x.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts");
  ck("ports original receipt tuple",receipt.source_sha256===ports.source_sha256&&receipt.olean_sha256===ports.object_sha256&&receipt.passed===true&&receipt.source_unchanged===true);
  ck("ports original two stages retained",receipt.steps.length===2&&receipt.steps[0].name==="compile"&&receipt.steps[1].name==="official_kernel_replay"&&receipt.steps.every(x=>x.exit_code===0));
  ck("ports original three audits retained",Object.keys(receipt.axioms).length===3&&receipt.axiom_audit_passed===true);
  const a578=JSON.parse(input.accepted_evidence["accepted_context/phase47_578/accepted_review.json"].text);
  ck("ports accepted578 prior authority",a578.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&a578.accepted_count===578);
  const required=[
    "have hsourcesKeep := hsources",
    "have hsame : U1=U := (List.cons.inj (h45p.symm.trans h45)).2",
    "subst U1",
    "phase44AfterTwelve (10::N)=4::fiveResidual N",
    "fiveResidual N=W++[16]",
    "exitCarry W 0=1 ∧ exitCarry W.reverse 1=0",
    "(Q 43).tail.headD 0=5 →",
    "exitCarry (Q 43).tail.tail.reverse 0=0 →",
    "exact ⟨hprior.1,hprior.2.1,hprior.2.2,hsourcesKeep,hnew⟩",
    "hL hN hLr hLf hU hUne hUf hU4 hfull"
  ];
  for(const t of required)ck("reviewed transport literal/"+t,source.includes(t));
  ck("all prior failure-history paths preserved",["history/compile.log","history/receipt.json","history/original_source_8a4.lean.txt"].every(t=>parent.files.some(x=>x.filename===input.parent_review_prefix+"/"+t&&x.status==="added")));
  ck("no review claim of native validation",input.scope.compiler_calls===0&&input.scope.checker_calls===0&&input.scope.object_reads===0&&input.scope.archive_reads===0&&input.scope.proof_replays===0&&input.scope.acceptance_assessments===0);
  return {schema:"p196-independent-static-source-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,subject_sha256:hash(source)};
}