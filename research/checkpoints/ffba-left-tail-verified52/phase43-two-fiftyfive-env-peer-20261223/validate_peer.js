function validatePeer(F,I,H,D) {
 const checks=[],ck=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const J=x=>JSON.parse(F[x]),sha=x=>H.sha256(x),blob=x=>H.gitBlobOfText(x,H.utf8);
 const source=F["RootEightPhaseFortyThreeTwoFiftyFive.lean"];
 const core=J("authority/core607.json"),registry=J("registry.json"),api=J("api_contracts.json"),deps=J("dependency_bindings.json");
 const S=H.inspectLeanSource(source),C=new Map(core.pairs.map(x=>[x.module,x]));
 ck("subject exact source",sha(source)===I.subject.sha256&&blob(source)===I.subject.git_blob&&H.utf8(source).length===I.subject.bytes);
 ck("actual author commit/tree/parent",I.commit.sha==="4d2651a8d818c3eb43b540239251782324fd62f2"&&I.commit.tree==="b9a125d9f951bd2a9e5994bb5c811c738fa6d740"&&eq(I.commit.parents,["9382cb02e6f9788424358d639d0d123af50e4ac7"]));
 ck("all94 author files",Object.keys(F).length===94&&I.rows.length===94&&I.commit.files.length===94);
 ck("all1531881 author bytes",Object.values(F).reduce((n,x)=>n+H.utf8(x).length,0)===1531881);
 for(const r of I.rows){
  const s=F[r.path],actual=I.commit.files.find(x=>x.path===I.prefix+"/"+r.path);
  ck("current path "+r.path,!!actual&&actual.status==="added"&&actual.git_blob===r.git_blob);
  ck("full content "+r.path,typeof s==="string"&&sha(s)===r.sha256&&blob(s)===r.git_blob&&H.utf8(s).length===r.bytes);
 }
 const manifest=J("manifest.json");
 ck("manifest exact",sha(F["manifest.json"])==="dbf28c7de540e9cbf6931b4aeab56bec62054260ed1de332b66e354187daa272"&&blob(F["manifest.json"])==="768f5fd23069ecc93c7ca7b29a1d63d3713cdae1");
 ck("manifest covers93 non-self leaves",manifest.entries.length===93&&manifest.entries.every(x=>I.rows.some(y=>x.path===y.path&&x.sha256===y.sha256&&x.git_blob===y.git_blob&&x.bytes===y.bytes)));
 ck("registry subject",registry.module===I.subject.module&&registry.sha256===I.subject.sha256&&registry.git_blob===I.subject.git_blob&&registry.bytes===I.subject.bytes);
 ck("one direct source import",eq(S.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoTrailingSources"]));
 ck("eight bodies and seven audits",Object.keys(S.declarations).length===8&&S.audits.length===7);
 ck("all audit endpoints exactly registered",eq(S.audits,registry.endpoints));
 ck("fixed source options",source.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000"));
 const clean=H.stripLeanCommentsAndStrings(source);
 ck("no proof placeholders or executable command",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b|#eval/.test(clean));
 ck("no new private-name macro",!/^macro /m.test(clean));
 for(const r of J("complete_headers.json")){
  const name=r.full_name.split(".").at(-1),header=D(source,name,"header"),body=D(source,name,"body").split("\n\n/--")[0].trimEnd();
  ck("complete header "+name,header===r.header&&sha(header)===r.header_sha256);
  ck("complete body "+name,body===r.body&&sha(body)===r.body_sha256);
 }
 for(const r of J("complete_definitions.json"))ck("whole definition "+r.name,D(source,r.name,"body")===r.definition&&sha(r.definition)===r.sha256);
 ck("five new definitions",J("complete_definitions.json").length===5);
 for(const r of api.project){
  const s=F[r.source_path],text=D(s,r.name,r.kind==="header"?"header":"body");
  ck("API whole source "+r.name,sha(s)===r.source_sha256);
  ck("API exact complete contract "+r.name,text===r.contract&&sha(text)===r.contract_sha256);
 }
 ck("38 complete project contracts",api.project.length===38);
 for(const r of api.standard){
  ck("standard complete source "+r.name,sha(F[r.source_path])===r.source_sha256&&blob(F[r.source_path])===r.git_blob&&r.official_tag==="v4.19.0");
  ck("standard complete contract "+r.name,F[r.source_path].includes(r.contract)&&sha(r.contract)===r.contract_sha256);
 }
 ck("five standard contracts",api.standard.length===5);
 for(const r of api.macros){
  ck("inherited exact macro "+r.name,F[r.source_path].includes(r.full_macro)&&sha(F[r.source_path])===r.source_sha256);
  ck("inherited target identity",r.target_module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond"&&r.target_name==="UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons");
 }
 ck("accepted607 unchanged",core.accepted_count===607&&core.pairs.length===607&&C.size===607&&sha(F["authority/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 ck("subject remains unaccepted",!C.has(registry.module)&&registry.status==="SOURCE_ONLY_FULL_PEER_AND_NATIVE_PENDING");
 const imports=s=>[...H.stripLeanCommentsAndStrings(s).matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const peerBindings=[];
 for(const r of deps.suppliers){
  const s=F[r.path];
  ck("supplier full bytes "+r.module,sha(s)===r.sha256&&blob(s)===r.git_blob&&H.utf8(s).length===r.bytes);
  ck("supplier exact imports "+r.module,eq(imports(s),r.imports));
  if(C.has(r.module)){
   ck("accepted complete tuple "+r.module,eq(r.accepted_tuple,C.get(r.module))&&r.sha256===r.accepted_tuple.source_sha256&&eq(r.imports,r.accepted_tuple.imports)&&r.status==="ACCEPTED_IN_EXACT607");
  }else{
   const q=r.independent_peer,raw=F[q.path],peer=JSON.parse(raw);
   ck("pending status "+r.module,r.accepted_tuple===null&&r.status==="SOURCE_ONLY_NATIVE_PENDING");
   ck("full prior peer bytes "+r.module,sha(raw)===q.sha256&&blob(raw)===q.git_blob&&H.utf8(raw).length===q.bytes);
   ck("full prior peer subject "+r.module,raw.includes(r.sha256)&&String(peer.status).startsWith("PASS"));
   peerBindings.push({module:r.module,source_sha256:r.sha256,...q});
  }
 }
 ck("43 full suppliers /27 accepted /16 pending",deps.suppliers.length===43&&deps.suppliers.filter(x=>x.accepted_tuple!==null).length===27&&peerBindings.length===16);
 const graph=new Map(core.pairs.map(x=>[x.module,x.imports]));
 for(const r of deps.suppliers)graph.set(r.module,r.imports);
 graph.set(registry.module,S.imports);
 const seen=new Set(),outside=new Set(),missing=new Set();
 const walk=m=>{if(seen.has(m)||outside.has(m))return;if(!graph.has(m)){if(m.startsWith("P196."))missing.add(m);else outside.add(m);return;}seen.add(m);for(const x of graph.get(m))walk(x);};
 walk(registry.module);
 const reach=J("reachability.json");
 ck("exact accepted import closure",eq([...seen].filter(x=>C.has(x)).sort(),reach.accepted607_reachable)&&reach.accepted607_reachable.length===279);
 ck("exact pending closure including subject",eq([...seen].filter(x=>!C.has(x)).sort(),reach.pending_reachable)&&reach.pending_reachable.length===17);
 ck("external imports and no missing project",eq([...outside].sort(),reach.runtime_imports)&&missing.size===0&&reach.missing_project_imports.length===0);
 const frames=J("literal_frames.json"),frameText=F["support/P196/N76WidthFourExclusion/WidthFourFrames.lean"];
 const rows=frameText.slice(frameText.indexOf("def frames :")).split("\n").filter(x=>x.trimStart().startsWith("{ lowIn")).map(x=>x.trim());
 ck("literal table identity",sha(frameText)===frames.complete_source_sha256&&rows.length===76);
 for(const r of frames.rows)ck("exact indexed frame "+r.phase,rows[r.phase]===r.literal);
 ck("uniform edge collars",eq(frames.uniform_edges,[{phase:54,carry:0,digit:2,source_collar:2,target_collar:4},{phase:55,carry:0,digit:4,source_collar:4,target_collar:8},{phase:56,carry:0,digit:8,source_collar:8,target_collar:16}]));
 ck("leftFrame preserves physical prefix guard",api.project.find(x=>x.name==="leftFrame").contract.includes("highIn := c")&&!api.project.find(x=>x.name==="leftFrame").contract.includes("prefix0 :="));
 const b54=D(source,"phase54_two_complete","body"),b55=D(source,"phase55_four_complete","body"),bterm=D(source,"phase54_small_terminal","body");
 ck("phase54 full uniform terminal",b54.includes("(D++[2,2]) (Z++[4,4])")&&b54.includes("phase54Prefix D=Z++[4]")&&b54.includes("[8+exitCarry D.reverse 0]"));
 ck("phase55 true guard and final border",b55.includes("have hp0 : (tableFrame 55).prefix0=false := rfl")&&b55.includes("have hp1 : (tableFrame 55).prefix1=true := rfl")&&b55.includes("[8+exitCarry A 1,8,8]"));
 ck("variable terminal checked before cancellation",bterm.includes("++[2+b]")&&bterm.indexOf("have hb2")<bterm.indexOf("List.append_cancel_right")&&!D(source,"phase54_small_terminal","header").includes("≠[]"));
 ck("same S identification",source.includes("hTmatch : T=(7+p)::S := (List.cons.inj (h53T.symm.trans h53)).2"));
 ck("same actual p",source.includes("p=exitCarry (Q 51).tail.tail.reverse 1")&&source.includes("simpa only [h51,List.tail_cons] using hpdef"));
 ck("old words saved literally",source.includes("have hkeep := hwords")&&source.includes("refine ⟨hkeep,p,S,V,A,B"));
 ck("no added constant width",!/\bConstantCapWidth\b/.test(clean));
 ck("Q55 nil and B nil both resolved",source.includes("have hbad : a=4")&&source.includes("have hBne : B≠[]"));
 ck("full terminal4 residual",source.includes("phase54HeadResidual A (14+2*p+exitCarry S.reverse 1)=B++[4]"));
 ck("complete new true alignment",source.includes("9+4*p+2*exitCarry S.reverse 1+exitCarry B.reverse 0")&&source.includes("aligned B 1 0"));
 ck("original physical predicates retained",D(source,"returning_phase43_two_fiftyfive","header").includes("TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧"));
 ck("original terminal2 predicates retained",D(source,"returning_phase12_two_second9_two_fiftyfive","header").includes("SecondNineContinuationTrace Q ∧ TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧")&&source.includes("(hrow12 : Q 12=P++[2])"));
 const dedup=J("dedup/specification_difference.json");
 ck("physical scope comparison exact",sha(F["dedup/physical_phase55_existing.lean.txt"])===dedup.old_source_sha256&&blob(F["dedup/physical_phase55_existing.lean.txt"])===dedup.old_source_git_blob);
 ck("unmodified physical theorem not imported",!seen.has(dedup.old_module)&&!clean.includes("closing54")&&!clean.includes("closing55"));
 ck("recovered prior report exact",sha(F["adopted_peers/two_trailing_root_peer.json"])==="dd88b9bc244dd019001ddca3c892f08eaf5ac7c97fb1cc20e2ab3aeba13e744c");
 const author=J("validation.json");
 ck("original author report retained",author.status==="PASS"&&author.checks===751&&author.failures.length===0);
 return {schema:"p196-independent-source-data-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,failures:checks.filter(x=>!x.pass),records:checks,adopted_pending_peer_bindings:peerBindings,execution:{Javascript_text_hash_API_only:true,source_execution:0,compiler:0,checker:0,objects:0,archives:0,acceptance:0,accepted_replays:0,scalar_enumerations:0,refs:0}};
}