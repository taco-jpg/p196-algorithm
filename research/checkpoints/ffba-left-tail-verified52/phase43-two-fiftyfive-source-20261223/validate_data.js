function validateSource(F,H,extract) {
 const checks=[], ck=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), J=p=>JSON.parse(F[p]);
 const source=F["RootEightPhaseFortyThreeTwoFiftyFive.lean"], S=H.inspectLeanSource(source);
 const core=J("authority/core607.json"),dep=J("dependency_bindings.json"),api=J("api_contracts.json");
 const inputs=J("input_bindings.json");
 ck("source exact SHA",H.sha256(source)==="fd37d51ef3ae57db149dc1ea998baffa3a66a1002444ec8360e817bb5e6be8fd");
 ck("source exact Git blob",H.gitBlobOfText(source)==="275e19482ac59c4eb1afbae5c52bc5a0e8a455c4");
 ck("source exact bytes",H.utf8(source).length===21689);
 ck("one direct import",eq(S.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoTrailingSources"]));
 ck("eight new proof bodies",Object.keys(S.declarations).length===8);
 ck("seven public audits",S.audits.length===7);
 const clean=H.stripLeanCommentsAndStrings(source);
 ck("no proof placeholders or executable evaluation",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b|#eval/.test(clean));
 ck("fixed options",source.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000"));
 ck("current607 exact hash",H.sha256(F["authority/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 ck("current607 exact cardinality",core.accepted_count===607&&core.pairs.length===607&&new Set(core.pairs.map(x=>x.module)).size===607);
 for(const r of inputs.entries){
  const s=F[r.path];
  ck("input SHA "+r.path,typeof s==="string"&&H.sha256(s)===r.sha256);
  ck("input bytes "+r.path,typeof s==="string"&&H.utf8(s).length===r.bytes);
  ck("input Git "+r.path,typeof s==="string"&&H.gitBlobOfText(s)===r.git_blob);
 }
 for(const r of J("complete_headers.json")){
  ck("own complete header "+r.full_name,S.declarations[r.full_name]?.header===r.header);
  ck("own header SHA "+r.full_name,H.sha256(r.header)===r.header_sha256);
  const name=r.full_name.split(".").at(-1);
  const body=extract(source,name,"body").split("\n\n/--")[0].trimEnd();
  ck("own complete body "+name,body===r.body&&H.sha256(body)===r.body_sha256);
 }
 for(const r of J("complete_definitions.json"))
  ck("own whole definition "+r.name,extract(source,r.name,"definition")===r.definition&&H.sha256(r.definition)===r.sha256);
 ck("five complete new definitions",J("complete_definitions.json").length===5);
 for(const r of api.project){
  ck("API supplier SHA "+r.name,H.sha256(F[r.source_path])===r.source_sha256);
  ck("API complete contract "+r.name,extract(F[r.source_path],r.name,r.kind).trimEnd()===r.contract);
  ck("API contract SHA "+r.name,H.sha256(r.contract)===r.contract_sha256);
 }
 ck("38 full project APIs",api.project.length===38);
 for(const r of api.macros){
  ck("full inherited macro",F[r.source_path].includes(r.full_macro));
  ck("macro source SHA",H.sha256(F[r.source_path])===r.source_sha256);
  ck("exact accepted private target",r.target_module==="P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond"&&r.target_name==="UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons");
 }
 for(const r of api.standard){
  ck("standard full source SHA "+r.name,H.sha256(F[r.source_path])===r.source_sha256);
  ck("standard whole contract "+r.name,F[r.source_path].includes(r.contract));
  ck("standard source Git "+r.name,H.gitBlobOfText(F[r.source_path])===r.git_blob);
 }
 ck("five standard defining contracts",api.standard.length===5);
 const C=new Map(core.pairs.map(x=>[x.module,x]));
 const imports=s=>[...H.stripLeanCommentsAndStrings(s).matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 for(const r of dep.suppliers){
  const s=F[r.path];
  ck("supplier SHA "+r.module,H.sha256(s)===r.sha256);
  ck("supplier Git "+r.module,H.gitBlobOfText(s)===r.git_blob);
  ck("supplier bytes "+r.module,H.utf8(s).length===r.bytes);
  ck("supplier imports "+r.module,eq(imports(s),r.imports));
  if(C.has(r.module)){
   ck("accepted exact tuple "+r.module,eq(C.get(r.module),r.accepted_tuple)&&r.sha256===r.accepted_tuple.source_sha256&&eq(r.imports,r.accepted_tuple.imports));
   ck("accepted label "+r.module,r.status==="ACCEPTED_IN_EXACT607");
  }else{
   ck("pending not accepted "+r.module,r.accepted_tuple===null&&r.status==="SOURCE_ONLY_NATIVE_PENDING");
   const p=r.independent_peer,body=F[p.path];
   ck("pending full peer SHA "+r.module,H.sha256(body)===p.sha256&&H.gitBlobOfText(body)===p.git_blob&&H.utf8(body).length===p.bytes);
   ck("pending peer subject exact "+r.module,body.includes(r.sha256));
  }
 }
 ck("43 full project suppliers",dep.suppliers.length===43);
 ck("27 accepted supplier tuples",dep.suppliers.filter(x=>x.accepted_tuple!==null).length===27);
 ck("16 reviewed pending suppliers",dep.suppliers.filter(x=>x.accepted_tuple===null).length===16);
 const graph=new Map(core.pairs.map(x=>[x.module,x.imports]));
 for(const r of dep.suppliers)graph.set(r.module,r.imports);
 graph.set(J("registry.json").module,S.imports);
 const seen=new Set(),external=new Set(),missing=new Set();
 function walk(m){if(seen.has(m)||external.has(m))return;if(!graph.has(m)){if(m.startsWith("P196."))missing.add(m);else external.add(m);return;}seen.add(m);for(const i of graph.get(m))walk(i);}
 walk(J("registry.json").module);
 const R=J("reachability.json");
 ck("actual accepted reachability",eq([...seen].filter(x=>C.has(x)).sort(),R.accepted607_reachable));
 ck("actual pending reachability",eq([...seen].filter(x=>!C.has(x)).sort(),R.pending_reachable));
 ck("runtime imports only",eq([...external].sort(),R.runtime_imports));
 ck("no missing project import",missing.size===0&&R.missing_project_imports.length===0);
 const frames=J("literal_frames.json");
 const frameSource=F["support/P196/N76WidthFourExclusion/WidthFourFrames.lean"];
 const rows=frameSource.slice(frameSource.indexOf("def frames :")).split("\n").filter(x=>x.trimStart().startsWith("{ lowIn"));
 ck("complete76 frames",rows.length===76&&frames.frame_count===76&&H.sha256(frameSource)===frames.complete_source_sha256);
 for(const r of frames.rows)ck("actual frame "+r.phase,rows[r.phase].trim()===r.literal);
 ck("actual54 pads",rows[54].includes("lowIn := 1")&&rows[54].includes("highLeft0 := [8]")&&rows[54].includes("highLeft1 := [9]")&&rows[54].includes("targetRight := [2]"));
 ck("actual55 guard",rows[55].includes("lowIn := 1")&&rows[55].includes("prefix0 := false")&&rows[55].includes("prefix1 := true"));
 ck("uniform2/4 and4/8 collars",source.includes("(D++[2,2]) (Z++[4,4])")&&source.includes("(A++[4,4]) (Z++[8,8])"));
 ck("phase54 reverse inlet0",source.includes("((8+exitCarry D.reverse 0)::(digits D.reverse 0).reverse)"));
 ck("phase54 full terminal4",source.includes("phase54Prefix D=Z++[4]"));
 ck("phase55 complete forward/reverse ports",source.includes("exitCarry A 1=0 ∧ exitCarry A.reverse 0=1"));
 ck("nil-permitted terminal helper",S.declarations["UniformCapLeftTailDynamics.PhaseFortyThreeTwoFiftyFive.phase54_small_terminal"].header.includes("(hV : bounded V) (hb : b=1 ∨ b=2)")&&!S.declarations["UniformCapLeftTailDynamics.PhaseFortyThreeTwoFiftyFive.phase54_small_terminal"].header.includes("≠[]"));
 ck("full variable-terminal factor",source.includes("++[2+b]")&&source.includes("b=2 ∧ phase54Prefix V=Z"));
 ck("same T equality",source.includes("hTmatch : T=(7+p)::S := (List.cons.inj (h53T.symm.trans h53)).2"));
 ck("same S actual forward1",source.includes("have hSf : exitCarry S 0=1"));
 ck("same old words saved",source.includes("have hkeep := hwords")&&source.includes("refine ⟨hkeep,p,S,V,A,B"));
 ck("Q55 empty contradiction",source.includes("have hbad : a=4")&&source.includes("have ha : 14≤a"));
 ck("dependent cons witness reflexive",source.includes("exact ⟨B,by simpa only [hab]⟩"));
 ck("actual p retained",source.includes("p=exitCarry (Q 51).tail.tail.reverse 1"));
 ck("full new head residual",source.includes("phase54HeadResidual A (14+2*p+exitCarry S.reverse 1)=B++[4]"));
 ck("true aligned next inlet1",source.includes("N152CarrySeparation.NeutralRunInverse.aligned B 1 0"));
 ck("two prior physical predicates literal",S.declarations["UniformCapLeftTailDynamics.PhaseFortyThreeTwoFiftyFive.returning_phase43_two_fiftyfive"].header.includes("TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧"));
 ck("three original predicates literal",S.declarations["UniformCapLeftTailDynamics.PhaseFortyThreeTwoFiftyFive.returning_phase12_two_second9_two_fiftyfive"].header.includes("SecondNineContinuationTrace Q ∧ TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧"));
 const dedup=J("dedup/specification_difference.json");
 ck("old physical source exact",H.sha256(F["dedup/physical_phase55_existing.lean.txt"])===dedup.old_source_sha256&&H.gitBlobOfText(F["dedup/physical_phase55_existing.lean.txt"])===dedup.old_source_git_blob);
 ck("physical closing source not imported",!seen.has(dedup.old_module)&&!S.imports.includes(dedup.old_module)&&dedup.old_in_exact607===false);
 const co=J("coordination.json");
 ck("owned505 announcement exact",H.sha256(F["coordination/previous_tail_comment.md"]+F["coordination/phase53_55_announcement.md"])===co.updated_body_sha256);
 ck("current607 remains unchanged",J("registry.json").accepted_catalog===607&&J("registry.json").status==="SOURCE_ONLY_FULL_PEER_AND_NATIVE_PENDING");
 const parent=J("parent_bindings/base_commit_identity.json");
 ck("actual root peer parent",parent.commit==="9382cb02e6f9788424358d639d0d123af50e4ac7"&&parent.tree==="296d18a72422d5ace0f3269be6eb8fc5423259b1"&&eq(parent.parents,["83853b727a3035e8f283b85658fae1bf5b7a70e9"]));
 ck("actual root full peer file",parent.actual_files.some(x=>x.path.endsWith("/root_peer.json")&&x.git_blob==="c0fcc3cd3e8e595e693e746883e10b4d85ec3843"&&x.status==="added"));
 return{schema:"p196-source-data-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,failures:checks.filter(x=>!x.pass),records:checks,source_execution:0,compiler_calls:0,checker_calls:0,object_reads:0,archive_reads:0,scalar_enumerations:0,accepted_replays:0};
}
