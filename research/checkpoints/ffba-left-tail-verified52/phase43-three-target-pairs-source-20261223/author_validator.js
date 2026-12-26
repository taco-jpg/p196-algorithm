function validateTargetPairs(files,H,decl){
 const checks=[],ck=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),s=files["RootEightPhaseFortyThreeThreeTargetPairs.lean"];
 const deps=JSON.parse(files["dependency_bindings.json"]),apis=JSON.parse(files["api_contracts.json"]),heads=JSON.parse(files["complete_headers.json"]),defs=JSON.parse(files["complete_definitions.json"]);
 const core=JSON.parse(files["accepted607/core607.json"]),tuples=Object.fromEntries(core.pairs.map(x=>[x.module,x])),sources=Object.fromEntries(deps.sources.map(x=>[x.module,x])),ins=H.inspectLeanSource(s);
 ck("exact new source",H.sha256(s)==="5fe6e631ff3f793959a070955af8818da781a83bb29d3f4e4968f76df59a7325"&&H.utf8(s).length===13529&&H.gitBlobOfText(s,H.utf8)==="ddc5db7c056f4ebb7f01a6bb662e3fc9d68376b4");
 ck("unchanged standard options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>s.includes(x)));
 ck("no bypasses",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(H.stripLeanCommentsAndStrings(s)));
 ck("exact direct imports",eq(ins.imports,deps.direct_imports)&&eq(ins.imports,["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingPairs","P196.UniformCapLeftTailDynamics.DomainCertificate","Lean.PrivateName"]));
 ck("four bodies/two audits/three definitions",Object.keys(ins.declarations).length===4&&heads.length===4&&ins.audits.length===2&&defs.length===3);
 for(const h of heads){ck("complete header:"+h.name,decl(s,h.name,"header")===h.full_header);ck("complete body hash:"+h.name,H.sha256(decl(s,h.name,"body"))===h.body_sha256);ck("audit visibility:"+h.name,h.private?!ins.audits.some(a=>a.endsWith("."+h.name)):ins.audits.some(a=>a.endsWith("."+h.name)));}
 for(const d of defs)ck("complete definition:"+d.name,decl(s,d.name,"body")===d.full_text);
 ck("exact607 core",H.sha256(files["accepted607/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"&&core.accepted_count===607&&core.pairs.length===607);
 ck("original607 receipt",H.sha256(files["accepted607/receipt.json"])==="393a568b8e414168e17f03c7dba975c03229c986e62ab57fe02c357e53968d57");
 ck("original607 report",H.sha256(files["accepted607/acceptance_review.json"])==="605d27cd65e4c3ee4523725814344a98baf3b4ee8aa37a72bff7d7225eb8bd59");
 for(const d of deps.sources){
  const t=files[d.path];ck("complete supplier:"+d.module,typeof t==="string"&&H.sha256(t)===d.sha256&&H.utf8(t).length===d.utf8_bytes&&H.gitBlobOfText(t,H.utf8)===d.git_blob);
  ck("supplier import list:"+d.module,eq(H.inspectLeanSource(t).imports,d.imports));
  if(d.accepted_tuple)ck("accepted source/object/imports:"+d.module,eq(tuples[d.module],d.accepted_tuple)&&tuples[d.module].source_sha256===d.sha256&&d.status==="ACCEPTED_IN_EXACT607");
  else ck("pending no accepted claim:"+d.module,!tuples[d.module]&&d.status.includes("PENDING"));
 }
 ck("29 full suppliers/23 accepted/6 pending",deps.sources.length===29&&deps.sources.filter(x=>x.accepted_tuple).length===23&&deps.pending_parent_reviews.length===6);
 for(const p of deps.pending_parent_reviews)ck("complete adopted peer:"+p.source,typeof files[p.path]==="string"&&H.sha256(files[p.path])===p.review_sha256&&files[p.path].includes(p.source));
 ck("62 complete contracts",apis.length===62);
 for(const a of apis){const d=sources[a.module];ck("API source identity:"+a.name,!!d&&d.sha256===a.source_sha256&&d.git_blob===a.source_git_blob);ck("full API text:"+a.name,!!a.full_text&&files[d.path].includes(a.full_text));}
 const preserve=JSON.parse(files["prior_result_preservation.json"]);
 const nh=decl(s,"returning_phase43_three_target_pairs","header"),oh=preserve.prior_header;
 ck("literal14-to15 physical header",nh.replace("returning_phase43_three_target_pairs","returning_phase43_three_trailing_pairs").replace(" ∧ ThreeTargetPairsTrace Q :="," :=")===oh);
 ck("literal14-entry constructor",s.includes("hSeven,hSame,hFollowing,hTrailing,hPairs,hnew⟩"));
 ck("raw preserves cut/full terminal10",heads.find(x=>x.name==="phase52_complete_target_pairs").full_header.includes("Phase52TrailingSources J Y ∧ phase52FifteenResidual Y=S++[10] ∧")&&s.includes("exact ⟨hcutsave,hmap,H,B,Z,g,j,a,y,s,"));
 ck("true prefix aligned inlet",s.includes("B=N152CarrySeparation.NeutralRunInverse.aligned H 0 ((g+1)/10)"));
 ck("actual source coefficient",s.includes("a=(g+exitCarry H 0)%10+(g+1)%10"));
 ck("actual target coefficient",s.includes("s=(y+(a+exitCarry B 1)/10)%10+(a+(y+1)/10)%10"));
 ck("full same three snoc words",["J=H++[g,j]","Y=B++[a,y]","S=Z++[s]"].every(x=>s.includes(x)));
 ck("actual new reverse port",s.includes("9≤s ∧ s≤15 ∧ Z≠[] ∧ exitCarry Z.reverse 1=0"));
 ck("H/B no nonempty assumption",!defs.find(x=>x.name==="Phase52TargetPairs").full_text.includes("H≠[]")&&!defs.find(x=>x.name==="Phase52TargetPairs").full_text.includes("B≠[]"));
 ck("source G nil boundary",s.includes("have hGne : G≠[]")&&s.includes("have hmap' : [11,10]=S++[10]")&&s.includes("have hbad : (0:Nat)=1"));
 ck("target nil boundaries",s.includes("have hSne : S≠[]")&&s.includes("have hZne : Z≠[]"));
 ck("same penultimate private target",s.includes("pure (Lean.mkIdent (Lean.mkPrivateNameCore")&&s.includes(String.fromCharCode(96)+"P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingPairs")&&s.includes(String.fromCharCode(96)+"UniformCapLeftTailDynamics.PhaseFortyThreeThreeTrailingPairs.residual_penultimate_cell"));
 ck("exact supplied full map call",s.includes("apply ffba_three_target_pairs_penultimate B Z a y 1 1")&&s.includes("(4+exitCarry Y 1) (5+exitCarry Y.reverse 1) s 10"));
 ck("accepted domain reuse on53",s.includes("UniformCapLeftTailDomains.returning_left_domain")&&s.includes("(⟨53,by decide⟩ : Fin 228)")&&s.includes("change (Q 53).getLastD 0∈[9,10,11,12,13,14,15] at hd"));
 const dom=JSON.parse(files["accepted_domain_reuse.json"]);
 ck("exact retained domain row",eq(dom.forward.filter(x=>dom.backward.includes(x)),dom.admissible)&&eq(dom.admissible,[9,10,11,12,13,14,15]));
 ck("physical whole-last transport",s.includes("change ((9::Z0)++[s0]).getLastD 0=s0")&&s.includes("hcuts.2 hmap52 hSr hSlo hShi"));
 ck("old same-J terminal16 still retained",apis.find(x=>x.name==="ThreeSameJTrace").full_text.includes("phase50SevenResidual X 15=J++[16]")&&s.includes("ThreeSameJTrace Q ∧"));
 const graph={};for(const d of core.pairs)graph[d.module]=d.imports;for(const d of deps.sources)graph[d.module]=d.imports;graph.SUBJECT=ins.imports;
 const seen=new Set(),missing=[],runtime=new Set();function visit(n){if(seen.has(n))return;seen.add(n);if(n!=="SUBJECT"&&!n.startsWith("P196.")){runtime.add(n);return;}if(!graph[n]){missing.push(n);return;}for(const m of graph[n])visit(m);}visit("SUBJECT");
 ck("complete project closure",missing.length===0,missing);const acceptedReach=[...seen].filter(x=>tuples[x]).length,pendingReach=[...seen].filter(x=>sources[x]&&!tuples[x]).length;ck("all six pending reachable",pendingReach===6);
 const index=JSON.parse(files["input_bindings.json"]);for(const r of index.files)ck("current packet input:"+r.path,H.sha256(files[r.path])===r.sha256&&H.utf8(files[r.path]).length===r.bytes&&H.gitBlobOfText(files[r.path],H.utf8)===r.git_blob);
 const bad=checks.filter(x=>!x.pass);return {schema:"p196-author-static-text-api-validation/v1",status:bad.length?"FAIL_DATA_ONLY":"PASS_DATA_ONLY",checks:checks.length,passed:checks.length-bad.length,failed:bad.length,results:checks,coverage:{suppliers:29,accepted_tuples:23,pending_peers:6,APIs:62,accepted_reachable:acceptedReach,pending_reachable:pendingReach,runtime_imports:[...runtime].sort()},execution:{source:"Cloud V8 string/hash/schema and exact retained domain-data indexing only",compiler:0,checker:0,source_execution:0,object_reads:0,archive_reads:0,accepted_replays:0,scalar_enumerations:0,ref_mutations:0}};
}
