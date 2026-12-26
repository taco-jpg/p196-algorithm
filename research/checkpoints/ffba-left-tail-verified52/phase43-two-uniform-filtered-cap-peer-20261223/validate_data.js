function validateComposition(input,H) {
 const checks=[]; const ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
 const {files,commit,binding,readbacks,coreText,conditionalPeerText}=input;
 const sha=H.sha256, len=s=>H.utf8(s).length;
 const prefix="research/checkpoints/ffba-left-tail-verified52/phase43-two-uniform-filtered-source-20261223";
 const source=files["RootEightPhaseFortyThreeTwoUniformFiltered.lean"];
 const manifest=JSON.parse(files["manifest.json"]),deps=JSON.parse(files["dependency_bindings.json"]);
 const registry=JSON.parse(files["registry.json"]),api=JSON.parse(files["api_contracts.json"]);
 const core=JSON.parse(coreText),inspection=H.inspectLeanSource(source);
 ck("source SHA",sha(source)==="182f59f21c3b7c1e1b4f88fd291c7559d2d6ca9e258410d0c65fe79875092322");
 ck("source bytes",len(source)===3909);
 ck("source matches fresh direct blob",source===input.directSource);
 ck("actual author commit",commit.sha==="23cc21232ee065445e891052df4e5b6cbdaaceb8");
 ck("actual author tree",commit.commit.tree.sha==="2e8ac0723320e16328134bdbbfbdacfb8b687313");
 ck("actual ordered parents",JSON.stringify(commit.parents.map(p=>p.sha))===JSON.stringify(["1b385bba5054d439c35c69e4128d168b3ae8bd41","560bbf2e30e5fd80caa1122ce32beff762ea6100"]));
 ck("actual31-path added-only delta",commit.files.length===31&&commit.files.every(r=>r.status==="added"&&r.filename.startsWith(prefix+"/")));
 ck("all31 author files",Object.keys(files).length===31);
 ck("all31 author bytes",Object.values(files).reduce((n,t)=>n+len(t),0)===257852);
 for(const r of commit.files){
  const path=r.filename.slice(prefix.length+1),read=readbacks.find(x=>x.status==="fulfilled"&&x.value.path===path);
  ck("actual tree and requested blob: "+path,!!read&&read.value.blob===r.sha);
  ck("fresh full content: "+path,!!read&&read.value.r.structuredContent.content===files[path]);
 }
 ck("binding commit/tree",binding.commit===commit.sha&&binding.tree===commit.commit.tree.sha);
 ck("binding membership/count",binding.files.length===31&&binding.total_bytes===257852);
 for(const r of binding.files)ck("full publication hash/size: "+r.path,files[r.path]!==undefined&&sha(files[r.path])===r.sha256&&len(files[r.path])===r.bytes);
 for(const r of manifest.files)ck("manifest hash/size: "+r.path,files[r.path]!==undefined&&sha(files[r.path])===r.sha256&&len(files[r.path])===r.bytes);
 ck("manifest membership",manifest.files.length===30&&manifest.files.every(r=>r.path!=="manifest.json"));
 ck("accepted607 full retained core",sha(coreText)==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"&&core.accepted_count===607&&core.pairs.length===607);
 ck("source import registry",JSON.stringify(inspection.imports)===JSON.stringify(registry.imports));
 ck("exact two audits",JSON.stringify(inspection.audits)===JSON.stringify(registry.endpoints)&&inspection.audits.length===2);
 ck("three complete proof bodies",Object.keys(inspection.declarations).length===3);
 ck("no sorry/admit/axiom declarations",!/\b(?:sorry|admit)\b|^\s*axiom\s/m.test(source));
 ck("no runtime evaluator",!/\b(?:native_decide|run_tac)\b|^\s*#(?:eval|reduce)\b/m.test(source));
 const headers=JSON.parse(files["complete_headers.json"]);
 for(const [name,header]of Object.entries(headers)){
  const actual=Object.entries(inspection.declarations).find(([n])=>n.endsWith("."+name))?.[1].header;
  ck("complete own header: "+name,actual===header);
 }
 const definitions=JSON.parse(files["complete_definitions.json"]);
 ck("two full own definitions",definitions.length===2);
 for(const d of definitions)ck("complete own definition: "+d.name,source.includes(d.text));
 ck("eleven full supplier sources",deps.suppliers.length===11);
 let accepted=0,pending=0;
 for(const s of deps.suppliers){
  const text=files[s.source_path],si=H.inspectLeanSource(text);
  ck("full supplier hash/size: "+s.module,sha(text)===s.source_sha256&&len(text)===s.source_bytes);
  ck("full supplier imports: "+s.module,JSON.stringify(si.imports)===JSON.stringify(s.imports));
  const row=commit.files.find(r=>r.filename===prefix+"/"+s.source_path);
  ck("actual supplier Git blob: "+s.module,row?.sha===s.source_git_blob);
  if(s.accepted607_tuple){accepted++;const exact=core.pairs.find(p=>p.module===s.module);
   ck("exact accepted607 source/object/imports: "+s.module,!!exact&&exact.source_sha256===s.accepted607_tuple.source_sha256&&exact.object_sha256===s.accepted607_tuple.object_sha256&&JSON.stringify(exact.imports)===JSON.stringify(s.accepted607_tuple.imports));
  }else {pending++;ck("pending source is not accepted",s.status==="SOURCE_ONLY_NATIVE_PENDING"&&!core.pairs.some(p=>p.module===s.module));}
 }
 ck("five accepted plus six pending",accepted===5&&pending===6);
 ck("twenty full API contracts",api.length===20);
 for(const a of api){
  const s=deps.suppliers.find(s=>s.module===a.module),text=s&&files[s.source_path];
  ck("API text/source/hash: "+a.name,!!s&&a.source_sha256===s.source_sha256&&text.includes(a.text)&&sha(a.text)===a.text_sha256);
  ck("API kind/name: "+a.name,a.text.startsWith(a.kind+" "+a.name));
 }
 const byName=Object.fromEntries(api.map(a=>[a.name,a.text]));
 const norm=t=>t.replace(/\s+/g,"");
 const laterHeader=byName.returning_phase43_two_later_heads;
 const laterResult=laterHeader.slice(laterHeader.indexOf(") :")+3, -2).trim();
 const laterAlias=byName.TwoLaterCompleteTrace.split(":=")[1].trim();
 ck("exact complete eight-field alias",norm(laterResult)===norm(laterAlias));
 ck("later row selector exact",source.includes("htwo.2.2.2.2.2.2.2 huniform.2.2.2.2"));
 ck("same whole Q49 coordinate",source.includes("((Q 47).headD 0) ((Q 48).headD 0) ((Q 49).headD 0)")&&byName.FortyNineFiftyTwoTrace.includes("Rows ((Q 49).headD 0)"));
 ck("actual Q49 following inlet0",source.includes("(exitCarry (Q 49).tail.reverse 0) ((Q 50).headD 0)"));
 ck("actual head7 projection",source.includes("have h49 : (Q 49).headD 0=7 := hports.2.2.2.1"));
 ck("conditional producer receives same Q and derived head7",source.includes("returning_phase43_two_phase49_seven_opening Q h hsix hp hk2 h49"));
 ck("complete producers returned",source.includes("exact ⟨hopen,huniform,hports⟩"));
 ck("original continuation returned",source.includes("exact ⟨ht,returning_phase43_two_uniform_filtered Q h"));
 ck("existing continuation selector retained",source.includes("ht.1.2.1.2.2.1 ht.2.2.2.2.1 hk2"));
 ck("new top-level theorem has no extra head7 premise",!headers.returning_phase43_two_uniform_filtered.includes("h49")&&!headers.returning_phase12_two_second9_two_uniform_filtered.includes("h49"));
 ck("original P/terminal2/second9 explicit",headers.returning_phase12_two_second9_two_uniform_filtered.includes("(P : List Nat) (hrow12 : Q 12=P++[2])")&&headers.returning_phase12_two_second9_two_uniform_filtered.includes("(h9 : (Q 33).tail.headD 0=9)"));
 const peerPaths=["generic_root","k2_base_root","k2_later_root","k2_opening_env","uniform_tail"].map(n=>"adopted_peers/"+n+"_peer.json");
 for(const p of peerPaths){const report=JSON.parse(files[p]);ck("full adopted peer PASS: "+p,String(report.status).startsWith("PASS"));}
 ck("completed conditional peer hash",sha(conditionalPeerText)==="7b63d60319ee2b8dba71cdb17f17a25da3f03c567c50c769c1cd8746bace7a38");
 const cp=JSON.parse(conditionalPeerText);
 ck("completed conditional peer subject",cp.subject.sha256==="1e4381288b750a44560958ff7afcdbf930ace8d64db4915a0a44eec044e35bd8"&&cp.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API");
 ck("conditional author history not overwritten",registry.pending_dependencies.some(d=>d.sha256===cp.subject.sha256&&d.peer_status==="TAIL_FULL_INDEPENDENT_REVIEW_IN_PROGRESS"));
 return {schema:"p196-independent-text-api-validation/v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks:checks.length,passed:checks.filter(c=>c.pass).length,failures:checks.filter(c=>!c.pass),results:checks,execution:"CLOUD_V8_TEXT_HASH_DATA_ONLY_NO_LEAN_NO_SCALAR_ENUMERATION"};
}
