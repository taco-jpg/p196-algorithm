function validateZeroFollowing(input,H){
 const {files,commit,binding,readbacks,coreText}=input,checks=[];
 const ck=(name,pass)=>checks.push({name,pass:!!pass}),sha=H.sha256,len=t=>H.utf8(t).length;
 const prefix="research/checkpoints/ffba-left-tail-verified52/phase43-two-zero-following-source-20261223";
 const source=files["RootEightPhaseFortyThreeTwoZeroFollowing.lean"],reg=JSON.parse(files["registry.json"]),dep=JSON.parse(files["dependency_bindings.json"]),api=JSON.parse(files["api_contracts.json"]),core=JSON.parse(coreText),pi=JSON.parse(files["private_api_contract.json"]),ins=H.inspectLeanSource(source);
 ck("exact source SHA",sha(source)==="fb88b67963f6f5f97368999889d4bb6ded5d071e117b85c447a41a2de5ab5474");
 ck("exact source bytes",len(source)===8124);
 ck("direct fresh subject readback",source===input.directSource);
 ck("author commit/tree",commit.sha==="b6c33b56c63eb5cfc49d7664f6e2ad8566a18915"&&commit.commit.tree.sha==="3d9ba44792a0fc57935f59ceb24ad57c093a8cae");
 ck("four ordered custody parents",JSON.stringify(commit.parents.map(p=>p.sha))===JSON.stringify(["23cc21232ee065445e891052df4e5b6cbdaaceb8","63b60634c8fcafd721726ec1fb2cddd357dd50fc","1efd48982f81bac1b307f8a287a1258320c19258","91a63934ce04b7b30c7d0a9492f939974b352f5d"]));
 ck("36 exact author files",Object.keys(files).length===36&&commit.files.length===36);
 ck("322937 author bytes",Object.values(files).reduce((n,t)=>n+len(t),0)===322937);
 ck("added-only scoped delta",commit.files.every(f=>f.status==="added"&&f.filename.startsWith(prefix+"/")));
 for(const row of commit.files){const p=row.filename.slice(prefix.length+1),r=readbacks.find(r=>r.status==="fulfilled"&&r.value.path===p);
  ck("actual requested blob: "+p,!!r&&r.value.blob===row.sha);
  ck("fresh complete text: "+p,!!r&&r.value.text===files[p]&&r.value.response.structuredContent.content===files[p]);
 }
 ck("publication binding commit/tree",binding.commit===commit.sha&&binding.tree===commit.commit.tree.sha);
 ck("publication binding36/bytes",binding.files.length===36&&binding.total_bytes===322937);
 for(const r of binding.files)ck("publication SHA/bytes: "+r.path,sha(files[r.path])===r.sha256&&len(files[r.path])===r.bytes);
 const manifest=JSON.parse(files["manifest.json"]);
 ck("manifest35",manifest.files.length===35);
 for(const r of manifest.files)ck("manifest SHA/bytes: "+r.path,sha(files[r.path])===r.sha256&&len(files[r.path])===r.bytes);
 ck("imports exact",JSON.stringify(ins.imports)===JSON.stringify(reg.imports));
 ck("four exact audits",ins.audits.length===4&&JSON.stringify(ins.audits)===JSON.stringify(reg.endpoints));
 ck("five proof bodies",Object.keys(ins.declarations).length===5);
 const headers=JSON.parse(files["complete_headers.json"]);
 for(const [n,t]of Object.entries(headers))ck("complete own header: "+n,Object.entries(ins.declarations).some(([name,v])=>name.endsWith("."+n)&&v.header===t));
 const defs=JSON.parse(files["complete_definitions.json"]);
 ck("one own full definition",defs.length===1&&source.includes(defs[0].text));
 ck("no unresolved or evaluator syntax",!/\b(?:sorry|admit|native_decide|run_tac)\b|^\s*#(?:eval|reduce)\b|^\s*axiom\s/m.test(source));
 ck("LiteralBridge bounded namespace opened",source.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge"));
 ck("607 exact authority",sha(coreText)==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"&&core.pairs.length===607);
 let accepted=0,pending=0;
 for(const s of dep.suppliers){const text=files[s.source_path],imports=[...text.matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  ck("supplier full hash/bytes: "+s.module,sha(text)===s.source_sha256&&len(text)===s.source_bytes);
  ck("supplier imports: "+s.module,JSON.stringify(imports)===JSON.stringify(s.imports));
  if(s.source_git_blob)ck("supplier actual Git identity: "+s.module,commit.files.some(r=>r.filename===prefix+"/"+s.source_path&&r.sha===s.source_git_blob));
  if(s.accepted607_tuple){accepted++;const exact=core.pairs.find(r=>r.module===s.module);
   ck("accepted607 tuple: "+s.module,!!exact&&exact.source_sha256===s.source_sha256&&exact.object_sha256===s.accepted607_tuple.object_sha256&&JSON.stringify(exact.imports)===JSON.stringify(s.accepted607_tuple.imports));
  }else {pending++;ck("pending supplier not accepted: "+s.module,s.status==="SOURCE_ONLY_NATIVE_PENDING"&&!core.pairs.some(r=>r.module===s.module));}
 }
 ck("17 suppliers /9 accepted /8 pending",dep.suppliers.length===17&&accepted===9&&pending===8);
 ck("20 full contracts",api.length===20);
 for(const a of api){const s=dep.suppliers.find(s=>s.module===a.module);
  ck("complete API text/hash/source: "+a.name,!!s&&files[s.source_path].includes(a.text)&&sha(a.text)===a.text_sha256&&s.source_sha256===a.source_sha256);
  const lead=a.kind+" "+a.name,stripped=a.text.replace(/^private /,"");ck("API kind/name: "+a.name,stripped.startsWith(lead)&&[" ","\n","("].includes(stripped[lead.length]));
 }
 const defining=files["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeFiveZeroHeadFive.lean"];
 ck("full private alias text",source.includes(pi.text));
 ck("private target exact full body",pi.target.full_body_included===true&&defining.includes(pi.target.text)&&sha(pi.target.text)===pi.target.text_sha256);
 ck("private defining source pinned",sha(defining)===pi.target.source_sha256&&pi.defining_source_git==="d4e6731ada0d13439e339d9c1fe1135df93e023b");
 ck("private full supplier peer adopted",sha(files["adopted_peers/k5_head_five_root_peer.json"])===pi.full_peer);
 ck("literal terminal4 raw map",headers.phase42_nine_zero_following.includes("=(0::R)++[4]"));
 ck("raw D/R nil permitted",!headers.phase42_nine_zero_following.includes("≠[]"));
 ck("raw source reverse0 /target reverse0",headers.phase42_nine_zero_following.includes("exitCarry D.reverse 0=0 ∧ exitCarry R.reverse 0=1"));
 ck("full source maps preserved",source.includes("have hsave := hsrc")&&source.includes("exact ⟨hsave,hraw.2.2⟩"));
 ck("same actual Q43 suffix",source.includes("simpa only [h43,List.tail_cons] using hz")&&source.includes("simpa only [h43,List.tail_cons] using hraw.2"));
 ck("complete prior retained",source.includes("exact ⟨hprior,hsum,hW,hheads⟩"));
 ck("original terminal2/second9 retained",headers.returning_phase12_two_second9_two_zero_following.includes("(P : List Nat) (hrow12 : Q 12=P++[2])")&&headers.returning_phase12_two_second9_two_zero_following.includes("(h9 : (Q 33).tail.headD 0=9)"));
 ck("no new phase49 premise",!headers.returning_phase43_two_zero_following.includes("h49"));
 ck("unchanged literal parent182",files["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeTwoUniformFiltered.lean"]===input.parentSource);
 ck("full parent peer unchanged",files["adopted_peers/k2_uniform_cap_peer.json"]===input.parentPeer);
 ck("conditional full peer unchanged",files["adopted_peers/k2_conditional_tail_peer.json"]===input.conditionalPeer);
 return {schema:"p196-independent-text-api-validation/v1",status:checks.every(r=>r.pass)?"PASS":"FAIL",checks:checks.length,passed:checks.filter(r=>r.pass).length,failures:checks.filter(r=>!r.pass),results:checks,execution:"CLOUD_V8_TEXT_HASH_DATA_ONLY_NO_LEAN_NO_SCALAR_ENUMERATION"};
}
