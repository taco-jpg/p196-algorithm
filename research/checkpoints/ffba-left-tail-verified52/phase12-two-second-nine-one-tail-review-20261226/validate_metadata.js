function validate(docs,input,H) {
 const checks=[];function ck(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
 for(const p of input.files){const t=docs[p.path];ck("exact file "+p.path,H.sha256(t)===p.sha256&&H.utf8(t).length===p.bytes&&H.gitBlobOfText(t,H.utf8)===p.git_blob);}
 const src=docs["subject/RootEightPhaseTwelveTwoSecondNineOneExclusion.lean"],si=H.inspectLeanSource(src),headers=JSON.parse(docs["complete_headers.json"]),api=JSON.parse(docs["api_contracts.json"]);
 ck("exact Root390 source",H.sha256(src)==="3905306143ded2d39fdcfbf16575bca20d60ee64e8f11c819db1315bb191cb80");
 ck("six full subject headers",Object.keys(si.declarations).length===6);
 ck("two original audit declarations",si.audits.length===2&&JSON.stringify(si.audits)===JSON.stringify(headers.audits));
 for(const [n,h]of Object.entries(headers.declarations))ck("subject full header "+n,si.declarations[n]?.header===h);
 for(const x of api.headers){ck("supplier header hash "+x.name,H.sha256(x.header)===x.header_sha256);ck("supplier full header "+x.name,H.inspectLeanSource(docs[x.path]).declarations[x.name]?.header===x.header);}
 for(const x of api.definitions)ck("full predicate "+x.name,H.sha256(x.text)===x.sha256&&docs[x.path].includes(x.text));
 const suppliers=[
 ["576","support/RootEightPhaseThirtyThreeSecondNineLowSources.lean","c671d7ee8d3260037af42813c12f2f0f041ca27d4c6838cf35b5b4ba4b82be33"],
 ["579","support/RootEightPhaseThirtyFiveOnePullback.lean","f363c78be670588b30c859483d93713cadf5b179b9a13c1e45c4321cd60ad301"],
 ["580","support/RootEightPhaseThirtyNineSecondSources.lean","e8562dc2fc3b625e28863dbab9b1f9d41ee53d458959841be563b191287baa27"],
 ["581","support/RootEightPhaseThirtyThreeSecondNineSources.lean","54b5b08c23a2ad9ed90849db735c10a12cebc1e8bdf58040badc2432322ba564"]];
 for(const [tag,p,sha]of suppliers){const r=JSON.parse(docs["evidence/"+tag+"/receipt.json"]),a=JSON.parse(docs["evidence/"+tag+"/review.json"]);
 ck("exact accepted source "+tag,H.sha256(docs[p])===sha&&r.source_sha256===sha);
 ck("genuine original stages "+tag,r.passed===true&&r.source_unchanged===true&&r.steps.length===2&&r.steps[0].name==="compile"&&r.steps[1].name==="official_kernel_replay"&&r.steps.every(x=>x.exit_code===0));
 ck("original object identity present "+tag,/^[0-9a-f]{64}$/.test(r.olean_sha256));
 ck("original allowed audits "+tag,r.axiom_audit_passed===true&&Object.values(r.axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
 ck("evidence-only adoption "+tag,a.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&a.accepted_count===Number(tag)&&a.proof_calls===0);
 if(tag!=="576"){const v=JSON.parse(docs["evidence/"+tag+"/original_result.json"]);ck("original result identity "+tag,v.source_sha256===sha&&v.object_sha256===r.olean_sha256&&v.receipt_sha256===H.sha256(docs["evidence/"+tag+"/receipt.json"]));}}
 ck("exact separately peer-reviewed pending730",H.sha256(docs["support/RootEightPhaseThirtyFiveOneFollowingPort.lean"])==="730905cce5a425240f4d578bdc16e1fd3cbd46e62a25c2c067a992769f32a7bb");
 ck("pending730 actual publication",JSON.parse(docs["pending_dependency/730_publication_binding.json"]).commit==="11181bdd979a4d66b9c7869672cce983adfcc81b");
 ck("private-name module literal",src.includes("`P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeSecondNineLowSources"));
 ck("private-name target literal",src.includes("`UniformCapLeftTailDynamics.PhaseThirtyThreeSecondNineLowSources.phase32_ten_head_upper"));
 ck("private call keeps actual complete map",src.includes("phase32_head_upper M K hM hMne hKne hmap32"));
 ck("private source complete terminal16",docs["support/RootEightPhaseThirtyThreeSecondNineLowSources.lean"].includes("(hmap : phase32AfterSecond M 10 1=K++[16]) : K.headD 0≤10"));
 ck("same actual K head bound",src.includes("simpa only [h33joined,List.tail_cons] using hupper"));
 ck("both actual one-source arms inspected",src.includes("rcases hbranches with ⟨ha10,_,_,_⟩|⟨ha14,_,_,_⟩"));
 ck("physical original phase12 terminal2 explicit",(src.match(/\(hrow12 : Q 12=P\+\+\[2\]\)/g)||[]).length===2);
 ck("physical actual second9 explicit",(src.match(/\(h9 : \(Q 33\)\.tail\.headD 0=9\)/g)||[]).length===3);
 ck("complete traces retained",src.includes("refine ⟨⟨hprior.1,hprior.2,hdown⟩,?_⟩"));
 ck("same-word paired result consumed",src.includes("have hzero := hdown.2.2.2 honecarry.1")&&src.includes("hzero.symm.trans honecarry.2"));
 ck("same-word final lower projection",src.includes("hp.1.2.1.1 hp.2"));
 ck("no proof escapes",! /\b(?:sorry|admit|native_decide|by_contra)\b/.test(src));
 return {schema:"p196-independent-data-api-review/v1",status:"PASS",execution_context:"CLOUD_V8_TEXT_DATA_ONLY",checks:checks.length,results:checks,compiler_calls:0,checker_calls:0,object_reads:0,proof_replays:0,archive_reads:0};
}