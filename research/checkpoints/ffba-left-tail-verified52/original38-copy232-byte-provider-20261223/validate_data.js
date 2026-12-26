function validateCopy232(data,H) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ok=(name,test)=>{checks.push({name,pass:!!test});if(!test)throw Error(name);};
 const f=data.files,b=data.base,req=JSON.parse(f["required_accepted_pairs.json"]),spec=JSON.parse(f["copy232_spec.json"]),index=JSON.parse(f["accepted514_source_object_index.json"]),core=JSON.parse(f["core607.json"]),oldSpec=JSON.parse(b["copy227_spec.json"]),oldReq=JSON.parse(b["required_accepted_pairs.json"]),delta=JSON.parse(f["copy232_code_delta.json"]);
 ok("unchanged full historical607 core",f["core607.json"]===b["core607.json"]&&H.sha256(f["core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 ok("unchanged full original514 index",f["accepted514_source_object_index.json"]===b["accepted514_source_object_index.json"]&&H.sha256(f["accepted514_source_object_index.json"])==="352045ae74ab8a8f10180b05e131d4edba9a9e0681b680fe7d8ab524330fbf2f");
 ok("unchanged complete downloader",f["historical_inventory_downloader.py"]===b["historical_inventory_downloader.py"]&&H.sha256(f["historical_inventory_downloader.py"])==="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb");
 ok("exact current614 full authority",data.currentCore.accepted_count===614&&data.currentCore.pairs.length===614&&H.sha256(data.currentCoreText)==="ede0911ecb003507b62ee6627c3d29216ddc7d3d0d6c121e70ef7adadd76c7bf");
 ok("required251 cardinality",req.pair_count===251&&req.pairs.length===251);
 ok("historical246 rows literal prefix",eq(req.pairs.slice(0,246),oldReq.pairs));
 ok("selected232 cardinality",spec.pair_count===232&&spec.pairs.length===232);
 ok("old227 rows literal prefix",eq(spec.pairs.slice(0,227),oldSpec.pairs));
 ok("exact five ordinals",eq(spec.pairs.slice(227).map(x=>x.accepted_append_order),[444,448,459,464,467]));
 ok("selection exactly required pre514 rows",eq(spec.pairs,req.pairs.filter(x=>x.accepted_append_order<=514)));
 ok("historical19 post514 rows remain literal",eq(req.pairs.filter(x=>x.accepted_append_order>514),oldReq.pairs.filter(x=>x.accepted_append_order>514)));
 ok("whole original artifact identity literal",eq(spec.artifact,oldSpec.artifact)&&eq(spec.artifact,index.artifact));
 const indexed=new Map(index.pairs.map(x=>[x.module,x])),authority=new Map(core.pairs.map(x=>[x.module,x])),current=new Map(data.currentCore.pairs.map(x=>[x.module,x]));
 const emitted=new Set();let bytes=0,members=0;
 for(const r of spec.pairs){
  const a=authority.get(r.module),c=current.get(r.module),x=indexed.get(r.module);
  ok("accepted tuple "+r.module,!!a&&!!c&&["module","imports","source_sha256","object_sha256"].every(k=>eq(r[k],a[k])&&eq(r[k],c[k])));
  ok("dependency order "+r.module,!emitted.has(r.module)&&r.imports.filter(d=>d.startsWith("P196.")).every(d=>emitted.has(d)));emitted.add(r.module);
  for(const [kind,ext] of [["source",".lean"],["object",".olean"]]){
   const m=x&&x[kind],relative=r.module.replaceAll(".","/")+ext;
   ok("indexed "+kind+" "+r.module,!!m&&m.member==="new_proof_gate/lean/"+relative&&r[kind+"_relative"]===relative&&r[kind+"_sha256"]===m.sha256&&m.bytes>=0&&m.bytes<=64*1024*1024&&Number.isInteger(m.crc32)&&m.crc32>=0&&m.crc32<=4294967295);
   bytes+=m.bytes;members++;
  }
 }
 ok("exact464 member total",members===464&&bytes===103934750);
 const extension=spec.selection_extension;
 ok("exact10 additional members",extension.added_pair_count===5&&extension.added_member_count===10&&extension.added_uncompressed_bytes===4843067);
 ok("current request exact five tuples",data.request.pairs.filter(x=>x.ordinal<=514).every(r=>spec.pairs.slice(227).some(x=>x.module===r.module&&x.accepted_append_order===r.ordinal&&x.source_sha256===r.source_sha256&&x.object_sha256===r.object_sha256)));
 let forward=b["copy_original38_227.py"];
 for(const x of delta.replacements){ok("exact substitution "+x.from.slice(0,48),forward.split(x.from).length-1===x.occurrences);forward=forward.split(x.from).join(x.to);}
 ok("complete script forward",forward===f["copy_original38_232.py"]);
 let inverse=f["copy_original38_232.py"];for(const x of [...delta.replacements].reverse())inverse=inverse.split(x.to).join(x.from);
 ok("complete script inverse",inverse===b["copy_original38_227.py"]);
 ok("exact14 code substitutions",delta.replacements.length===14);
 ok("required pin in code",forward.includes('REQUIRED_SHA = "'+H.sha256(f["required_accepted_pairs.json"])+'"'));
 ok("spec pin in code",forward.includes('SPEC_SHA = "'+H.sha256(f["copy232_spec.json"])+'"'));
 const m=JSON.parse(f["copy_input_manifest.json"]);
 ok("both input manifest filenames exact",f["copy_input_manifest.json"]===f["input_manifest.json"]);
 for(const x of m.files)ok("executable input "+x.path,H.sha256(f[x.path])===x.sha256&&H.utf8(f[x.path]).length===x.bytes&&H.gitBlobOfText(f[x.path],H.utf8)===x.git_blob);
 ok("no new executable helper",eq(m.python_asts,["copy_original38_232.py","historical_inventory_downloader.py"]));
 const closure=JSON.parse(f["accepted269_closure.json"]),saved50=JSON.parse(f["restored50_request.json"]).required_original_pairs,union=new Set([...spec.pairs,...saved50].map(x=>x.module));
 ok("current269 closure exact cardinality",closure.count===269&&closure.pairs.length===269);
 for(const p of closure.pairs)ok("current269 tuple "+p.module,!!current.get(p.module)&&["module","imports","source_sha256","object_sha256"].every(k=>eq(p[k],current.get(p.module)[k])));
 const missing=closure.pairs.filter(x=>!union.has(x.module));
 ok("only exact609 still missing",missing.length===1&&eq(missing[0],data.currentCore.pairs[608]));
 ok("historical readiness flag remains false",forward.includes('"ready_for_new_proof_gate": False')&&forward.includes('"new_acceptance_claim": False'));
 ok("native and replay counts remain zero",forward.includes('"compiler_calls": 0, "checker_calls": 0, "old_intake_calls": 0')&&forward.includes('"acceptance_assessments": 0, "accepted_replays": 0'));
 ok("README frozen before validation",H.sha256(f["README.md"])===data.readmeSha);
 ok("no active workflow input",Object.keys(f).every(x=>!x.startsWith(".github/")));
 return {schema:"p196-copy232-author-data-validation/v1",status:"PASS",checks:checks.length,all_passed:true,selected_pairs:232,selected_members:464,selected_bytes:bytes,added_pairs:5,added_bytes:4843067,code_substitutions:14,current_physical_closure:269,covered_with_unchanged_original50:268,remaining_exact_original609:1,scope:"Static full byte identities, dependency order and complete forward/inverse comparison only.",execution:{provider:0,download:0,lean:0,checker:0,accepted_replay:0,original_log:0,ref:0},checks_detail:checks};
}
