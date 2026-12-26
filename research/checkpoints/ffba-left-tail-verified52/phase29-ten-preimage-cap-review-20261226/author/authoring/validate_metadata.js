function validatePhase29TenPreimage(files,input,H){
 const checks=[];function ok(id,p){checks.push({id,pass:!!p});if(!p)throw Error(id);}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),j=p=>JSON.parse(files[p]);
 ok("schema",input.schema==="p196-phase29-ten-preimage-author-input/v1");
 for(const r of input.file_bindings){const t=files[r.path];ok("present:"+r.path,typeof t==="string");ok("sha:"+r.path,H.sha256(t)===r.sha256);ok("bytes:"+r.path,H.utf8(t).length===r.utf8_bytes);ok("git:"+r.path,H.gitBlobOfText(t,H.utf8)===r.git_blob);}
 const src=files[input.source.filename],ins=H.inspectLeanSource(src),reg=j("registry.json"),dep=j("dependency_bindings.json"),apis=j("api_contracts.json");
 ok("source-baa97",H.sha256(src)==="baa97d0bfc2ef407fa7cff8dd541bf566d67129a7261cc314a39eb4d1f093bd9");
 ok("source-12359",H.utf8(src).length===12359);
 ok("two-imports",ins.imports.length===2&&same(ins.imports,reg.imports));
 ok("three-audits",ins.audits.length===3&&same(ins.audits,reg.endpoints));
 ok("four-headers",Object.keys(ins.declarations).length===4&&same(ins,j("complete_headers.json")));
 ok("no-unproved-token",!/\b(sorry|admit|unsafe|native_decide)\b/.test(src));
 ok("options",src.includes("set_option maxRecDepth 10000")&&src.includes("set_option maxHeartbeats 4000000")&&src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"));
 const core=j("evidence/accepted537/core537.json");ok("core537",core.accepted_count===537&&core.pairs.length===537&&H.sha256(files["evidence/accepted537/core537.json"])===input.accepted537_core_sha256);
 ok("new-not-old",!core.pairs.some(x=>x.module===reg.module));ok("38-supports",dep.accepted_base_support.length===38);
 for(const r of dep.accepted_base_support){const p=core.pairs.find(x=>x.module===r.module);ok("tuple:"+r.module,!!p&&same(p,r.tuple));ok("source:"+r.module,H.sha256(files[r.path])===p.source_sha256);ok("imports:"+r.module,same(H.inspectLeanSource(files[r.path]).imports,p.imports));}
 for(const r of apis.theorem_headers){const t=files[r.path],h=H.inspectLeanSource(t).declarations[r.name]?.header;ok("header:"+r.name,h===r.header&&H.sha256(h)===r.header_sha256);ok("api-source:"+r.name,H.sha256(t)===r.source_sha256);}
 for(const r of apis.definitions)ok("definition:"+r.name,files[r.path].includes(r.text)&&H.sha256(r.text)===r.sha256&&H.sha256(files[r.path])===r.source_sha256);
 ok("macro",files[apis.private_api.macro_source].includes('macro "'+apis.private_api.macro+'"')&&files[apis.private_api.macro_source].includes("`"+apis.private_api.target_module)&&files[apis.private_api.macro_source].includes("`"+apis.private_api.target_name));
 ok("private-header",files[apis.private_api.target_source].includes(apis.private_api.complete_header));
 for(const s of input.verified_suppliers){const r=j(s.receipt_path),o=j(s.result_path);ok("native-source:"+s.module,H.sha256(files[s.source_path])===s.source_sha256);ok("native-receipt:"+s.module,H.sha256(files[s.receipt_path])===s.receipt_sha256&&r.passed===true&&r.source_sha256===s.source_sha256);ok("native-object-metadata:"+s.module,r.olean_sha256===s.object_sha256&&o.object_sha256===s.object_sha256);ok("native-result:"+s.module,H.sha256(files[s.result_path])===s.result_sha256&&o.status==="PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_THREE_IN_MODULE_AXIOM_AUDITS");ok("native-audits:"+s.module,Object.keys(o.axioms).length===3&&same(Object.keys(o.axioms).sort(),H.inspectLeanSource(files[s.source_path]).audits.slice().sort())&&Object.entries(o.axioms).every(([name,a])=>Array.isArray(a)&&new Set(a).size===a.length&&a.every(x=>["Classical.choice","Quot.sound","propext"].includes(x))&&same([...a].sort(),[...r.axioms[name]].sort())));ok("native-original-context:"+s.module,o.accepted_context.count===s.actual_execution_context);}
 const old=files["history/preimage_original_failed/source.lean"],cur=files[dep.current_preimage.path],oi=H.inspectLeanSource(old),ci=H.inspectLeanSource(cur);
 ok("failed277-full",H.sha256(old)==="277ad35ed2068c2cf49e678b2eb112384b6f8e1a926f2b5a27e59230a9720d37"&&H.sha256(files["history/preimage_original_failed/compile.log"])==="890a358f8361966f43330c77886d4992c83b8e1868c1a1faea1c0df01e905d09");
 ok("current-b1d",H.sha256(cur)==="b1d679fbd5a55330513fe015f527064e7fb9637c2eb3cbb085079fbaf0aebb62");
 ok("preimage-headers",Object.keys(oi.declarations).every(k=>oi.declarations[k].header===ci.declarations[k]?.header)&&same(oi.imports,ci.imports)&&same(oi.audits,ci.audits));
 ok("env-peer1649",H.sha256(files["preimage_repair_peer/review.json"])==="1649c8efcb34bc10f79f042d92876aa7d04d2b89acd58fa3d53d723ace0d8fa9"&&j("preimage_repair_peer/review.json").checks_passed===26);
 ok("old-root-peer274",j("preimage_prior_root_review/review.json").data_checks_passed===274);
 const draft=files["history/unexecuted_preflight_e982.lean"],delta=j("history/empty_alignment_preflight_delta.json"),oldIns=H.inspectLeanSource(draft);
 ok("own-preflight-source",H.sha256(draft)==="e982375f806e8a548c42c555b0c9bec6db4e84c2aadbdcd1c043782d7edcefe7");
 ok("own-preflight-headers",Object.keys(oldIns.declarations).every(k=>oldIns.declarations[k].header===ins.declarations[k]?.header)&&same(oldIns.imports,ins.imports)&&same(oldIns.audits,ins.audits));
 ok("definitional-empty",src.includes("have hMnil : M=[] := hMword"));
 const oh=H.inspectLeanSource(files["support/RootEightPhaseTwentyThreeSeventeenSuffix.lean"]).declarations["UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenSuffix.returning_nine_nine_seventeen_suffix"].header,nh=ins.declarations["UniformCapLeftTailDynamics.PhaseTwentyNineTenPreimage.returning_nine_nine_seventeen_ten_preimage"].header;
 const body=h=>h.slice(h.lastIndexOf(" :\n")+3,h.lastIndexOf(":=")).trim();ok("entire-old-result-prefix",body(nh).startsWith(body(oh)+" ∧"));
 const anchors=["(hport : (w+h)/10=1)","L=N152CarrySeparation.NeutralRunInverse.aligned Y 1 1","T=phase30AfterThird L m","(m+1)/10=(m+exitCarry L.reverse 0)/10","have hNnil : N=[5+4*s]","using htail.symm","n=6+5*s","exitCarry T.reverse 0=s","TenTracePreimage Q ∧ EarlierTenTrace Q","B=12::9::9::17::J"];
 anchors.forEach((a,i)=>ok("actual-word-boundary:"+i,src.includes(a)));
 return{schema:"p196-phase29-ten-preimage-author-validation/v1",status:"PASS",checks_passed:checks.length,checks,execution_context:"CLOUD_V8_TEXT_HASH_METADATA_ONLY",compiler_calls:0,kernel_replay_calls:0,intake_calls:0,archive_reads:0,object_bytes_read:0};
}
