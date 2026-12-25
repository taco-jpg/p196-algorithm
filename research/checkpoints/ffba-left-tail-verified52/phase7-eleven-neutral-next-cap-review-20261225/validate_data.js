function validateF11Neutral(I,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:!!pass}),canon=x=>JSON.stringify(x,(k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v);
 const p=I.files,b=I.binding,m=JSON.parse(p["manifest.json"]),r=JSON.parse(p["registry.json"]),d=JSON.parse(p["dependency_bindings.json"]),core=JSON.parse(p["context/core536.json"]),s=p[m.source_path],old=p["history/e4ef_RootEightThirteenTwelveElevenNeutralNext.lean"],ins=H.inspectLeanSource(s),oin=H.inspectLeanSource(old),actual=I.subtree.tree.filter(x=>x.type==="blob"),tm=new Map(actual.map(x=>[x.path,x]));
 ck("exact current source",H.sha256(s)==="47f3482ccecf00d4c26c072ad58d99cfde630838a73c24b69142d491e2925cb6"&&H.utf8(s).length===10595);
 ck("exact current commit/tree/sole parent",I.commit.sha==="883c76feba8a9b8ce258cb091ff45d639109699d"&&I.commit.tree.sha===b.tree&&b.tree==="219f0f81d3131fa4aa35cf2a95b97b78071d8134"&&I.commit.parents.length===1&&I.commit.parents[0].sha==="18ae198c7e4b124cb3cbeccdbc69b1018e190a49");
 ck("all four narrow ancestor changes",I.chain.length===4&&I.chain.every(x=>x.siblings_unchanged));
 ck("exact24 current files",!I.subtree.truncated&&actual.length===24&&Object.keys(p).length===24&&b.file_count===24&&b.files.length===24);
 ck("all24 content readbacks exact",I.readbacks.length===24&&I.readbacks.every(x=>x.exact));
 for(const row of b.files){const t=p[row.path],a=tm.get(row.path);ck("current blob and content "+row.path,typeof t==="string"&&a?.sha===row.git_blob_sha&&a?.size===H.utf8(t).length&&a?.mode==="100644"&&(!row.sha256||H.sha256(t)===row.sha256)&&(!row.bytes||H.utf8(t).length===row.bytes));}
 ck("exact final manifest",H.sha256(p["manifest.json"])==="162bb1a31e0f902fe21439020eb152a3861f7e75339a2ba4825b67a5ed641998"&&m.files.length===23);
 for(const row of m.files)ck("manifest member "+row.path,H.sha256(p[row.path])===row.sha256&&H.utf8(p[row.path]).length===row.bytes);
 ck("current registry source pin",r.source_sha256===H.sha256(s)&&r.source_utf8_bytes===H.utf8(s).length&&r.source_path===m.source_path&&r.module===m.module);
 ck("two current endpoints",m.endpoint_count===2&&canon(m.endpoints)===canon(ins.audits)&&canon(r.endpoints)===canon(ins.audits));
 ck("two exact direct imports",canon(r.imports)===canon(ins.imports)&&canon(d.direct_imports)===canon(ins.imports)&&ins.imports.length===2);
 ck("four complete theorem headers",Object.keys(ins.declarations).length===4);
 const headers=x=>Object.fromEntries(Object.entries(x.declarations).map(([k,v])=>[k,v.header]));
 ck("all original public/private headers unchanged",canon(headers(ins))===canon(headers(oin)));
 const declared=JSON.parse(p["complete_headers.json"]);for(const[k,v]of Object.entries(ins.declarations)){const short=k.split(".").at(-1);ck("full author header "+short,declared[short]===v.header+" by");}
 ck("all original options/imports/audits unchanged",canon(ins.imports)===canon(oin.imports)&&canon(ins.audits)===canon(oin.audits)&&s.includes("maxHeartbeats 4000000")&&s.includes("maxRecDepth 10000")&&s.includes("Elab.async false")&&s.includes("autoImplicit false"));

 ck("exact original e4ef source preserved",H.sha256(old)==="e4ef5febe9c43d0520dff3bb3659c667d6aa24408c1545e3103b938e802dc79d");
 const before1="  have hneutral : F.headD 0=11",after1="  have hneutralNext : F.headD 0=11",before2="hBsecond,hbranch,hfollowing,hneutral⟩",after2="hBsecond,hbranch,hfollowing,hneutralNext⟩";
 ck("two unique local-name sites",old.split(before1).length===2&&old.split(before2).length===2);
 ck("exact two-site forward and inverse delta",old.replace(before1,after1).replace(before2,after2)===s&&s.replace(after1,before1).replace(after2,before2)===old);
 ck("old hypothesis retained at field46",I.transport.old_fields===72&&I.transport.new_fields===73&&I.transport.old_tuple[45]==="hneutral"&&I.transport.new_tuple[45]==="hneutral"&&I.transport.new_tuple.at(-1)==="hneutralNext");
 ck("literal old physical type and constructor prefix",I.transport.literal_old_type_prefix&&I.transport.literal_old_constructor_prefix);
 ck("single original same-B supplier",s.split("returning_phase10_twelve_one_eleven_next_head Q h R z hz hrow10 V B htrace").length===2);
 ck("corrected declaration not shadowing prior hneutral",!s.includes(before1)&&s.includes(after1));
 const regOld=JSON.parse(p["history/registry_before_current_source_pin.json"]),regCopy={...regOld,source_sha256:H.sha256(s),source_utf8_bytes:H.utf8(s).length};
 ck("registry correction changes only two source fields",canon(regCopy)===canon(r));
 ck("metadata-only final actual tree delta",canon(I.registry_delta)===canon(["history/registry_before_current_source_pin.json","manifest.json","registry.json","registry_correction.json"]));
 ck("exact old registry history",H.sha256(p["history/registry_before_current_source_pin.json"])==="dc8c9c363566b4465e3507ebcf8d6c28b6dcfa0b1aed89a93a7632e0aad07983");
 ck("metadata successor leaves Lean unchanged",s===I.name_successor_source);
 ck("exact historical536 context",H.sha256(p["context/core536.json"])==="f032342e19251e995405fa6e1f21bde500961b4760335f21647a827dfb0d1e68"&&core.pairs.length===536&&d.author_context_count===536);
 const cm=new Map(core.pairs.map(x=>[x.module,x]));ck("six full support snapshots",d.support.length===6);
 for(const a of d.support){const t=p[a.path];ck("support source "+a.module,H.sha256(t)===a.source_sha256&&H.utf8(t).length===a.bytes);
 if(a.accepted_tuple)ck("accepted536 exact tuple "+a.module,canon(cm.get(a.module))===canon(a.accepted_tuple)&&a.accepted_tuple.source_sha256===H.sha256(t)&&canon(a.accepted_tuple.imports)===canon(H.inspectLeanSource(t).imports));else ck("pending import status "+a.module,a.status==="SOURCE_REVIEWED_NATIVE_PENDING"&&!cm.has(a.module));}
 ck("own source excluded from historical536",!cm.has(m.module));
 ck("three accepted and three pending support identities",d.support.filter(x=>x.accepted_tuple).length===3&&d.support.filter(x=>!x.accepted_tuple).length===3);
 for(const c of I.contracts.theorem_headers)ck("exact imported header "+c.name,H.sha256(p[c.path])===c.source_sha256&&H.inspectLeanSource(p[c.path]).declarations[c.name]?.header===c.header);
 for(const c of I.contracts.definitions)ck("exact definition or macro "+c.marker,H.sha256(p[c.path])===c.source_sha256&&p[c.path].includes(c.text));

 ck("existing macro targets the complete accepted private theorem",p["support/RootEightThirteenTwelveSixteenNextHead.lean.txt"].includes("UniformCapLeftTailDynamics.NeutralSixteenEarlierFront.phase8_residual_cons"));
 ck("actual low0 neutral peel with full terminal16",s.includes("phase8Residual K 0 9=L++[16]")&&s.includes("phase8Residual (9::K) 0 4=(13::L)++[16]")&&s.includes("phase8Residual (9::K) 0 6=(15::L)++[16]"));
 ck("synthetic leading cells use unchanged real N K L",s.includes("(14::N) (9::K) (15::L) hD15 rfl hNr hKr hE14 hfull6"));
 ck("same actual L outlet contradiction",s.includes("using hforced.2.2.2")&&s.includes("(hLr.symm.trans hLone)"));
 ck("lower neutral row selects following carry premise",s.includes("using hfollowing (Or.inr hdcase)")&&s.includes("neutral_zero_tail_impossible N K L hL hNr hK1 hKr hfull13 hLr"));
 ck("aligned suffix keeps terminal8",s.includes("K=N152CarrySeparation.NeutralRunInverse.aligned N 1 0++[8]"));
 ck("no new nonempty premise added",!ins.declarations["UniformCapLeftTailDynamics.ThirteenTwelveElevenNeutralNext.eleven_next_fourteen_upper_port"].header.includes("≠[]"));
 ck("namespace opens Accounting",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
 ck("no proof holes or unsupported tactics",!/\b(sorry|admit|native_decide|by_contra|Nat\.reduceEq)\b/.test(s));
 const review=JSON.parse(p["adopted_reviews/f11_parent_review.json"]),status=JSON.parse(p["current_status_annex.json"]),cor=JSON.parse(p["correction.json"]);
 ck("exact prior full85d peer",H.sha256(p["adopted_reviews/f11_parent_review.json"])==="5d0f9c53355d388e6205cc208037e1242c5aa435e8d22f922e323380b8091f36"&&review.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API"&&review.source_sha256==="85d797bd4934396fabbdf0e88ab7b897ba3740c5554d019e010929aba395cdba");
 ck("source correction honestly unexecuted",cor.own_compiler_failure_claimed===false&&cor.compiler_checker_calls===0&&cor.new_source_sha256===H.sha256(s));
 ck("later failures remain separate from author536",["ca416","9f859","811838"].every(x=>status.later_original_outcomes[x].passed===false)&&status.current_fourthheads_source_review.native_acceptance==="not inferred");
 ck("author and peer native calls zero",b.compiler_checker_calls===0&&b.ref_actions===0&&status.own_compiler_checker_calls===0);
 return{schema:"p196-eleven-neutral-next-cap-data-validation/v1",status:C.every(x=>x.pass)?"PASS":"FAIL",check_count:C.length,passed:C.filter(x=>x.pass).length,failed:C.filter(x=>!x.pass),checks:C,scope:"Text/source/API/current-tree and historical metadata only; no scalar enumeration, compiler, proof, object, archive or intake execution."};
}
