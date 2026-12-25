function validateSourcePacket(files) {
  const checks=[];
  const check=(name,pass)=>{checks.push({name,pass:!!pass});};
  const sourcePath="RootEightThirteenTwelveSixteenNineExclusion.lean";
  const src=files[sourcePath], old=files["history/5ef2_initial_source.lean"], middle=files["history/413c_before_dependent_witness_fix.lean"];
  const data=JSON.parse(files["interface.json"]),dep=JSON.parse(files["dependency_bindings.json"]),corr=JSON.parse(files["history/corrections.json"]);
  const core=JSON.parse(files["evidence/accepted501_core.json"]),ins=inspectLeanSource(src);
  const headers=s=>Object.fromEntries(Object.entries(inspectLeanSource(s).declarations).map(([n,v])=>[n,v.header]));
  check("current-source-hash-and-bytes",sha256(src)==="50a1aff38b9129871269f803c4b2ae9adfb2ed1c611291084807626ce7979ff2"&&utf8(src).length===25269);
  check("initial-source-hash",sha256(old)===corr.initial.sha256&&utf8(old).length===corr.initial.utf8_bytes);
  check("intermediate-source-hash",sha256(middle)===corr.short_list_successor.sha256&&utf8(middle).length===corr.short_list_successor.utf8_bytes);
  check("three-imports-two-audits-sixteen-headers",ins.imports.length===3&&ins.audits.length===2&&Object.keys(ins.declarations).length===16);
  check("exact-current-interface-headers",JSON.stringify(headers(src))===JSON.stringify(data.all_declaration_headers));
  check("historical-headers-identical",JSON.stringify(headers(src))===JSON.stringify(headers(old))&&JSON.stringify(headers(src))===JSON.stringify(headers(middle)));
  check("historical-imports-and-audits-identical",[old,middle].every(s=>JSON.stringify(inspectLeanSource(s).imports)===JSON.stringify(ins.imports)&&JSON.stringify(inspectLeanSource(s).audits)===JSON.stringify(ins.audits)));
  const parent=inspectLeanSource(files["support/RootEightThirteenTwelveSixteenNextHead.lean"]).declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_next_head"].header;
  const current=ins.declarations["UniformCapLeftTailDynamics.returning_phase10_twelve_one_sixteen_second_ne_nine"].header;
  const expected=parent.replace("returning_phase10_twelve_one_sixteen_next_head","returning_phase10_twelve_one_sixteen_second_ne_nine").replace(/ :=$/," ∧\n          (F.headD 0=16 → D.tail.headD 0≠9) :=");
  check("literal-complete-parent-header-extension",current===expected&&data.parent_physical_header===parent&&data.current_physical_header===current);
  check("seventy-one-to-seventy-two-fields",data.parent_witness_fields.length===71&&data.current_witness_fields.length===72&&JSON.stringify(data.current_witness_fields)===JSON.stringify([...data.parent_witness_fields,"hnot"]));
  const publicPart=src.slice(src.indexOf("theorem returning_phase10_twelve_one_sixteen_second_ne_nine"));
  const obtains=[...publicPart.matchAll(/obtain\s+⟨([^⟩]+)⟩\s*:=/g)].map(m=>m[1].split(",").map(x=>x.trim()));
  const returns=[...publicPart.matchAll(/exact\s+⟨([^⟩]+)⟩/g)].map(m=>m[1].split(",").map(x=>x.trim()));
  check("same-parent-obtained-once",obtains.filter(x=>JSON.stringify(x)===JSON.stringify(data.parent_witness_fields)).length===1);
  check("all-old-witnesses-returned-in-order",returns.some(x=>JSON.stringify(x)===JSON.stringify(data.current_witness_fields)));
  check("physical-corollary-uses-same-seventy-two",obtains.some(x=>JSON.stringify(x)===JSON.stringify(data.current_witness_fields)));
  let inverted=src;
  const dc=corr.dependent_cons_replacement;
  check("unique-dependent-cons-correction",inverted.split(dc.after).length===2);
  inverted=inverted.replace(dc.after,dc.before);
  check("dependent-cons-inverse",inverted===middle);
  for(let i=corr.short_list_replacements.length-1;i>=0;i--){const r=corr.short_list_replacements[i];check("short-list-inverse-site-"+i,inverted.split(r.after).length===2);inverted=inverted.replace(r.after,r.before);}
  check("seven-short-list-inverse",inverted===old&&corr.short_list_replacements.length===7);
  check("unexecuted-history-classification",corr.observed_compiler_failure===false);
  check("accepted501-core-pin",sha256(files["evidence/accepted501_core.json"])===dep.accepted_api_boundary.sha256&&core.pairs.length===501);
  check("fifteen-exact-api-tuples",dep.exact_accepted_api_tuples.length===15&&dep.exact_accepted_api_tuples.every(t=>core.pairs.some(x=>JSON.stringify(x)===JSON.stringify(t))));
  for(const row of dep.source_snapshots){
    check("snapshot:"+row.path,typeof files[row.path]==="string"&&sha256(files[row.path])===row.sha256&&utf8(files[row.path]).length===row.utf8_bytes);
    if(row.acceptance==="EXACT_ACCEPTED501_PREFIX_TUPLE")check("accepted-source:"+row.module,core.pairs.some(t=>t.module===row.module&&t.source_sha256===row.sha256));
  }
  check("nineteen-source-snapshots",dep.source_snapshots.length===19);
  check("three-direct-import-bindings",JSON.stringify(dep.direct_imports.map(x=>x.module))===JSON.stringify(ins.imports));
  for(const row of dep.adopted_reviews)check("adopted-full-review:"+row.path,sha256(files[row.path])===row.sha256&&utf8(files[row.path]).length===row.utf8_bytes);
  check("four-adopted-full-source-reviews",dep.adopted_reviews.length===4);
  const markers=[
    ["phase14-terminal","phase14Prefix U=(11::B)++[16]"],
    ["B-length-boundary","have hBlen : 3≤B.length"],
    ["actual-B-third-suffix-inlet1","exitCarry B.tail.tail.reverse 1=0"],
    ["actual-D-following-suffix-inlet1","exitCarry D.tail.tail.reverse 1=1"],
    ["full-A-terminal","A2++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned H 1 1"],
    ["residual-actual-high-inlet","exitCarry A2.reverse ((z+1)/10)≤1"],
    ["actual-T-tail-reverse1-zero","(hTr : exitCarry T.tail.reverse 1=0)"],
    ["aligned-next-low-inlet-zero","aligned P 0 1"],
    ["full-phase12-input","V=phase12Prefix (0::4::W)"],
    ["same-B-map-derivation","rcases h16 with ⟨hB,_,hrow15,_⟩"],
    ["same-B-accepted-one-state","hlater.2.2.2.1 hB9"],
    ["identical-B-zero-one-contradiction","(hzero.2.symm.trans hone)"],
    ["current-reflexive-cons-witness","exact ⟨f,H,rfl,hf⟩"],
    ["actual-Q7-position","[h7word,hUword,List.tail_cons] using h16"],
    ["actual-Q9-position","[hDid] using h9second"]
  ];
  for(const [name,value]of markers)check(name,src.includes(value));
  check("no-proof-placeholders",!/\b(sorry|admit|axiom|native_decide)\b/.test(src));
  check("no-known-unsupported-tactics",!src.includes("Nat.reduceEq")&&!/\bby_contra\b/.test(src)&&!/\b(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce(?:Add|Sub|Mul|Div|Mod|Eq)/s.test(src));
  check("fixed-resource-options",src.includes("set_option maxRecDepth 10000")&&src.includes("set_option maxHeartbeats 4000000"));
  check("no-native-or-proof-actions",Object.values(dep.execution).every(x=>x===0));
  return {schema:"p196-cloud-source-data-validation/v1",status:checks.every(x=>x.pass)?"PASS_CLOUD_SOURCE_DATA_ONLY":"FAIL",check_count:checks.length,failed_count:checks.filter(x=>!x.pass).length,source_sha256:sha256(src),source_utf8_bytes:utf8(src).length,checks,native_proof_status:"NOT_EXECUTED"};
}
