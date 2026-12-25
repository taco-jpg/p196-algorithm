function validate(input,H){
 const checks=[];const ck=(name,ok,detail)=>{checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name)};
 const p=input.packet,s=p["RootEightPhaseThirtyOneEightNineExclusion.lean"],i=H.inspectLeanSource(s),headers=JSON.parse(p["complete_headers.json"]),reg=JSON.parse(p["registry.json"]),deps=JSON.parse(p["dependency_bindings.json"]),core=JSON.parse(p["evidence/accepted537/core537.json"]);
 ck("source_hash",H.sha256(s)==="ef92dcd2dbcf92f13e64f92fc37a276b2a8574f71f22156d414329e658d1c6e3");
 ck("source_bytes",H.utf8(s).length===7164);
 ck("three_full_headers",Object.keys(i.declarations).length===3);
 ck("three_audits",i.audits.length===3);
 for(const[n,d]of Object.entries(i.declarations))ck("own_header:"+n,d.header===headers.declarations[n]?.header);
 ck("registry_source",reg.sha256===H.sha256(s)&&reg.utf8_bytes===H.utf8(s).length);
 ck("registry_imports",JSON.stringify(reg.imports)===JSON.stringify(i.imports));
 ck("registry_endpoints",JSON.stringify(reg.endpoints)===JSON.stringify(i.audits));
 ck("actual_commit_parent",input.actual.commit.sha==="2ce715c9a74521e09c6d70a150eed2521995441c"&&JSON.stringify(input.actual.commit.parents.map(x=>x.sha))===JSON.stringify(["d80f635c65a5de461c85405dbbd31b302219f521"]));
 ck("actual_tree",input.actual.commit.tree.sha==="8b5e7ed9fa11af77153a47d8781d194f19d2f7f4"&&input.actual.subtree.sha==="23060d5c06403458de46acd81e100fc4c12f3efa");
 ck("member_count",Object.keys(p).length===35&&input.actual.actual_rows.length===35);
 for(const r of input.rows){
  ck("content_hash:"+r.relative_path,H.sha256(p[r.relative_path])===r.sha256);
  ck("content_bytes:"+r.relative_path,H.utf8(p[r.relative_path]).length===r.bytes);
  ck("actual_tree_member:"+r.relative_path,input.actual.actual_rows.some(x=>x.path===r.relative_path&&x.sha===r.git_blob&&x.size===r.bytes));
 }
 ck("core537_hash",H.sha256(p["evidence/accepted537/core537.json"])==="71f31c3be90f4a9e9c4c52ae0c5b4ca1f4b06f83eb46ce4e41072c7dab35ad5a");
 ck("core537_count",core.accepted_count===537&&core.pairs.length===537);
 for(const row of input.api.accepted_source_tuples){
  const r=core.pairs.find(x=>x.module===row.module);
  ck("accepted_tuple:"+row.module,!!r&&r.source_sha256===row.source_sha256&&r.object_sha256===row.object_sha256&&JSON.stringify(r.imports)===JSON.stringify(row.imports));
  ck("accepted_source:"+row.path,H.sha256(p[row.path])===row.source_sha256);
  ck("accepted_imports:"+row.path,JSON.stringify(H.inspectLeanSource(p[row.path]).imports)===JSON.stringify(row.imports));
 }
 for(const row of deps.direct_tuples)ck("direct_accepted:"+row.module,i.imports.includes(row.module)&&core.pairs.some(x=>JSON.stringify(x)===JSON.stringify(row)));
 for(const a of input.api.theorem_headers)ck("supplier_header:"+a.name,H.inspectLeanSource(p[a.path]).declarations[a.name]?.header===a.header);
 for(const d of input.api.definitions)ck("exact_definition:"+d.marker,H.sha256(p[d.path])===d.source_sha256&&p[d.path].includes(d.text));
 for(const[path,hs]of Object.entries(input.dedup))for(const[name,h]of Object.entries(hs))ck("dedup_header:"+name,H.inspectLeanSource(p[path]).declarations[name]?.header===h);
 for(const c of input.actual.ancestor_checks)ck("ancestor_siblings:"+c.level,c.all_other_siblings_exact);
 for(const slice of [
 "set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000","open N76UniformCapAccounting",
 "(hmap : phase32Prefix (17::9::K)=E++[16])","(hEr : exitCarry E.tail.reverse 1=1) : False",
 "let q := exitCarry (9::K).reverse 0","have hq : q≤1","have hlo : digits (17::9::K) 1=8::0::digits K 1 := rfl",
 "have helo : exitCarry (17::9::K) 1=exitCarry K 1 := rfl","rw [h9] at h17","rw [hmod] at h17",
 "have hcut : 12::(7+q)::R=E++[16]","cases E with","cases E1 with","have hb : b≤8","have hzero : (b+exitCarry W.reverse 1)/10=0",
 "have hone : (b+exitCarry W.reverse 1)/10=1","let K := N152CarrySeparation.NeutralRunInverse.aligned S 0 0",
 "have hDword : Q 32=17::9::K","have hSr : exitCarry S.reverse 0=1","exact ⟨htrace,hheads,hfirst,phase31_trace_eight_second_ne_nine Q htrace⟩"
 ])ck("source_slice:"+slice,s.includes(slice));
 ck("no_false_nonempty_premise",!i.declarations["UniformCapLeftTailDynamics.PhaseThirtyOneEightNineExclusion.phase32_seventeen_nine_reverse_tail_impossible"].header.includes("≠[]"));
 ck("no_unproved_placeholder",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b)/.test(s));
 ck("no_by_contra",!s.includes("by_contra"));
 ck("no_simp_extension_rw",!/(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce/s.test(s));
 ck("source_only_status",reg.status==="SOURCE_ONLY_INDEPENDENT_PEER_AND_NATIVE_PENDING");
 return{schema:"p196-independent-source-checks/v1",status:"PASS",check_count:checks.length,checks,scope:"Source text/hash/API/metadata only; no Lean or native proof invocation."};
}