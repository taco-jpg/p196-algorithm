function validate(input,H){
 const checks=[];const ck=(name,ok,detail)=>{checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name)};
 const p=input.author,all={...p,...input.extra},s=p["RootEightThirteenTwelveElevenNeutralSources.lean"],m=JSON.parse(p["manifest.json"]);
 const i=H.inspectLeanSource(s),old=p["history/ac8c7c24_source.lean.txt"],oi=H.inspectLeanSource(old);
 ck("current_source_hash",H.sha256(s)==="c24b71ff2375a82290e50fe6a217c5465752af584f23e173fc60428c7e760c29");
 ck("source_bytes",H.utf8(s).length===18614);
 ck("manifest_current_source",m.source_sha256===H.sha256(s)&&m.source_utf8_bytes===H.utf8(s).length);
 ck("actual_commit",input.commit.sha==="4638c634d7449b1e6611973457ac0c7ae42811fd");
 ck("actual_tree",input.commit.tree.sha==="150f140511316a08ef5c4668f28dc5bec391a34f");
 ck("actual_parent",JSON.stringify(input.commit.parents.map(x=>x.sha))===JSON.stringify(["4c17ac2e0e663631085340c423381bb9633fc382"]));
 ck("author_member_count",input.rows.length===31&&Object.keys(p).length===31);
 for(const r of input.rows){
  ck("file_hash:"+r.path,H.sha256(p[r.path])===r.sha256);
  ck("file_bytes:"+r.path,H.utf8(p[r.path]).length===r.bytes);
  ck("actual_blob_path:"+r.path,input.actual_rows.some(x=>x.path===r.path&&x.sha===r.git_blob&&x.size===r.bytes));
 }
 for(const r of m.files)ck("manifest_member:"+r.path,H.sha256(p[r.path])===r.sha256&&H.utf8(p[r.path]).length===r.bytes);
 for(const c of input.ancestors)ck("ancestor_delta:"+c.level,c.all_other_siblings_exact);
 ck("own_headers_eight",Object.keys(i.declarations).length===8);
 ck("own_audits_two",i.audits.length===2);
 ck("registry_current",JSON.parse(p["registry.json"]).source_sha256===H.sha256(s));
 const back=s.replace("        rcases hlEq with rfl","        subst l").replace("        rcases hg9 with rfl","        subst g");
 ck("two_site_inverse_exact",back===old);
 ck("inverse_imports_audits",JSON.stringify(i.imports)===JSON.stringify(oi.imports)&&JSON.stringify(i.audits)===JSON.stringify(oi.audits));
 for(const[n,d]of Object.entries(i.declarations))ck("old_header_unchanged:"+n,d.header===oi.declarations[n]?.header);
 ck("old_result_literal_prefix",input.prefix.literal_result_prefix);
 ck("old_73_entries_exact",input.prefix.old_constructor.length===73&&JSON.stringify(input.prefix.old_constructor)===JSON.stringify(input.prefix.new_constructor.slice(0,73)));
 ck("new_entry_only",input.prefix.new_constructor.length===74&&input.prefix.new_constructor[73]==="hcontinuation");
 const core=JSON.parse(p["context/core546.json"]),deps=JSON.parse(p["dependency_bindings.json"]);
 ck("core546_count",core.accepted_count===546&&core.pairs.length===546);
 ck("core546_hash",H.sha256(p["context/core546.json"])===deps.current_core_sha256);
 for(const row of deps.support){
  ck("support_hash:"+row.module,H.sha256(p[row.path])===row.source_sha256);
  ck("support_bytes:"+row.module,H.utf8(p[row.path]).length===row.bytes);
 }
 for(const row of input.api.accepted_source_tuples){
  const r=core.pairs.find(x=>x.module===row.module);
  ck("accepted_tuple:"+row.module,!!r&&r.source_sha256===row.source_sha256&&r.object_sha256===row.object_sha256&&JSON.stringify(r.imports)===JSON.stringify(row.imports));
  ck("accepted_source:"+row.module,H.sha256(all[row.path])===row.source_sha256);
  ck("accepted_imports:"+row.module,JSON.stringify(H.inspectLeanSource(all[row.path]).imports)===JSON.stringify(row.imports));
 }
 for(const a of input.api.theorem_headers)ck("exact_API:"+a.name,H.inspectLeanSource(all[a.path]).declarations[a.name]?.header===a.header);
 for(const d of input.api.definitions)ck("definition:"+d.marker,all[d.path].includes(d.text)&&H.sha256(all[d.path])===d.source_sha256);
 for(const g of input.import_graph.required_support)ck("import_reachability:"+g.module,g.reachable);
 ck("adopt_parent47_peer",H.sha256(p["adopted_reviews/parent47_cap_review.json"])==="28e5ef0557e155928fcfaef0befffd9a7634be81d78b02b18234f39ff55dd934");
 ck("adopt_eleven85_peer",H.sha256(p["adopted_reviews/eleven85_cap_review.json"])==="5d0f9c53355d388e6205cc208037e1242c5aa435e8d22f922e323380b8091f36");
 for(const t of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000","open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge",
  "F=11::14::n::S ∧ E=4::9::9::M ∧ D=10::14::9::H","exitCarry S ((n+1)/10)=0","exitCarry M.reverse 0=1 ∧ exitCarry H.reverse 1=1",
  "phase8Residual M 0 9=H++[16]","(n=4 ∨ n=9)","have hM8 : M=[8]","have hbad : g%10=16","rcases hlEq with rfl","rcases hg9 with rfl",
  "hports.2 hTi8 hlate10.2.1","hbranch,hfollowing,hneutralNext,hcontinuation"])ck("source_guard:"+t,s.includes(t));
 ck("no_placeholders",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b)/.test(s));
 ck("no_by_contra",!s.includes("by_contra"));
 ck("no_simp_extension_rewrite",!/(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce/s.test(s));
 ck("no_added_H_nonempty",!s.includes("bounded H ∧ H≠[]"));
 ck("source_only_manifest",m.status==="SOURCE_ONLY_PEER_AND_NATIVE_PENDING");
 return{schema:"p196-independent-source-data-checks/v1",status:"PASS",check_count:checks.length,checks,scope:"Exact text/hash/API/provenance checks only; no theorem or runtime execution."};
}
