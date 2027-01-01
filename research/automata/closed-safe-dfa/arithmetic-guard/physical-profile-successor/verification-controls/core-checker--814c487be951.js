function checkProfile30Core(I,H) {
 const checks=[]; const ck=(label,ok)=>checks.push({label,ok:!!ok}); const eq=(label,a,b)=>ck(label,H.equal(a,b));
 const S=I.source.raw,B=I.before_source.raw,D=I.driver.raw,A=JSON.parse(I.prior_api.raw),V=JSON.parse(I.inverse.raw),T=JSON.parse(I.types.raw),R=JSON.parse(I.receipt.raw);
 const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 for(const k of ["source","before_source","driver","inverse","prior_api","prior_peer","types","receipt","stdout","closure","contracts"]) eq("hash "+k,H.textPin(I[k].raw),pin(I[k].pin));
 eq("before whole text",V.complete_before_utf8,B);eq("after whole text",V.complete_after_utf8,S);
 eq("before identity",V.before,pin(I.before_source.pin));eq("after identity",V.after,pin(I.source.pin));
 eq("driver unchanged",V.unchanged_driver,pin(I.driver.pin));eq("exact diagnostic",V.original_diagnostic,pin(I.stdout.pin));eq("exact receipt",V.original_receipt,pin(I.receipt.pin));
 eq("one sequential region",V.regions.length,1);eq("coordinate convention",V.coordinate_system,"SEQUENTIAL_UTF16_REGION_OFFSETS");
 let fw=B;for(const [j,e] of V.regions.entries()){eq("forward region "+j,fw.slice(e.offset,e.offset+e.before.length),e.before);fw=fw.slice(0,e.offset)+e.after+fw.slice(e.offset+e.before.length);}eq("whole forward",fw,S);
 let rv=S;for(const [j,e] of [...V.regions].reverse().entries()){eq("reverse region "+j,rv.slice(e.offset,e.offset+e.after.length),e.after);rv=rv.slice(0,e.offset)+e.before+rv.slice(e.offset+e.after.length);}eq("whole reverse",rv,B);
 const e=V.regions[0],delta=e.after.length-e.before.length;
 const expectBefore="    simpa only [List.length_map] using\n      rank_eq_getD (targetMarked pattern center p)";
 const expectAfter="    have hAt (n : Nat) (hn : n=(targetMarked pattern center p).length) :\n        rank (targetMarked pattern center p)=\n          infiniteRank n\n            (fun i : Fin n => ((targetMarked pattern center p).getD i.val (0,none)).2) := by\n      subst n\n      exact rank_eq_getD (targetMarked pattern center p)\n    exact hAt _ (by simp only [List.length_map])";
 eq("sole measured old body",e.before,expectBefore);eq("sole repaired body",e.after,expectAfter);
 eq("changed declaration",V.changed_declaration,"N152CarrySeparation.CarrySwitchOriginalProfileSuccessor.original_successor_rank");
 eq("prior API before source",A.full_source_utf8,B);eq("literal entire driver",A.full_driver_utf8,D);eq("15 declarations",A.complete_declarations.length,15);
 let changed=0;
 for(const d of A.complete_declarations){
   eq("old declaration slice "+d.name,B.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
   let expected=d.full_declaration;
   if(d.name==="original_successor_rank"){ck("region inside rank theorem",e.offset>=d.source_start_utf16&&e.offset+e.before.length<=d.source_end_utf16);expected=expected.replace(e.before,e.after);changed++;}
   const st=d.source_start_utf16+(d.source_start_utf16>e.offset?delta:0);
   eq("new declaration slice "+d.name,S.slice(st,st+expected.length),expected);
   eq("unchanged header "+d.name,S.slice(st,st+d.full_header.length),d.full_header);
   eq("header identity "+d.name,H.textPin(d.full_header),d.header_identity);
 }
 eq("exactly one changed declaration",changed,1);
 eq("current type subject",T.source,pin(I.source.pin));eq("current type driver",T.driver,pin(I.driver.pin));eq("type full driver",T.full_driver_utf8,D);eq("nine public types",T.public_types.length,9);
 const stableFields=["type_index","module","namespace","qualified_name","kind","source_declaration_path","type_contract_path","complete_source_header","complete_source_type","source_header_identity","complete_imported_example","imported_example_identity","driver_example_start_utf16","driver_example_end_utf16"];
 for(const [j,t] of T.public_types.entries()){
   const old=A.public_types[j];eq("type stable fields "+j,Object.fromEntries(stableFields.map(k=>[k,t[k]])),Object.fromEntries(stableFields.map(k=>[k,old[k]])));
   eq("type source pin "+j,t.source,pin(I.source.pin));eq("type driver pin "+j,t.driver,pin(I.driver.pin));
   eq("source header exact slice "+j,S.slice(t.source_header_start_utf16,t.source_header_end_utf16),t.complete_source_header);
   eq("driver example exact slice "+j,D.slice(t.driver_example_start_utf16,t.driver_example_end_utf16),t.complete_imported_example);
   eq("example digest "+j,H.textPin(t.complete_imported_example),t.imported_example_identity);
   eq("current complete public declaration "+j,t.complete_source_declaration,old.complete_source_declaration.replace(e.before,e.after));
   ck("current public declaration occurs "+j,S.includes(t.complete_source_declaration));
 }
 const audits=s=>s.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14));
 eq("all source audits literal",audits(S),audits(B));eq("four source audits",audits(S).length,4);eq("type source audit order",T.ordered_source_audits,audits(S));eq("type imported audit order",T.ordered_driver_audits,audits(D));eq("four driver audits",audits(D).length,4);
 eq("old receipt source",R.source,pin(I.before_source.pin));eq("original rejected",R.status,"REJECTED");eq("original exit",R.exit_code,1);eq("no original adoptable object",R.adoptable_object,false);
 eq("exact original stdout bytes",R.stdout.bytes,I.stdout.pin.bytes);eq("exact original stdout SHA",R.stdout.sha256,I.stdout.pin.sha256);eq("one original source entry",R.original_invocations,1);eq("one source compiler entry",R.new_guard_source_compiler_invocations,1);eq("zero provider compilation",R.dependency_cache_compiler_invocations,0);
 ck("measured dependent length diagnostic",I.stdout.raw.includes("111:4: error: type mismatch")&&I.stdout.raw.includes("List.map Prod.fst")&&I.stdout.raw.includes("sorryAx"));eq("source size difference",I.source.pin.bytes-I.before_source.pin.bytes,267);
 const C=JSON.parse(I.contracts.raw),rank=C.contracts.find(x=>x.name==="rank_eq_getD");
 ck("exact Fin-domain rank supplier",rank.exact_text.startsWith("theorem rank_eq_getD (ps : List MarkedRun) :\n    rank ps=infiniteRank ps.length\n      (fun i : Fin ps.length => (ps.getD i.val (0,none)).2) := by"));
 eq("supplier declaration digest",H.textPin(rank.exact_text),rank.declaration_identity);eq("supplier owner qualified source",rank.owner_identity.git_blob,"a105104b592887e73f5e6e88cd3633052ae420e9");
 eq("prior complete peer subject",JSON.parse(I.prior_peer.raw).subject.source,pin(I.before_source.pin));
 return {schema:"P196_PROFILE_SUCCESSOR_GUARD30_PEER_CORE_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.ok),checks,execution:{source:0,driver:0,provider:0,original_endpoint:0}};
}
