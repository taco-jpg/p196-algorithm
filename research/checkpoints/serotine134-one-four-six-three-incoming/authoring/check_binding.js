function checkBinding(I,B,H){
 const checks=[],check=(n,v)=>checks.push({name:n,pass:!!v}),eq=(n,a,b)=>check(n,a===b);
 const api=JSON.parse(I.bodies["core:API_BINDINGS.json"]),cm=JSON.parse(I.bodies["core-meta"]);
 eq("current binding schema",B.schema,"p196-one-four-six-three-actual-source-binding-v1");
 eq("native-pending author status",B.status,"SOURCE_ONLY_UNCOMPILED");
 for(const field of ["source_origin_commit","source_origin","audit_origin_commit","audit_origin"])eq(field,B[field],I.source_commit);
 eq("bound actual tree",B.source_core_tree,cm.tree.sha);
 eq("bound actual parent",B.source_core_parent,cm.parents[0].sha);
 for(const kind of ["source","audit"]){
  const local=kind==="source"?"sources/OneFourSixThreeIncoming.lean.txt":"sources/ImportedAudit.lean.txt";
  const path=I.source_prefix+"/"+local,pin=H(I.bodies["core:"+local]);
  eq(kind+" path alias",B[kind+"_path"],path);
  eq(kind+" origin path",B[kind+"_origin_path"],path);
  eq(kind+" nested commit",B[kind].commit,I.source_commit);
  eq(kind+" nested path",B[kind].path,path);
  for(const f of ["bytes","sha256","git_blob"])eq(kind+" nested "+f,B[kind][f],pin[f]);
  eq(kind+" top SHA",B[kind+"_sha256"],pin.sha256);
  eq(kind+" top Git",B[kind+"_git_blob"],pin.git_blob);
 }
 for(const m of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","audit_callers","endpoints"])eq("complete "+m,JSON.stringify(B[m]),JSON.stringify(api[m]));
 for(const f of ["explicit_imported_types","full_type_count","full_endpoint_count"])eq(f,B[f],3);
 eq("source representation",B.source_review_representation,"standard-endpoint-maps-trimmed");
 eq("exact eight actual core leaves",B.actual_core_leaves.length,8);
 eq("current genuine pending",B.current_genuine_review,"pending");
 eq("no native promotion",B.native_acceptance,false);
 return{schema:"p196-one-four-six-three-current-binding-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}