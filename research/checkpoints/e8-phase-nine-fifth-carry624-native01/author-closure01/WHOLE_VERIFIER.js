function verifyFifthNativeWhole(B,H,G){
 const checks=[],canon=x=>JSON.stringify(H.canon(x)),eq=(id,a,b)=>checks.push({id,pass:canon(a)===canon(b),...(canon(a)===canon(b)?{}:{actual:a,expected:b})}),ck=(id,v)=>checks.push({id,pass:!!v});
 const clean=xs=>xs.map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path.localeCompare(b.path));
 const S=B.subject,C=B.config,nodes=new Map(S.nodes.map(n=>[n.path,n])),selected=new Map(S.selected.map(x=>[x.path,x]));
 eq("fixed_parent.commit",S.parent,C.fixed_parent.commit);eq("fixed_parent.tree",S.parent_tree,C.fixed_parent.tree);
 eq("actual_commit.identity",S.full_commit.sha,S.commit);eq("actual_commit.tree",S.full_commit.tree.sha,S.tree);eq("actual_commit.sole_parent",S.full_commit.parents.map(x=>x.sha),[C.fixed_parent.commit]);
 eq("actual_parent.identity",S.parent_commit.sha,C.fixed_parent.commit);eq("actual_parent.tree",S.parent_commit.tree.sha,C.fixed_parent.tree);
 eq("selected.unique_paths",selected.size,S.selected.length);eq("selected.ordinary_count",B.files.length,66);eq("selected.opaque_alias_count",B.opaque_aliases.length,1);eq("selected.graft_count",B.grafts.length,1);
 const desired=B.files.map(f=>({path:f.path,mode:"100644",type:"blob",sha:f.pin.git_blob,kind:"ordinary"})).concat(B.opaque_aliases.map(a=>({path:a.path,mode:"100644",type:"blob",sha:a.pin.git_blob,kind:"opaque_existing_alias"})),B.grafts.map(g=>({path:g.path,mode:"040000",type:"tree",sha:g.tree,kind:"audited_existing_graft"})));
 eq("selected.exact_inventory",S.selected.map(({path,mode,type,sha,kind})=>({path,mode,type,sha,kind})).sort((a,b)=>a.path.localeCompare(b.path)),desired.sort((a,b)=>a.path.localeCompare(b.path)));
 eq("overlay.added_selection_count",S.added.length,68);eq("overlay.reused",S.reused,[]);
 const ancestors=new Set([""]);for(const f of S.added){const parts=f.path.split("/");for(let i=1;i<parts.length;i++)ancestors.add(parts.slice(0,i).join("/"));}
 eq("overlay.exact_changed_node_paths",[...nodes.keys()].sort(),[...ancestors].sort());eq("overlay.root",nodes.get("").sha,S.tree);
 for(const n of S.nodes){
  const id="node."+(n.path||"ROOT"),before=clean(n.before_entries),expected=new Map(before.map(e=>[e.path,e]));
  if(n.before_sha)eq(id+".before_canonical",G.treeHash(before),n.before_sha);else eq(id+".new_before",before,[]);
  const direct=S.selected.filter(f=>f.path.slice(0,f.path.lastIndexOf("/"))===n.path||(!n.path&&!f.path.includes("/")));
  for(const f of direct){const name=f.path.split("/").pop();ck(id+".no_overwrite."+name,!expected.has(name));expected.set(name,{path:name,mode:f.mode,type:f.type,sha:f.sha});}
  for(const child of S.nodes){if(child.path&&child.path.slice(0,child.path.lastIndexOf("/"))===n.path||(!n.path&&child.path&&!child.path.includes("/"))){const name=child.path.split("/").pop(),old=expected.get(name);ck(id+".directory_type."+name,!old||old.type==="tree");eq(id+".child_before."+name,old?.sha||null,child.before_sha);expected.set(name,{path:name,mode:"040000",type:"tree",sha:child.sha});}}
  eq(id+".full_forward_overlay",clean([...expected.values()]),clean(n.expected_entries));eq(id+".expected_canonical",G.treeHash(n.expected_entries),n.sha);
  eq(id+".fresh_sha",n.fresh_complete_metadata.sha,n.sha);eq(id+".fresh_complete",n.fresh_complete_metadata.truncated,false);eq(id+".fresh_full_entries",clean(n.fresh_complete_metadata.tree),clean(n.expected_entries));eq(id+".fresh_canonical",G.treeHash(n.fresh_complete_metadata.tree),n.sha);
 }
 const pin3=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
 for(const f of B.files){
  eq("ordinary."+f.role+".full_bytes",G.textPin(f.text),pin3(f.pin));
  const parent=f.path.slice(0,f.path.lastIndexOf("/")),name=f.path.split("/").pop(),n=nodes.get(parent),e=n?.fresh_complete_metadata.tree.find(x=>x.path===name);
  ck("ordinary."+f.role+".node_exists",!!e);if(e){eq("ordinary."+f.role+".candidate_blob",e.sha,f.pin.git_blob);eq("ordinary."+f.role+".candidate_mode",e.mode,"100644");eq("ordinary."+f.role+".candidate_type",e.type,"blob");if(e.size!==undefined)eq("ordinary."+f.role+".candidate_bytes",e.size,f.pin.bytes);}
 }
 for(const a of B.opaque_aliases){
  eq("opaque.alias.source_authority",a.authority,B.source_admission_pin);eq("opaque.alias.body_read",a.body_read_by_author,false);eq("opaque.alias.text_absent",typeof a.text,"undefined");
  const n=nodes.get(a.path.slice(0,a.path.lastIndexOf("/"))),e=n.fresh_complete_metadata.tree.find(x=>x.path===a.path.split("/").pop());
  eq("opaque.alias.blob",e.sha,a.pin.git_blob);eq("opaque.alias.bytes",e.size,a.pin.bytes);eq("opaque.alias.mode",e.mode,"100644");eq("opaque.alias.type",e.type,"blob");
 }
 const g=B.grafts[0],gm=B.graft_root_metadata;
 eq("graft.exact_path",g.path,C.source_prefix);eq("graft.exact_tree",g.tree,C.source_tree);eq("graft.files",g.files,381);eq("graft.manifest_count",B.original_files.length,381);
 eq("graft.fresh_root",gm.sha,g.tree);eq("graft.root_canonical",G.treeHash(gm.tree),g.tree);eq("graft.fresh_complete",gm.truncated,false);
 eq("graft.audit_pin",g.audit,B.original_whole_pin);eq("graft.publication_pin",g.publication,B.original_publication_pin);eq("graft.root_whole_checks",B.original_whole.check_count,4165);
 ck("graft.all_original_paths_retained",B.original_files.every(f=>f.path.startsWith(g.path+"/")));
 eq("graft.unique_original_paths",new Set(B.original_files.map(x=>x.path)).size,381);
 const ge=nodes.get(g.path.slice(0,g.path.lastIndexOf("/"))).fresh_complete_metadata.tree.find(x=>x.path===g.path.split("/").pop());
 eq("graft.actual_tree_entry",clean([ge]),[{path:g.path.split("/").pop(),mode:"040000",type:"tree",sha:g.tree}]);
 eq("runtime.exact_count",B.runtime_rows.length,98);eq("runtime.expected_paths",B.runtime_rows.map(x=>x.path).sort(),B.runtime_expected.entries.map(x=>x.path).sort());
 for(const r of B.runtime_rows){
  const id="runtime."+r.path,parts=r.path.split("/");let expectedTree=S.tree;
  eq(id+".chain_length",r.chain.length,parts.length);
  for(let i=0;i<r.chain.length;i++){
   const c=r.chain[i],m=B.runtime_nodes[c.tree];eq(id+".tree."+i,c.tree,expectedTree);ck(id+".metadata_present."+i,!!m);if(!m)continue;
   eq(id+".canonical."+i,G.treeHash(m.tree),c.tree);eq(id+".complete."+i,m.truncated,false);
   const entry=m.tree.find(x=>x.path===parts[i]);eq(id+".entry."+i,clean([entry]),clean([c.entry]));if(i+1<parts.length){eq(id+".directory."+i,entry.type,"tree");expectedTree=entry.sha;}else{eq(id+".blob",entry.sha,r.pin.git_blob);eq(id+".mode",entry.mode,"100644");eq(id+".type",entry.type,"blob");if(entry.size!==undefined)eq(id+".bytes",entry.size,r.pin.bytes);}
  }
 }
 eq("runtime.correct_carry_prefix_count",B.runtime_rows.filter(x=>x.path.startsWith("reports/research/EightCarry08AfterTail623Intake01/52141792589/")).length,70);
 ck("runtime.no_wrong_carry_prefix",B.runtime_rows.every(x=>!x.path.includes("EightCarry08AfterCarry624Intake01")));
 eq("scope.ordinary_additions",B.files.length,66);eq("scope.binary_aliases",B.opaque_aliases.length,1);eq("scope.original_graft_leaves",B.original_files.length,381);eq("scope.total_added_leaves",B.files.length+B.opaque_aliases.length+B.original_files.length,448);
 for(const key of ["overwrites","deletions","ref_writes","original_requests","opaque_body_reads","local_remote_gets","runtime_actions"])eq("authority."+key,S[key],0);
 return{schema:"p196.phase-nine-fifth-first-native-complete-whole-checks-v1",status:checks.every(c=>c.pass)?"PASS_COMPLETE_CANDIDATE_AND_CHECKOUT":"FAIL",checks,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass)};
}

