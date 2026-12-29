return function buildOverlay(H,T,project,backlog,baseTrees,baseCommit,originProof){
 const J=JSON.stringify,typed=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
 const before={},after={},checks=[],ck=(name,pass)=>{checks.push({check:name,pass:!!pass});if(!pass)throw Error(name);};
 const parent=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",name=p=>p.slice(p.lastIndexOf("/")+1),depth=p=>p?p.split("/").length:0;
 for(const [path,provider]of Object.entries(baseTrees)){
  const doc=JSON.parse(provider.complete_utf8);
  ck("complete-before/"+path,doc.truncated===false&&T(H,doc.tree).sha===doc.sha);
  before[path]={path,tree:doc.sha,entries:doc.tree.map(typed)};
  after[path]=doc.tree.map(typed);
 }
 ck("base-commit-tree",baseCommit.sha==="50e559037ac17fb49343a0d35ec6447c672e143e"&&baseCommit.tree.sha===before[""].tree);
 const op=[];
 const origins=JSON.parse(project.files["ORIGINAL-PATHS.json"].complete_utf8);
 for(const file of Object.values(project.files)){
  const full=project.root+"/"+file.path;
  const row=origins.source_and_audit_rows.find(x=>x.current_path===full)||origins.selected_checkpoint_identities.find(x=>x.current_path===full);
  op.push({action:"ADD",path:full,before:null,after:{mode:file.mode,type:"blob",sha:file.identity.git_blob,bytes:file.identity.bytes,sha256:file.identity.sha256},body_role:file.role,original_identity:row?(row.original_identity||row.identity||null):null,repository_origins:row?row.repository_origins:[],native_custody:row?row.native_custody||row.standalone_git_custody||null:null,transformation:row?row.transformation:"authored metadata or exact historical input; full source catalog binds body"});
 }
 op.push({action:"MOD",path:"docs/OPEN_PROBLEMS.md",before:{mode:"100644",type:"blob",sha:backlog.before.identity.git_blob,bytes:backlog.before.identity.bytes,sha256:backlog.before.identity.sha256},after:{mode:"100644",type:"blob",sha:backlog.after.identity.git_blob,bytes:backlog.after.identity.bytes,sha256:backlog.after.identity.sha256},body_role:"one-additive-authoritative-obligation",repository_origins:[{commit:baseCommit.sha,tree:baseCommit.tree.sha,path:"docs/OPEN_PROBLEMS.md",identity:backlog.before.identity}],transformation:"one complete insertion; inverse retained"});
 op.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 ck("unique-operation-paths",new Set(op.map(x=>x.path)).size===op.length);
 const dirty=new Set();
 for(const row of op){
  let dir=parent(row.path);
  while(true){dirty.add(dir);if(!after[dir])after[dir]=[];if(!dir)break;dir=parent(dir);}
  const p=parent(row.path),key=name(row.path),old=after[p].find(x=>x.path===key);
  if(row.before)ck("exact-preimage/"+row.path,old&&J(old)===J({path:key,mode:row.before.mode,type:row.before.type,sha:row.before.sha}));
  else ck("absent-before/"+row.path,!old);
  after[p]=after[p].filter(x=>x.path!==key);
  after[p].push({path:key,mode:row.after.mode,type:row.after.type,sha:row.after.sha});
 }
 const ordered=[...dirty].sort((a,b)=>depth(b)-depth(a)||(a<b?-1:1));
 const pairs=[];
 for(const path of ordered){
  const identity=T(H,after[path]);const old=before[path]||null;
  pairs.push({path,before:old,after:{path,tree:identity.sha,entries:after[path]}});
  if(path){const p=parent(path),key=name(path);after[p]=after[p].filter(x=>x.path!==key);after[p].push({path:key,mode:"040000",type:"tree",sha:identity.sha});}
 }
 const current=Object.fromEntries(pairs.map(x=>[x.path,x.after]));
 const boundaries=[];
 for(const pair of pairs)if(pair.before)for(const old of pair.before.entries){
  const now=pair.after.entries.find(x=>x.path===old.path);
  if(now&&J(now)===J(old))boundaries.push({path:pair.path?pair.path+"/"+old.path:old.path,entry:old});
 }
 const inverse=Object.fromEntries(pairs.map(x=>[x.path,x.after.entries.map(typed)]));
 for(const row of op){const p=parent(row.path),key=name(row.path);inverse[p]=inverse[p].filter(x=>x.path!==key);if(row.before)inverse[p].push({path:key,mode:row.before.mode,type:row.before.type,sha:row.before.sha});}
 const inverseProof=[];
 for(const path of ordered){
  const old=before[path]||null;
  if(old){const hash=T(H,inverse[path]).sha;ck("inverse-directory/"+path,hash===old.tree);inverseProof.push({path,restored_tree:hash,expected:old.tree});if(path){const p=parent(path),key=name(path);inverse[p]=inverse[p].filter(x=>x.path!==key);inverse[p].push({path:key,mode:"040000",type:"tree",sha:hash});}}
  else{ck("inverse-new-directory-empty/"+path,inverse[path].length===0);inverseProof.push({path,restored_absent:true});if(path){const p=parent(path),key=name(path);inverse[p]=inverse[p].filter(x=>x.path!==key);}}
 }
 ck("only-two-root-entries-change",before[""].entries.filter(x=>!current[""].entries.some(y=>J(x)===J(y))).map(x=>x.path).sort().join("|")==="docs|reproduction");
 ck("all-other-root-entries-exact",boundaries.filter(x=>!x.path.includes("/")).length===11);
 ck("exact-operations",op.length===57&&op.filter(x=>x.action==="ADD").length===56&&op.filter(x=>x.action==="MOD").length===1);
 return{schema:"p196.Main38.typed-physical-overlay.v1",base:{commit:baseCommit.sha,tree:baseCommit.tree.sha},ordered_parents:[baseCommit.sha,"1e1d05bc35b5827abe40bb4c1e04b8230c880ba2"],candidate:{commit:null,computed_tree:current[""].tree},subject:project.root,operations:op,raw_directory_pairs:pairs,preserved_boundaries:boundaries,inverse_directory_proof:inverseProof,counts:{operations:op.length,additions:56,modifications:1,deletions:0,new_project_files:56,changed_directories:pairs.length,unchanged_boundary_entries:boundaries.length,base_derived_files:41821,derived_files:41877,fresh_census:false},scope:{active_Lean_root_unchanged:true,tools_root_unchanged:true,registry_root_unchanged:true,workflows_root_unchanged:true,original_sources:14,current_sources:14,literal_source_bodies:13,one_import_adaptation:true,literal_audits:12,native_runtime:null},checks};
};