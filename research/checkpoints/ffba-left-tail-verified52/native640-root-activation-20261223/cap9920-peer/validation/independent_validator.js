(m,pf,H,freshCoreText,freshIntakeText)=>{
 const f=m.files, checks=[], evidence={};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const c=(label,ok,detail)=>checks.push({label,pass:!!ok,...(detail===undefined?{}:{detail})});
 const json=p=>JSON.parse(f[p]);
 const pin=(label,s,row)=>{
  c(label+":text",typeof s==="string");
  if(typeof s!=="string")return;
  const p=H.id(s);for(const k of ["bytes","sha256","git_blob"])if(row[k]!==undefined)c(label+":"+k,p[k]===row[k]);
  return p;
 };
 c("fixed base commit",m.base_commit==="cad6af2c9c5199fe35b4183ae3647f6679844e9f");
 c("fixed base tree",m.base_tree==="37d4c8d33240443e283c434a138b6245603e147d");
 c("203 complete source map entries",Object.keys(f).length===203);
 const binding=json("BINDING.json"),manifest=json("MANIFEST.json");
 for(const [label,doc,excluded] of [["author binding",binding,["BINDING.json"]],["author manifest",manifest,["MANIFEST.json","BINDING.json"]]]){
  c(label+":row count",doc.files.length===Object.keys(f).length-excluded.length);
  c(label+":unique rows",new Set(doc.files.map(r=>r.path)).size===doc.files.length);
  for(const row of doc.files)pin(label+":"+row.path,f[row.path],row);
  c(label+":exact coverage",eq(doc.files.map(r=>r.path).sort(),Object.keys(f).filter(p=>!excluded.includes(p)).sort()));
  c(label+":byte sum",doc.files.reduce((s,r)=>s+r.bytes,0)===doc.payload_bytes);
 }
 const rec=json("history/NATIVE639_MAP_RECONSTRUCTION.json"),oldFiles={};
 for(const row of rec.file_bindings){pin("full predecessor:"+row.original_path,f[row.retained_path],row);oldFiles[row.original_path]=f[row.retained_path];}
 c("predecessor full 153 texts",Object.keys(oldFiles).length===153);
 c("predecessor exact order",eq(Object.keys(oldFiles),rec.original_file_order));
 const oldMap={};
 for(const key of rec.original_top_level_order)oldMap[key]=key==="files"?oldFiles:rec.original_metadata[key];
 const oldText=JSON.stringify(oldMap,null,2)+"\n";
 pin("whole native639 inverse",oldText,{bytes:5547534,sha256:"2b162fb8d5b49ef3624b093f52315b14e21e57431f0811c80c885249c9884296",git_blob:"98e70a640d4a71b7e126c537677f909fe6760899"});
 evidence.predecessor_reconstructed_identity=H.id(oldText);
 const delta=json("author_evidence/complete_control_delta.json");
 const changed=Object.keys(oldFiles).filter(p=>f[p]!==oldFiles[p]);
 c("33 final-map changed or absent predecessor files",changed.length===33);
 c("35 retained inverse-bank predecessor files",delta.file_changes.length===35);
 const inertReattached=["author_evidence/validation/hash_factory.js","author_evidence/validation/declaration_parser.js"];
 c("inverse bank exact difference plus two inert reattachments",eq([...changed,...inertReattached].sort(),delta.file_changes.map(r=>r.path).sort()));
 for(const path of inertReattached){
  c("inert helper literal current:"+path,f[path]===oldFiles[path]);
  c("inert helper literal history:"+path,f["history/native639_files/"+path]===oldFiles[path]);
  c("inert helper excluded current runtime:"+path,!json("controls_manifest.json").files.some(r=>r.path===path));
  c("inert helper excluded predecessor runtime:"+path,!JSON.parse(oldFiles["controls_manifest.json"]).files.some(r=>r.path===path));
 }
 c("118 unchanged list plus two reattachments exact",eq([...delta.unchanged_old_files,...inertReattached].sort(),Object.keys(oldFiles).filter(p=>f[p]===oldFiles[p]).sort()));
 for(const row of delta.file_changes){
  const before=f[row.old_file];pin("retained inverse bank:"+row.path,before,row.old_identity);
  c("inverse-bank old text exact:"+row.path,before===oldFiles[row.path]);
  if(row.new_file){
   const after=f[row.new_file];pin("inverse-bank current text:"+row.path,after,row.new_identity);
   const e=row.exact_text_edit;
   c("full edit source paths:"+row.path,e.full_deleted_text_source===row.old_file&&e.full_inserted_text_source===row.new_file);
   c("full edit unit:"+row.path,e.unit==="JavaScript Unicode code units");
   const pre=e.common_prefix,suf=e.common_suffix;
   c("full common prefix:"+row.path,before.slice(0,pre)===after.slice(0,pre));
   c("full common suffix:"+row.path,suf===0||before.slice(-suf)===after.slice(-suf));
   c("full deleted length:"+row.path,before.length-pre-suf===e.deleted_length);
   c("full inserted length:"+row.path,after.length-pre-suf===e.inserted_length);
   const deleted=before.slice(pre,before.length-suf),inserted=after.slice(pre,after.length-suf);
   c("full edit forward:"+row.path,before.slice(0,pre)+inserted+before.slice(before.length-suf)===after);
   c("full edit reverse:"+row.path,after.slice(0,pre)+deleted+after.slice(after.length-suf)===before);
  } else {
   const regenerated=["author_evidence/AUTHOR_REPORT.json","author_evidence/complete_control_delta.json","author_evidence/transform/compose_controls.js","author_evidence/transform/finish_controls.js","MANIFEST.json","BINDING.json"];
   c("absence or documented inert finalization:"+row.path,f[row.path]===undefined||inertReattached.includes(row.path)||regenerated.includes(row.path));
   if(regenerated.includes(row.path)){
    c("regenerated metadata excluded current runtime:"+row.path,!json("controls_manifest.json").files.some(r=>r.path===row.path));
    c("regenerated metadata excluded predecessor runtime:"+row.path,!JSON.parse(oldFiles["controls_manifest.json"]).files.some(r=>r.path===row.path));
   }
  }
 }
 evidence.metadata_supplement={author_history_bank_paths:35,actual_final_map_changed_or_absent:33,unchanged_inert_reattachments:inertReattached,unchanged_predecessor_texts:120,source_or_executable_change:false};
 evidence.file_changes=changed.map(path=>({path,old:H.id(oldFiles[path]),current:typeof f[path]==="string"?H.id(f[path]):null}));
 function offsets(t,x){let out=[],at=0;while((at=t.indexOf(x,at))>=0){out.push(at);at+=x.length;}return out;}
 function trans(path,stages){
  let t=oldFiles[path],rows=[];
  for(let i=0;i<stages.length;i++){
   const s=stages[i],before=offsets(t,s.old),old=t;
   c(path+":stage"+i+":count",before.length===s.occurrences);
   c(path+":stage"+i+":before offsets",eq(before,s.before_positions));
   t=t.split(s.old).join(s.replacement);
   const after=offsets(t,s.replacement);
   c(path+":stage"+i+":after offsets",eq(after,s.after_positions));
   let inv=t;
   for(const at of [...s.after_positions].reverse()){
    c(path+":stage"+i+":inverse token at"+at,inv.slice(at,at+s.replacement.length)===s.replacement);
    inv=inv.slice(0,at)+s.old+inv.slice(at+s.replacement.length);
   }
   c(path+":stage"+i+":whole inverse",inv===old);
   rows.push({stage:i+1,old:s.old,current:s.replacement,occurrences:before.length,before:H.id(old),after:H.id(t)});
  }
  c(path+":whole forward",t===f[path]);
  for(const s of [...stages].reverse())for(const at of [...s.after_positions].reverse())t=t.slice(0,at)+s.old+t.slice(at+s.replacement.length);
  c(path+":whole reverse",t===oldFiles[path]);
  return rows;
 }
 evidence.executable_stages={};
 for(const [path,stages] of Object.entries(delta.python_transform_stages))evidence.executable_stages[path]=trans(path,stages);
 evidence.executable_stages["workflow.template.yml.txt"]=trans("workflow.template.yml.txt",delta.workflow_transform_stages);
 c("29 harness stages",delta.python_transform_stages["run_new_targets.py"].length===29);
 c("9 runtime stages",delta.python_transform_stages["restore_runtime36.py"].length===9);
 c("3 preflight stages",delta.python_transform_stages["validate_static.py"].length===3);
 c("14 workflow stages",delta.workflow_transform_stages.length===14);
 function funcs(t){
  const ms=[...t.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],out={};
  for(let i=0;i<ms.length;i++){let e=i+1<ms.length?ms[i+1].index:t.indexOf('\nif __name__',ms[i].index);if(e<0)e=t.length;out[ms[i][1]]=t.slice(ms[i].index,e).trimEnd()+"\n";}
  return out;
 }
 const wanted={
  "run_new_targets.py":["verify_providers","validate_authority","run","main"],
  "restore_runtime36.py":["restore","main"],
  "validate_static.py":["main"]
 };
 evidence.functions=[];
 for(const path of Object.keys(wanted)){
  const a=funcs(oldFiles[path]),b=funcs(f[path]);c(path+":same complete function names",eq(Object.keys(a),Object.keys(b)));
  for(const name of Object.keys(b)){
   const literal=a[name]===b[name];c(path+":"+name+":expected scope",literal===!wanted[path].includes(name));
   evidence.functions.push({file:path,function:name,literal,old:H.id(a[name]),current:H.id(b[name])});
  }
 }
 c("29 total functions",evidence.functions.length===29);
 c("22 literal functions",evidence.functions.filter(r=>r.literal).length===22);
 c("strict complete verifier literal",funcs(f["run_new_targets.py"]).verify_success===funcs(oldFiles["run_new_targets.py"]).verify_success);
 for(const path of ["trusted_build.py","install_runtime36.py","historical_inventory_downloader.py","action_pins.json"])
  c("whole trusted source literal:"+path,f[path]===oldFiles[path]);
 const plan=json("target_plan.json"),oldPlan=JSON.parse(oldFiles["target_plan.json"]);
 pin("new plan",f["target_plan.json"],{bytes:89922,sha256:"7bb70e17ef02183124927e3aa0da8066df19d28c77052601ab670b6828d7a4d6",git_blob:"1231700a7259924e8a93008751f70b7d99cef2e1"});
 c("all resources literal",eq(plan.resources,oldPlan.resources));
 for(const [key,value] of Object.entries({rlimit_as_bytes:8589934592,rlimit_cpu_seconds:1200,subprocess_wall_timeout_seconds:1200,lean_threads:1,lean_flag:"-j1",cpu_affinity_slots:1,max_heartbeats:4000000,pre_install_memory_available_bytes:10956193341,pre_install_tmpfs_free_bytes:1896496701,pre_install_disk_free_bytes:2147483648,pre_build_memory_available_bytes:8858370048,guards_changed:false}))c("resource:"+key,plan.resources[key]===value);
 c("runtime all except transport literal",eq(Object.fromEntries(Object.entries(plan.runtime).filter(([k])=>k!=="transport")),Object.fromEntries(Object.entries(oldPlan.runtime).filter(([k])=>k!=="transport"))));
 c("current655 exact fresh source",f["core655.json"]===freshCoreText);
 c("current655 exact fresh acceptance",f["adopted_authority/current_native_acceptance.json"]===freshIntakeText);
 c("Root acceptance repeated local copy exact",f["root_authority/original639_terminal_checkpoint.json"]===freshIntakeText);
 const core=json("core655.json"),oldCore=JSON.parse(oldFiles["core654.json"]),closure=json("accepted321_closure.json");
 c("655 authority cardinality",core.accepted_count===655&&core.pairs.length===655);
 c("654 old tuples literal",eq(core.pairs.slice(0,654),oldCore.pairs));
 c("new655 exact source/object",core.pairs[654].source_sha256==="7f4cd2bf82cf281f791251b89e84724d487fad261f607b71b13e0e012c44370e"&&core.pairs[654].object_sha256==="ad2d39b164e897b37d01529a373d26019d80616b58ae97618b1fce9bcaa17d69");
 const authority=new Map(core.pairs.map(r=>[r.module,r]));

 c("38 current targets",plan.targets.length===38);
 c("remaining37 records literal",eq(plan.targets.slice(1),oldPlan.targets.slice(2)));
 c("first repaired module is prior second",plan.targets[0].module===oldPlan.targets[1].module);
 for(const key of ["module","direct_imports","expected_audits","theorem_body_count","autoImplicit_false","max_heartbeats","source_file"])
  c("first preserved interface:"+key,eq(plan.targets[0][key],oldPlan.targets[1][key]));
 c("first exact current432406",plan.targets[0].source_sha256==="432406ec58ac56cc0234160cbe5d44099ce369e1ec0abf0553ff0abb06ce8cda"&&plan.targets[0].source_bytes===12745&&plan.targets[0].source_git_blob==="d8b01cfa2a5f85e5ee6e00cda98692a69825a033");
 const repairMap=JSON.parse(f["adopted_peers/even_opening_432406_cap144_COMPLETE_PEER_MAP.json"]);
 pin("complete adopted144 map",f["adopted_peers/even_opening_432406_cap144_COMPLETE_PEER_MAP.json"],{bytes:531677,sha256:"d81ecc39659be81b7bf7cdd7b7f29277caeecabdde8315c854474db0081e9b40",git_blob:"3c6c7f53427146603cd8eab953d43196f4606bce"});
 pin("complete adopted144 report",f["adopted_peers/even_opening_432406_cap144_review.json"],{bytes:8626,sha256:"81b53dd44b5cd804f30f3c36563cf4984c03ab52c7de1e118f3472123a053fe4",git_blob:"3f6d7da997d01200209cd819710f484f4866f091"});
 pin("complete adopted2448 report",f["adopted_peers/native639_cap2448_review.json"],{bytes:18459,sha256:"98a37e0d1b50e6ed0856f47c887e57fc319b5aaf0bfc22d00c4354f5911ba014",git_blob:"058e03634eae5f34dce144e406cee5485844d1fc"});
 pin("complete adopted5021 report",f["author_evidence/adopted_provider/Cap5021_review.json"],{bytes:15308,sha256:"2f55662fa553a2ecd7437af261e7a2d008758efdde7cf9867122ae4371d981d2",git_blob:"b4b2cc9afe2ccad5911698f4092ea1e05d0a35af"});
 function cleanLean(s){
  let out="",depth=0,str=false;
  for(let i=0;i<s.length;){
   if(depth){if(s.slice(i,i+2)==="/-"){depth++;out+="  ";i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;out+="  ";i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}continue;}
   if(str){if(s[i]==="\\"&&i+1<s.length){out+="  ";i+=2;}else if(s[i]==='"'){str=false;out+=" ";i++;}else{out+=s[i]==="\n"?"\n":" ";i++;}continue;}
   if(s.slice(i,i+2)==="/-"){depth++;out+="  ";i+=2;}
   else if(s.slice(i,i+2)==="--"){const end=s.indexOf("\n",i);if(end<0){out+=" ".repeat(s.length-i);break;}out+=" ".repeat(end-i);i=end;}
   else if(s[i]==='"'){str=true;out+=" ";i++;}else out+=s[i++];
  }return out;
 }
 function leanFacts(s){
  const clean=cleanLean(s),stack=[],decls=[],audits=[],imports=[];
  for(const [i,line]of clean.split("\n").entries()){
   let a;
   if(a=line.match(/^namespace\s+([A-Za-z_][A-Za-z_0-9.']*)\s*$/)){stack.push({kind:"namespace",name:a[1]});continue;}
   if(a=line.match(/^section(?:\s+([A-Za-z_][A-Za-z_0-9.']*))?\s*$/)){stack.push({kind:"section",name:a[1]||""});continue;}
   if(a=line.match(/^end(?:\s+([A-Za-z_][A-Za-z_0-9.']*))?\s*$/)){const popped=stack.pop();if(!popped)throw Error("Unbalanced Lean scope");continue;}
   const ns=stack.filter(x=>x.kind==="namespace").map(x=>x.name).join(".");
   if(a=line.match(/^(?:(private|protected)\s+)?(?:theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z_0-9.']*)/))
     decls.push({local:a[2],name:ns?ns+"."+a[2]:a[2],private:a[1]==="private",line:i+1,theorem:/^(?:(?:private|protected)\s+)?(?:theorem|lemma)\s/.test(line)});
   if(a=line.match(/^#print\s+axioms\s+([A-Za-z_][A-Za-z_0-9.']*)\s*$/)){
    const parts=ns.split("."),candidates=[];
    for(let k=parts.length;k>=0;k--)candidates.push([...parts.slice(0,k),a[1]].filter(Boolean).join("."));
    const d=candidates.map(n=>decls.find(d=>d.name===n)).find(Boolean);
    audits.push({selector:a[1],namespace:ns,line:i+1,full_name:d?.name||null,public:!!d&&!d.private});
   }
   if(a=line.match(/^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/))imports.push(a[1]);
  }
  return{decls,audits,imports,balanced:stack.length===0,clean};
 }
 let bytes=0,bodies=0,audits=0;
 evidence.target_source_scopes=[];
 const targetNames=new Set(plan.targets.map(t=>t.module)),prior=new Set(),reachable=new Set();
 const visit=n=>{
  if(!n.startsWith("P196.")||reachable.has(n))return;
  if(!authority.has(n)){c("unknown accepted import:"+n,false);return;}
  reachable.add(n);for(const x of authority.get(n).imports)visit(x);
 };
 for(let i=0;i<plan.targets.length;i++){
  const t=plan.targets[i],s=f[t.source_file],facts=leanFacts(s);
  pin("target"+(i+1),s,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob});
  c("target"+(i+1)+":imports literal",eq(facts.imports,t.direct_imports));
  c("target"+(i+1)+":not accepted",!authority.has(t.module));
  c("target"+(i+1)+":unique",!prior.has(t.module));
  c("target"+(i+1)+":scope balanced",facts.balanced);
  c("target"+(i+1)+":body count",facts.decls.filter(d=>d.theorem).length===t.theorem_body_count);
  c("target"+(i+1)+":audit count",facts.audits.length===t.expected_audits.length);
  c("target"+(i+1)+":audit names",eq(facts.audits.map(a=>a.full_name),t.expected_audits));
  for(const a of facts.audits)c("target"+(i+1)+":public audit:"+a.selector,a.public);
  c("target"+(i+1)+":autoImplicit false",/^\s*set_option autoImplicit false\s*$/m.test(facts.clean));
  c("target"+(i+1)+":4M heartbeats",/^\s*set_option maxHeartbeats 4000000\s*$/m.test(facts.clean));
  c("target"+(i+1)+":no unavailable by_contra",!/\bby_contra\b/.test(facts.clean));
  c("target"+(i+1)+":no admitted proof or new axiom",!/\b(sorry|admit|native_decide)\b/.test(facts.clean)&&!/^\s*(?:unsafe\s+)?axiom\s/m.test(facts.clean));
  if(i>0)c("target"+(i+1)+":whole source literal",s===oldFiles[oldPlan.targets[i+1].source_file]);
  for(const dep of facts.imports){
   if(!dep.startsWith("P196."))continue;
   c("target"+(i+1)+":dependency available:"+dep,prior.has(dep)||authority.has(dep));
   if(!prior.has(dep))visit(dep);
  }
  const peer=t.source_review;c("target"+(i+1)+":full peer retained",typeof f[peer.path]==="string"&&peer.complete_report_retained===true);
  pin("source peer target"+(i+1),f[peer.path],peer);
  const matchingRows=closure.pairs.filter(r=>r.module===t.module);c("target"+(i+1)+":no target in accepted closure",matchingRows.length===0);
  prior.add(t.module);bytes+=H.id(s).bytes;bodies+=facts.decls.filter(d=>d.theorem).length;audits+=facts.audits.length;
  evidence.target_source_scopes.push({position:i+1,module:t.module,identity:H.id(s),imports:facts.imports,bodies:facts.decls.filter(d=>d.theorem).length,audits:facts.audits,source_peer:peer});
 }
 c("exact711572 source bytes",bytes===711572);
 c("exact399 bodies",bodies===399);
 c("exact235 audits",audits===235);
 c("exact321 independently derived closure",reachable.size===321);
 c("exact consumer closure module set",eq([...reachable].sort(),closure.pairs.map(r=>r.module).sort()));
 c("source selection whole targets literal",eq(json("source_selection.json").targets,plan.targets));
 const emitted=new Set();
 for(const r of closure.pairs){
  const a=authority.get(r.module);
  c("closure known:"+r.module,!!a);
  for(const key of ["source_sha256","object_sha256","imports"])c("closure "+r.module+":"+key,eq(r[key],a?.[key]));
  c("closure unique:"+r.module,!emitted.has(r.module));
  for(const d of r.imports.filter(d=>d.startsWith("P196.")))c("accepted order "+r.module+" <- "+d,emitted.has(d));
  emitted.add(r.module);
 }
 evidence.accepted_closure={count:reachable.size,modules:core.pairs.filter(r=>reachable.has(r.module)).map(r=>r.module),source_bytes:bytes,bodies,audits};

 const contract=JSON.parse(pf["consumer_contract.json"]),catalog=json("provider_catalog.json"),provider=plan.providers[0],selection=JSON.parse(pf["selected321_pairs.json"]);
 c("exact one original639 provider",plan.providers.length===1&&provider.id==="original639"&&eq(Object.keys(catalog.providers),["original639"]));
 for(const key of ["script","receipt_file","members_file","members_sha256_field","receipt_expected","zero_counters","runtime_archive"])
  c("provider full contract:"+key,eq(provider[key],contract[key]));
 c("provider directory exact",m.provider_directory===contract.packet_directory&&provider.packet_directory===contract.packet_directory.split("/").pop());
 c("provider source pin exact",provider.script_sha256===H.sha256(pf[contract.script]));
 c("whole catalog321 equals provider output metadata",eq(catalog.providers.original639,selection));
 c("catalog has no surplus",catalog.union_pairs===321&&catalog.selected_pairs===321&&catalog.excluded_superset_modules.length===0);
 const cp=json(provider.input_manifest_file);
 pin("provider input manifest",f[provider.input_manifest_file],{sha256:provider.input_manifest_sha256});
 c("exact26 provider runtime inputs",cp.files.length===26);
 for(const r of cp.files)pin("provider sibling:"+r.path,pf[r.path],r);
 c("provider AST targets literal",eq(cp.python_asts,["copy_original639_selected321.py","historical_inventory_downloader.py"]));
 c("all321 consumer tuples exactly match provider review",eq(selection.map(r=>r.module),closure.pairs.map(r=>r.module)));
 let proofBytes=0;
 for(const [i,r]of selection.entries()){
  const row=catalog.providers.original639[i],a=authority.get(r.module);
  c("consumer known"+i,!!a);
  for(const key of ["imports","source_sha256","object_sha256"])c("consumer current tuple"+i+":"+key,eq(row[key],a?.[key]));
  for(const kind of ["source","object"]){
   c("consumer nested member hash"+i+kind,row[kind].sha256===row[kind+"_sha256"]);
   c("consumer readonly member"+i+kind,row[kind].mode==="0444");
   proofBytes+=row[kind].bytes;
  }
 }
 c("proof bytes237176409",proofBytes===237176409);
 c("runtime bytes560416578",provider.runtime_archive.bytes===560416578);
 c("all643 bodies total797592987",proofBytes+provider.runtime_archive.bytes===797592987&&provider.receipt_expected.opened_archive_member_bodies===643);
 c("real original639 historical runtime suffix",provider.runtime_archive.archive_suffix==="p196_native639_original637_copy320/runtime/P196_Completion36_Runtime_51818078399.zip");
 c("correct enclosing artifact and hash",provider.receipt_expected.artifact_id===17955377833&&provider.receipt_expected.expected_zip_bytes===1055085114&&provider.receipt_expected.actual_zip_sha256==="9eea8e51f81ace0830c3490aca25d7733acc8f21b1b23678a24aa7dec9d3b773");
 const cm=json("controls_manifest.json");
 c("exact147 executable manifest paths",cm.files.length===147&&new Set(cm.files.map(r=>r.path)).size===147);
 for(const row of cm.files){
  c("control canonical relative:"+row.path,!row.path.startsWith("/")&&!row.path.includes("\\")&&!row.path.split("/").some(p=>p===".."||p==="."||p===""));
  pin("runtime manifest:"+row.path,f[row.path],row);
 }
 const runtimePaths=new Set(cm.files.map(r=>r.path));
 for(const t of plan.targets){
  c("runtime manifests selected source:"+t.module,runtimePaths.has(t.source_file));
  c("runtime manifests complete source peer:"+t.module,runtimePaths.has(t.source_review.path));
 }
 for(const path of ["target_plan.json","core655.json","accepted321_closure.json","provider_catalog.json","source_selection.json","run_new_targets.py","restore_runtime36.py","validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py",provider.input_manifest_file])
  c("runtime critical path:"+path,runtimePaths.has(path));
 c("provider final peer intentionally outside executable manifest",!runtimePaths.has("author_evidence/adopted_provider/Cap5021_review.json"));
 c("source repair full peer inside executable manifest",runtimePaths.has("adopted_peers/even_opening_432406_cap144_review.json"));
 c("exact six control AST inputs",eq(cm.python_asts,["run_new_targets.py","restore_runtime36.py","validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"]));
 c("unchanged six AST control list",eq(cm.python_asts,JSON.parse(oldFiles["controls_manifest.json"]).python_asts));
 c("eight total future AST inspections",cm.python_asts.length+cp.python_asts.length===8);
 for(const path of ["run_new_targets.py","restore_runtime36.py"]){
  const a=f[path].match(/^PLAN_SHA = "([^"]+)"$/m);
  c(path+":exact plan constant",a&&a[1]===H.sha256(f["target_plan.json"]));
 }
 c("harness exact core constant",f["run_new_targets.py"].includes('CORE_SHA = "'+H.sha256(f["core655.json"])+'"'));
 c("runtime metadata exact plan",eq(json("runtime_provider_metadata.json").runtime,plan.runtime));
 c("runtime metadata exact resources",eq(json("runtime_provider_metadata.json").resources,plan.resources));
 for(const [key,path]of [["closure_sha256",plan.authority.closure_file],["core_sha256",plan.authority.core_file_in_packet],["current_native_acceptance_sha256",plan.authority.current_native_acceptance_file]])
  c("plan authority pin:"+key,plan.authority[key]===H.sha256(f[path]));
 c("plan catalog pin",plan.provider_catalog.sha256===H.sha256(f[plan.provider_catalog.file]));
 c("closure equals already-reviewed provider closure",f["accepted321_closure.json"]===pf["root_authority/accepted321_closure.json"]);
 c("plan builder source",plan.builder.sha256===H.sha256(f[plan.builder.file]));
 c("import argv empty",eq(plan.builder.import_argv_targets,[]));
 c("builder future count38",plan.builder.invocation_count===38);
 c("acceptance no replay or automatic append",plan.acceptance.automatic_catalog_append===false&&plan.acceptance.recompile_accepted===false&&plan.acceptance.replay_accepted===false&&plan.acceptance.existing_gate_or_intake_rerun===false&&eq(plan.acceptance.accepted_compile_or_checker_targets,[]));
 const wf=f["workflow.template.yml.txt"];
 c("workflow six steps",(wf.match(/^      - name:/gm)||[]).length===6);
 c("workflow one push only",/^on:\n  push:\n    branches:\n      - ci\/ffba-even-opening-repair640-20261223\n/m.test(wf)&&!/\b(workflow_dispatch|pull_request|schedule|workflow_run):/.test(wf));
 c("workflow branch matches plan",plan.activation_branch==="ci/ffba-even-opening-repair640-20261223"&&wf.includes("github.ref == 'refs/heads/"+plan.activation_branch+"'"));
 c("workflow attempt1",wf.includes("github.run_attempt == 1"));
 c("workflow readonly permissions",wf.includes("permissions:\n  contents: read\n  actions: read\n"));
 c("workflow fixed actions",wf.includes("actions/checkout@11d5960a326750d5838078e36cf38b85af677262")&&wf.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 c("workflow checkout exact SHA",wf.includes("ref: \u0024{{ github.sha }}")&&wf.includes("persist-credentials: false"));
 c("workflow exact manifest SHA",wf.includes("--manifest-sha "+H.sha256(f["controls_manifest.json"])));
 c("workflow one provider invocation",(wf.match(/python3 -I "\$packet\/copy_original639_selected321\.py"/g)||[]).length===1);
 c("workflow no separate614 acquisition",!/copy_original614|copy_original637_selected320\.py/.test(wf));
 c("workflow same timing guards",eq([...wf.matchAll(/timeout-minutes:\s*(\d+)/g)].map(x=>x[1]),[...oldFiles["workflow.template.yml.txt"].matchAll(/timeout-minutes:\s*(\d+)/g)].map(x=>x[1])));
 c("workflow shell pipefail every run",(wf.match(/set -euo pipefail/g)||[]).length===4);
 c("workflow current consumer flag",(wf.match(/--copy639-work/g)||[]).length===2&&!wf.includes("--copy637-work"));
 c("workflow one exact upload exclusion",eq(wf.split("\n").filter(l=>l.trim().startsWith("!")),["            !\u0024{{ runner.temp }}/p196_native640_original639_copy321/P196_Original639_52059354202.zip"]));
 c("upload exclusion metadata exact",eq(cm.upload_only_exclusions,plan.upload_only_exclusions)&&eq(plan.upload_only_exclusions,["p196_native640_original639_copy321/P196_Original639_52059354202.zip"]));
 c("upload always all partial evidence",wf.includes("if: always()")&&wf.includes("include-hidden-files: true")&&wf.includes("compression-level: 0")&&wf.includes("retention-days: 90"));
 c("both sparse sibling roots present",wf.includes("            "+m.directory+"\n")&&wf.includes("            "+m.provider_directory+"\n"));
 for(const [key,value]of Object.entries(plan.paths.provider_work_children))c("provider work path exact:"+key,wf.includes("$RUNNER_TEMP/"+value));
 for(const key of ["preflight_work_child","runtime_work_child","new_target_work_child"])c("other work path exact:"+key,wf.includes("$RUNNER_TEMP/"+plan.paths[key]));
 const inv=json("inherited_workflow_inventory.json"),raw=json("root_authority/base_workflow_contents_response.json"),oldInv=JSON.parse(oldFiles["inherited_workflow_inventory.json"]),base=json("root_authority/base_commit_response.json");
 c("base raw commit exact",base.sha===m.base_commit&&base.tree.sha===m.base_tree);
 c("71 actual metadata entries",inv.count===71&&inv.files.length===71&&raw.length===71);
 c("inventory exact actual metadata",eq(inv.files,raw.map(r=>({path:r.path,git_blob:r.sha,size:r.size,type:r.type}))));
 const invBy=new Map(inv.files.map(r=>[r.path,r]));
 for(const r of oldInv.files)c("70 inherited workflow literal:"+r.path,eq(invBy.get(r.path),r));
 const added=inv.files.filter(r=>!oldInv.files.some(o=>o.path===r.path));
 c("sole newly inherited executed639",added.length===1&&added[0].path===".github/workflows/ffba-opening-rows-native639.yml"&&added[0].git_blob===H.git(oldFiles["workflow.template.yml.txt"])&&added[0].size===H.id(oldFiles["workflow.template.yml.txt"]).bytes);
 c("640 absent from fixed base",!inv.files.some(r=>/640/.test(r.path)));
 c("plan base and inventory exact",plan.base_authority.commit===m.base_commit&&plan.base_authority.tree===m.base_tree&&plan.base_authority.inherited_workflow_count===71&&plan.base_authority.inventory_sha256===H.sha256(f["inherited_workflow_inventory.json"]));
 evidence.base={base_commit:m.base_commit,base_tree:m.base_tree,inherited:71,proposed_total:72,actual_candidate_checks:"ROOT_OWNED_NOT_PERFORMED_BY_REVIEWER",metadata_only:true};
 evidence.control_coverage={author_files:Object.keys(f).length,manifest_paths:cm.files.length,provider_inputs:cp.files.length,control_functions:evidence.functions.length,literal_functions:evidence.functions.filter(r=>r.literal).length,workflow_steps:6,python_asts:8,accepted_pairs:321,proof_bodies:642,proof_bytes:proofBytes,all_selected_bytes:797592987};
 const failed=checks.filter(r=>!r.pass);
 return{schema:"p196-native640-cap-independent-static-validation/v1",checks:checks.length,passed:checks.length-failed.length,failed,all_checks:checks,evidence};
}
