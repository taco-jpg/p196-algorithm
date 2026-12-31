return function actualFixed51(H,T,Araw,R){
 const A=JSON.parse(Araw),checks={};let conditionCount=0;function ok(v,k){if(!v)throw Error(k);conditionCount++;const category=k.split(":")[0];checks[category]=(checks[category]||0)+1;}
 const byRole={};for(const x of A.inputs){const raw=R[x.role];ok(typeof raw==="string","whole:"+x.role);ok(JSON.stringify(H.pin(raw))===JSON.stringify(x.identity),"identity:"+x.role);byRole[x.role]=raw;}
 for(const x of A.inline){ok(JSON.stringify(H.pin(x.complete_utf8))===JSON.stringify(x.identity),"inline:"+x.role);byRole[x.role]=x.complete_utf8;}
 const get=r=>JSON.parse(byRole[r]),ops=get("operations"),P=get("tree-plan"),base=get("base-directories"),providers=get("actual-directories"),aliases=get("selected-aliases"),M=get("path-matrix"),pairs=get("English-pairs").pairs;
 const plan=new Function(byRole["planner"])(),verify=new Function(byRole["directory-verifier"])(),decode=new Function(byRole["matrix-codec"])();
 const bc=get("base-commit"),tc=get("target-commit"),br=get("base-root"),tr=get("target-root");
 ok(bc.sha===A.base.commit&&bc.tree.sha===A.base.tree,"actual-base-commit");
 ok(tc.sha===A.target.commit&&tc.tree.sha===A.target.tree,"actual-target-commit");
 ok(JSON.stringify(tc.parents.map(p=>p.sha))===JSON.stringify(A.ordered_parents),"ordered-parents");
 ok(A.ordered_parents[0]===A.base.commit&&A.ordered_parents[1]==="7ef6c9c8360672fd8058a93b540b408f06e7dc3a","physical-and-original-parent-roles");
 ok(T(H,br.tree).sha===A.base.tree&&br.truncated===false,"whole-base-root");
 ok(T(H,tr.tree).sha===A.target.tree&&tr.truncated===false,"whole-target-root");
 for(const d of Object.values(base.directories)){
  ok(T(H,d.entries).sha===d.tree,"base-directory:"+d.path);
  if(d.path){const i=d.path.lastIndexOf("/"),p=i<0?"":d.path.slice(0,i),n=d.path.slice(i+1),entry=base.directories[p]?.entries.find(e=>e.path===n);ok(entry?.type==="tree"&&entry.sha===d.tree,"base-directory-parent:"+d.path);}
 }
 ok(base.directories[""].tree===A.base.tree,"base-directory-root");
 const planned=plan(H,T,A.base,base.directories,ops);ok(JSON.stringify(planned)===JSON.stringify(P),"complete-forward-and-inverse-plan");
 ok(P.target_tree===A.target.tree&&P.operation_count===2014&&P.counts.target_files===112008,"fixed-operation-and-count-domain");
 const observed={};let rawConditions=0;
 for(const r of providers.records){const v=verify(H,T,r);rawConditions+=v.conditions;for(const d of v.directories){if(observed[d.path])ok(JSON.stringify(observed[d.path])===JSON.stringify(d),"duplicate-provider:"+d.path);observed[d.path]=d;}}
 for(const d of P.directories){
  const actual=observed[d.path];ok(!!actual,"actual-directory-cover:"+d.path);ok(actual.tree===d.target_tree,"actual-directory-sha:"+d.path);
  const norm=a=>a.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.size!==undefined?{size:e.size}:{})})).sort((a,b)=>a.path.localeCompare(b.path));
  ok(JSON.stringify(norm(actual.entries))===JSON.stringify(norm(d.after_entries)),"actual-complete-entries:"+d.path);
 }
 const after={...base.directories,...observed};
 function resolve(dirs,root,path,absent=false){let p="",sha=root,parts=path.split("/");for(let i=0;i<parts.length;i++){const d=dirs[p];ok(!!d&&d.tree===sha,"path-directory:"+path+":"+i);const e=d.entries.find(e=>e.path===parts[i]);if(!e){if(absent)return null;throw Error("MISSING_PATH:"+path);}if(i===parts.length-1)return[e.mode,e.type,e.sha,e.size];ok(e.type==="tree","path-prefix:"+path+":"+i);p=p?p+"/"+parts[i]:parts[i];sha=e.sha;}throw Error("EMPTY_PATH");}
 const seen=new Set();for(const o of ops){
  ok(o.op==="A"&&!seen.has(o.path),"unique-addition:"+o.path);seen.add(o.path);
  ok(resolve(base.directories,A.base.tree,o.path,true)===null,"absent-before:"+o.path);
  ok(JSON.stringify(resolve(after,A.target.tree,o.path))===JSON.stringify([o.mode,o.type,o.after.git_blob,o.after.bytes]),"present-after:"+o.path);
 }
 ok(aliases.base.commit===A.base.commit&&aliases.base.tree===A.base.tree&&aliases.selected.length===969,"selected-alias-base");
 for(const x of aliases.selected){
  ok(x.exact&&JSON.stringify(resolve(base.directories,A.base.tree,x.path))===JSON.stringify(x.tuple),"alias-before:"+x.query_index);
  ok(JSON.stringify(resolve(after,A.target.tree,x.path))===JSON.stringify(x.tuple),"alias-after:"+x.query_index);
 }
 const D=decode(H,M,"decode");ok(D.contents.length===2969&&D.versions.length===4751,"complete-version-domain");
 let beforeImages=0;
 for(const v of D.versions){
  const c=D.contents[v.query_index];ok(c.version_indexes.includes(v.index),"version-index:"+v.index);
  ok(JSON.stringify(resolve(after,A.target.tree,v.current_path))===JSON.stringify(v.tuple),"original-version:"+v.index);
  if(v.occurrences.some(o=>o.side==="before"))beforeImages++;
 }
 ok(beforeImages===16,"sixteen-beforeimages");
 ok(D.contents.filter(c=>c.disposition==="new-literal-content").length===2000,"unique-original-payloads");
 for(const c of D.contents)if(c.disposition==="new-literal-content")ok(seen.has(c.path)&&!/(^|\/|[-_])(root[0-9]+|agent[0-9]+)(\/|[-_.]|$)/i.test(c.path),"subject-route:"+c.query_index);
 const englishBuilder=new Function(byRole["English-builder"])();ok(pairs.length===6,"six-English-pairs");
 for(const p of pairs){
  ok(JSON.stringify(H.pin(p.whole_before))===JSON.stringify(p.source),"English-original:"+p.source_path);
  const rebuilt=englishBuilder(H,{complete_utf8:p.whole_before,identity:p.source},p.source_path);
  ok(JSON.stringify(rebuilt)===JSON.stringify(p),"English-complete-inverse:"+p.source_path);
  ok(JSON.stringify(resolve(after,A.target.tree,p.english_path))===JSON.stringify(["100644","blob",p.english.git_blob,p.english.bytes]),"English-current-path:"+p.english_path);
 }
 for(const x of A.authored_files){const raw=byRole[x.role],id=H.pin(raw);ok(JSON.stringify(id)===JSON.stringify(x.identity),"authored-body:"+x.path);ok(JSON.stringify(resolve(after,A.target.tree,x.path))===JSON.stringify(["100644","blob",id.git_blob,id.bytes]),"authored-current:"+x.path);}
 const changedRoot=new Set(["docs","research"]);let boundaries=0;for(const e of br.tree){if(!changedRoot.has(e.path)){const f=tr.tree.find(x=>x.path===e.path);ok(f&&e.mode===f.mode&&e.type===f.type&&e.sha===f.sha,"protected-root:"+e.path);boundaries++;}}
 ok(boundaries===11&&tr.tree.length===br.tree.length,"literal-eleven-root-boundaries");
 ok(tr.tree.find(x=>x.path==="lean").sha==="029e3ef7c974ed364520afa92b00bc7d40877398","current-Lean-literal");
 return{schema:"p196.fixed51.actual-complete-preservation-result.v1",status:"PASS_PHYSICAL_PRESERVATION_ONLY",source:H.pin(Araw),base:A.base,target:A.target,ordered_parents:A.ordered_parents,conditions:conditionCount,raw_provider_conditions:rawConditions,planner_conditions:P.conditions,checks,counts:{A:2014,M:0,R:0,D:0,derived_files:112008,complete_changed_directories:P.directories.length,current_alias_tuples:969,original_versions:4751,beforeimages:16,English_pairs:6,English_spans:pairs.reduce((n,p)=>n+p.translation_spans.length,0)},whole_inverse:true,unchanged_active_Lean:true,current_public_validator_result:null,current_native_result:null,metadata_selection:null,ref_update:false,qualification:"Exact complete directory forward/inverse and selected tuple membership establish physical preservation. Counts derive from the bound prior109994-file parent plus unique additions; this is not a new complete runtime inventory. Original statuses, schema-origin admission, metadata, final capacity and native/main acceptance remain separate."};
};
