"use strict";
function reviewRetry(I,H){
 const checks=[],C=(name,value)=>checks.push({name,pass:!!value});
 const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),same=(a,b)=>canon(a)===canon(b),clone=x=>JSON.parse(JSON.stringify(x)),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a?.[k]===b?.[k]);
 const F=n=>I.current[n].content,J=n=>JSON.parse(F(n)),old=n=>I.before[n].content;
 const M=J("CORE_MANIFEST.json"),D=J("CONTROL_DELTA.json"),P=J("carry-split-retry/PROGRAM_DELTA.json"),S=J("scope.json"),FN=J("FUNCTION_BINDINGS.json"),G=J("GIT_ORIGIN_CACHE_MANIFEST.json"),OG=JSON.parse(I.old_cache.content),K=JSON.parse(I.contract.content),B=JSON.parse(I.binding.content);
 const leaf=Object.fromEntries(I.leaves.map(x=>[x.path,x])),prev=Object.fromEntries(I.parent_leaves.map(x=>[x.path,x]));
 C("actual core identity",I.core.sha===B.source_commit&&I.core.tree.sha===B.source_tree&&I.core.sha===K.reviewed_commit);
 C("sole DATA parent",I.core.parents.length===1&&I.core.parents[0].sha===I.data.sha&&I.data.sha===B.parent_data);
 C("inactive actual parent",I.data.parents.length===1&&I.data.parents[0].sha===D.actual_parent&&D.actual_parent==="d7f56f81fdb1d81c353c609eeef2cfeca8f99ec1");
 C("actual binding parent",I.binding_commit.parents.length===1&&I.binding_commit.parents[0].sha===I.core.sha);
 C("fixed runtime scope",S.new_module_count===3&&S.new_endpoint_count===14&&S.new_native_stages===9&&S.old_module_count===124&&S.provider_union_count===124);
 C("Task33 not selected",S.task33_selected_or_imported===false&&B.task33_excluded===true);
 C("scope is unactivated",S.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&S.source_commit===null&&S.activation_base===null&&S.root_control_review===null&&S.independent_control_review===null);
 C("five freeze fields",same(K.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 C("descriptor exact",H(canon(S.targets)).sha256===K.target_descriptor_sha256&&K.target_descriptor_sha256===B.current_target_descriptor_sha256);
 C("manifest110",Object.keys(M.files).length===110);
 for(const[n,p]of Object.entries(M.files))C("actual manifest leaf:"+n,leaf[n]?.type==="blob"&&leaf[n].sha===p.git_blob&&leaf[n].size===p.bytes);
 for(const[n,r]of Object.entries(I.current))C("whole current:"+n,H(r.content).git_blob===r.sha&&(!M.files[n]||pin(H(r.content),M.files[n])));
 function apply(obj,f,forward,label){
  const path=f.path,k=path.at(-1);let at=obj;for(const q of path.slice(0,-1))at=at[q];
  const from=forward?"before":"after",to=forward?"after":"before",exists=Object.prototype.hasOwnProperty.call(at,k);
  C(label+" source:"+path.join("."),exists===f[from+"_exists"]&&(!exists||same(at[k],f[from])));
  if(f[to+"_exists"])at[k]=clone(f[to]);else delete at[k];
 }
 C("22 actual-parent pairs",D.pairs.length===22);
 for(const r of D.pairs){
  const a=old(r.path),b=F(r.path);
  C("pair old actual leaf:"+r.path,pin(H(a),r.before)&&prev[r.path]?.sha===r.before.git_blob);
  C("pair new actual leaf:"+r.path,pin(H(b),r.after)&&leaf[r.path]?.sha===r.after.git_blob);
  if(r.kind==="text"){
   const f=r.frame;
   C("text forward:"+r.path,a.slice(f.offset,f.offset+f.before.length)===f.before&&a.slice(0,f.offset)+f.after+a.slice(f.offset+f.before.length)===b);
   C("text inverse:"+r.path,b.slice(f.offset,f.offset+f.after.length)===f.after&&b.slice(0,f.offset)+f.before+b.slice(f.offset+f.after.length)===a);
  }else{
   const aobj=JSON.parse(a),bobj=JSON.parse(b),x=clone(aobj);for(const f of r.frames)apply(x,f,true,"metadata forward "+r.path);
   C("complete metadata forward:"+r.path,same(x,bobj));
   const y=clone(bobj);for(const f of [...r.frames].reverse())apply(y,f,false,"metadata inverse "+r.path);
   C("complete metadata inverse:"+r.path,same(y,aobj));
  }
 }
 for(const [key,file]of[["controller","prepare_next_history_gate.py"],["reader","git_origin_cache.py"]]){
  let s=old(file);for(const f of P.programs[key]){C(key+" exact frame occurrence:"+f.id,s.split(f.before).length-1===f.count&&f.count===1);s=s.replace(f.before,f.after);}
  C(key+" full forward",s===F(file));for(const f of [...P.programs[key]].reverse())s=s.replace(f.after,f.before);
  C(key+" full inverse",s===old(file));
 }
 function blocks(s,methods=false){const rx=methods?/^    def ([A-Za-z_][A-Za-z0-9_]*)/gm:/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)/gm,m=[...s.matchAll(rx)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,i+1<m.length?m[i+1].index:s.length)]));}
 const cur=blocks(F("prepare_next_history_gate.py")),was=blocks(old("prepare_next_history_gate.py")),cm=blocks(cur.NativeGate,true),wm=blocks(was.NativeGate,true);
 C("all28 controller bodies",Object.keys(cur).length===28&&same(Object.keys(cur),Object.keys(was))&&same(Object.keys(cur),FN.top_level_callables.map(x=>x.name)));
 C("all7 native methods",Object.keys(cm).length===7&&same(Object.keys(cm),Object.keys(wm))&&same(Object.keys(cm),FN.native_methods.map(x=>x.name)));
 for(const[n,s]of Object.entries(cur))C("literal controller body:"+n,s===was[n]);
 for(const[n,s]of Object.entries(cm))C("literal native method:"+n,s===wm[n]);
 C("native stage5290",H(cm.stage).bytes===5290&&pin(H(cm.stage),FN.native_stage));
 C("full prepare literal",cur.prepare===was.prepare&&pin(H(cur.prepare),FN.prepare));
 const ip=P.programs.controller.find(x=>x.id==="four_input_pins"),bp=JSON.parse(ip.before.slice(ip.before.indexOf("=")+1)),np=JSON.parse(ip.after.slice(ip.after.indexOf("=")+1));
 C("69 input names preserved",Object.keys(np).length===69&&same(Object.keys(np),Object.keys(bp))&&Object.keys(B.inputs).length===69);
 C("four input pins only",same(Object.keys(np).filter(n=>!same(np[n],bp[n])).sort(),["git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"].sort()));
 for(const[n,p]of Object.entries(np))C("current input pin:"+n,pin(p,M.files[n])&&leaf[n]?.sha===p.git_blob&&pin(p,B.inputs[n])&&B.inputs[n].commit===I.core.sha);
 C("72 current roles",Object.keys(K.roles).length===72&&Object.keys(B.roles).length===72);
 const changed=[];
 for(const[n,r]of Object.entries(K.roles)){
  const p=r.path.slice(I.prefix.length+1),b=B.roles[n];
  C("role actual:"+n,b?.commit===I.core.sha&&b.path===r.path&&pin(r,b)&&leaf[p]?.sha===r.git_blob&&leaf[p]?.size===r.bytes);
  if(prev[p]?.sha!==leaf[p]?.sha)changed.push(p);
 }
 C("only5 changed role files",same(changed.sort(),["prepare_next_history_gate.py","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json","SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"].sort()));
 for(const n of["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","PROVIDER_UNION124.json","SELECTED_RETAINED_SUBSET.json","source_review_contract.py","research-serotine95-next-history.yml.txt"])C("retained authoritative file:"+n,leaf[n]?.sha===prev[n]?.sha);
 C("496 cache entries",G.entries.length===496&&OG.entries.length===490&&G.scope.opaque_binary_entries===46&&G.scope.original_commits===111);
 C("old490 exact literal",same(G.entries.slice(0,490),OG.entries));
 C("new6 exactly declared",same(G.entries.slice(490),D.cache_append.appended_entries));
 for(const [sha,o]of Object.entries(OG.original_api_commits))C("old origin literal:"+sha,same(G.original_api_commits[sha],o));
 for(const e of G.entries){const p=e.cache_path.slice(I.prefix.length+1),l=leaf[p];C("cache linked leaf:"+e.original_commit+":"+e.original_path,l?.sha===e.expected.git_blob_sha1&&l?.size===e.expected.bytes);}
 for(const e of G.entries.slice(490)){
  C("new cache ordinary:"+e.original_path,e.content_kind==="utf8"&&["a4f09476a9f76f606b7750b5ff665245da360efa","2f06833592152daba555b64aef546c2b7177cf0f"].includes(e.original_commit));
  C("new original actual commit:"+e.original_path,I.original_commits[e.original_commit]?.tree.sha===e.original_root_tree&&I.original_leaves[e.original_commit+":"+e.original_path]?.sha===e.expected.git_blob_sha1);
 }
 const cf=clone(OG);for(const f of D.cache_append.metadata_frames)apply(cf,f,true,"cache metadata forward");
 cf.entries.push(...clone(D.cache_append.appended_entries));Object.assign(cf.original_api_commits,clone(D.cache_append.appended_origin_records));
 C("complete cache forward",same(cf,G));
 const cb=clone(G);cb.entries.splice(490);for(const k of Object.keys(D.cache_append.appended_origin_records))delete cb.original_api_commits[k];for(const f of [...D.cache_append.metadata_frames].reverse())apply(cb,f,false,"cache metadata inverse");
 C("complete cache inverse",same(cb,OG));
 const OB=J("ORIGIN_CACHE_BINDING.json");
 C("actual DATA cache binding",OB.snapshot_commit===I.data.sha&&OB.snapshot_tree===I.data.tree.sha&&OB.snapshot_cache_tree===B.cache.tree&&leaf["origin-cache"]?.sha===B.cache.tree);
 C("scope provenance4 qualified",Object.keys(B.retained_scope_provenance.historical_fields).length===4);
 for(const[n,v]of Object.entries(B.retained_scope_provenance.historical_fields)){C("historical scope literal:"+n,same(S[n],v));C("not operative controller field:"+n,!F("prepare_next_history_gate.py").includes(n));}
 C("source repairs3",P.source_frames.length===3&&S.targets.length===3);
 for(const [i,t]of S.targets.entries()){
  const sn=t.source_path.slice(I.prefix.length+1),an=t.audit_path.slice(I.prefix.length+1),gn=t.original_source_review.local_file,src=F(sn),g=JSON.parse(F(gn)),f=P.source_frames[i],before=old(sn);
  C("repair exact source forward:"+t.module,before.slice(0,f.offset)+f.after+before.slice(f.offset+f.before.length)===src);
  C("repair exact source inverse:"+t.module,src.slice(0,f.offset)+f.before+src.slice(f.offset+f.after.length)===before);
  C("repair87 bytes:"+t.module,H(src).bytes-H(before).bytes===87);
  C("current source origin:"+t.module,t.source_origin_commit==="a4f09476a9f76f606b7750b5ff665245da360efa"&&g.reviewed_commit===t.source_origin_commit&&g.source_origin===t.source_origin_commit&&pin(H(src),g.source));
  C("current genuine origin:"+t.module,t.original_source_review.commit==="2f06833592152daba555b64aef546c2b7177cf0f"&&H(F(gn)).git_blob===t.original_source_review.git_blob&&g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.native_acceptance===false);
  C("original audit literal:"+t.module,leaf[an]?.sha===prev[an]?.sha&&g.audit_origin===t.audit_origin_commit&&g.audit.commit===t.audit_origin_commit&&leaf[an]?.sha===g.audit.git_blob);
  C("exact endpoint maps:"+t.module,["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>same(Object.keys(g[k]),t.endpoints))&&g.explicit_imported_types===t.endpoints.length);
  C("explicit caller contract:"+t.module,same(g.argument_order,t.argument_order)&&same(g.explicit_argument_counts,t.explicit_argument_counts));
  C("source diagnostics complete:"+t.module,same(t.source_axiom_resolved_endpoints,t.endpoints)&&same(t.audit_axiom_commands,t.endpoints));
 }
 C("binding changes only5 documentary files",same(I.binding_diff.map(x=>x.path).sort(),["CONTROL_REVIEW_CONTRACT.json","READINESS.json","binding/ACTUAL_GIT_METADATA.json","binding/ACTUAL_SOURCE_BINDING.json","binding/BINDING_CHECKS.json"].sort()));
 C("current schema and required literals preserved",same(K.required_literals,I.old_contract.required_literals)&&K.required_report_schema===I.old_contract.required_report_schema);
 return {schema:"p196-root-current-carry-retry-delta-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,qualification:"Independent current delta and actual identity review. Prior full control suites, old parser suites, native proofs and originals were not replayed."};
}
module.exports={reviewRetry};
