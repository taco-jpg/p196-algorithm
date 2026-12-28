return function(I,H,U,route){
 const checks=[],ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Object.assign(new Error(name),{checks});};
 const O=I.overlay,M=I.map,C=I.context,ps=new Map(O.complete_raw_node_pairs.map(p=>[p.path,p])),ctx=new Map(),parent=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",leaf=p=>p.slice(p.lastIndexOf("/")+1),depth=p=>p?p.split("/").length:0;
 const n=e=>e?{mode:e.mode,type:e.type,sha:e.sha??e.git_blob,size:e.type==="tree"?null:(e.size??e.bytes)}:null;
 const sorted=x=>x.slice().sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const ens=x=>sorted(x.map(e=>({path:e.path,...n(e)})));
 for(const r of C.complete_raw_entries){const j=JSON.parse(r.complete_provider_json);ck("context/"+r.sha+"/whole",U.eq(H.pin(r.complete_provider_json),r.identity));ck("context/"+r.sha+"/raw-tree",j.sha===r.sha&&j.truncated===false&&U.treeHash(j.tree)===r.sha);ctx.set(r.sha,j.tree);}
 ck("base/exact-adoption",I.adoption.actual.commit===O.canonical_base.commit&&I.adoption.actual.tree===O.canonical_base.tree&&I.adoption.status==="ADOPTED_PHYSICAL_SUBJECT_MIGRATION_FINAL_GATES_PENDING");
 ck("scope/exact-parents",U.eq(O.required_ordered_parents,["f2c84c7e86cbd0728b90bcd6779c2b72dbe4bb07","daf7e978acd3142234f6650160f1d428c6cbeaf5"]));
 ck("scope/actual-null",O.actual_commit===null&&O.actual_tree===null&&M.current_canonical_result===null&&M.current_native_result===null&&M.current_accounting_component===null);
 ck("scope/exact302",O.operations.length===302&&new Set(O.operations.map(o=>o.path)).size===302&&O.operations.filter(o=>o.operation==="ADD").length===301&&O.operations.filter(o=>o.operation==="MODIFY").length===1&&!O.operations.some(o=>o.operation==="DELETE"));
 const diffs=[],boundaries=[];
 for(const p of O.complete_raw_node_pairs){
  for(const side of ["before","after"]){const sha=p[side+"_sha"],es=p[side+"_entries"];ck("node/"+p.path+"/"+side+"/names",new Set(es.map(e=>e.path)).size===es.length&&es.every(e=>e.path&&!e.path.includes("/")&&!e.path.includes("\0")&&![".",".."].includes(e.path)));ck("node/"+p.path+"/"+side+"/raw",sha===null?es.length===0:U.treeHash(es)===sha);}
  if(p.before_sha)ck("node/"+p.path+"/preimage",ctx.has(p.before_sha)&&U.eq(ens(ctx.get(p.before_sha)),ens(p.before_entries)));
  if(p.path){const pp=ps.get(parent(p.path));ck("node/"+p.path+"/parent",!!pp&&pp.after_entries.find(e=>e.path===leaf(p.path))?.sha===p.after_sha&&(pp.before_entries.find(e=>e.path===leaf(p.path))?.sha??null)===p.before_sha);}
  const b=new Map(p.before_entries.map(e=>[e.path,e])),a=new Map(p.after_entries.map(e=>[e.path,e]));
  for(const name of new Set([...b.keys(),...a.keys()])){const be=b.get(name),ae=a.get(name),path=p.path?p.path+"/"+name:name;if(U.eq(n(be),n(ae)))boundaries.push({path,entry:n(ae)});else if(be?.type==="tree"||ae?.type==="tree")ck("node/"+path+"/child-closure",ps.has(path));else diffs.push({path,before:n(be),after:n(ae)});}
 }
 ck("overlay/exact-leaves",U.eq(sorted(diffs),sorted(O.operations.map(o=>({path:o.path,before:n(o.before),after:n(o.after)})))));
 ck("overlay/exact59-boundaries",boundaries.length===59&&U.eq(sorted(boundaries),sorted(O.unchanged_boundaries)));
 ck("overlay/exact102nodes",ps.size===102);
 ck("overlay/computed-root",ps.get("").before_sha===O.canonical_base.tree&&ps.get("").after_sha===O.computed_prospective_tree);
 ck("inverse/whole-operations",U.eq(O.inverse_operations,O.operations.slice().reverse().map(o=>({path:o.path,operation:o.before?"MODIFY":"DELETE",before:o.after,after:o.before}))));
 const restore=new Map();
 for(const p of [...ps.values()].sort((a,b)=>depth(b.path)-depth(a.path))){
  const es=new Map(p.after_entries.map(e=>[e.path,{...e}]));
  for(const op of O.inverse_operations.filter(o=>parent(o.path)===p.path)){ck("inverse/"+op.path+"/typed-precondition",U.eq(n(es.get(leaf(op.path))),n(op.before)));if(op.after)es.set(leaf(op.path),{path:leaf(op.path),mode:op.after.mode,type:"blob",sha:op.after.git_blob,size:op.after.bytes});else es.delete(leaf(op.path));}
  for(const ch of [...ps.values()].filter(x=>x.path&&parent(x.path)===p.path)){const r=restore.get(ch.path);ck("inverse/"+ch.path+"/child",!!r);if(r.sha===null)es.delete(leaf(ch.path));else es.set(leaf(ch.path),{path:leaf(ch.path),mode:"040000",type:"tree",sha:r.sha,size:null});}
  const ent=ens([...es.values()]),sha=p.before_sha===null?(ent.length?undefined:null):U.treeHash(ent);ck("inverse/"+p.path+"/whole-entries",U.eq(ent,ens(p.before_entries)));ck("inverse/"+p.path+"/raw-hash",sha===p.before_sha);restore.set(p.path,{sha,ent});
 }
 ck("inverse/restores-adopted75cf",restore.get("").sha==="75cf72d0f49b186b83fac853d04746a495f261fe");
 const root=ps.get("");
 ck("roots/exact13",root.before_entries.length===13&&root.after_entries.length===13);
 for(const e of root.before_entries.filter(e=>e.path!=="research"))ck("root/"+e.path+"/unchanged",U.eq(n(e),n(root.after_entries.find(a=>a.path===e.path))));
 ck("root/research-only",O.operations.every(o=>o.path.startsWith("research/"))&&!U.eq(n(root.before_entries.find(e=>e.path==="research")),n(root.after_entries.find(e=>e.path==="research"))));
 const generated=route(I.routing_input),bysha=new Map(M.rows.map(r=>[r.identity.git_blob,r]));
 ck("routes/complete305",M.rows.length===305&&generated.rows.length===305&&bysha.size===305);
 const origins=[];
 for(const r of generated.rows){const m=bysha.get(r.identity.git_blob);ck("route/"+r.identity.git_blob+"/literal-route",!!m&&Object.keys(r).every(k=>U.eq(r[k],m[k])));ck("route/"+r.identity.git_blob+"/metadata-identities",m.unchanged_complete_bytes===true&&m.mode==="100644");if(!r.reuse){const op=O.operations.find(o=>o.path===m.canonical_path);ck("route/"+r.identity.git_blob+"/actual-operation",!!op&&op.operation==="ADD"&&U.eq(op.after,{mode:m.mode,type:"blob",...m.identity})&&U.eq(op.origin,m.materialization_origin));origins.push(m.materialization_origin.commit+"|"+m.materialization_origin.path);}else ck("reuse/"+r.identity.git_blob+"/no-operation",!O.operations.some(o=>o.path===m.canonical_path));}
 ck("origins/299-unique",origins.length===299&&new Set(origins).size===299);
 ck("origins/exact-three",U.eq([...new Set(M.rows.filter(r=>!r.reuse).map(r=>r.materialization_origin.commit))].sort(),["80546f58621deec98fab3d8785c03007bbf7f4cb","9db00c7f04652e09b69e7f4b4bb01b468cae002f","daf7e978acd3142234f6650160f1d428c6cbeaf5"].sort()));
 ck("origins/final-fit-unbound",M.original_context_domain.final_accounting_context_capacity_fit===null);
 function actualPath(path){let sha=O.computed_prospective_tree,p="";const chain=path.split("/");for(let i=0;i<chain.length;i++){const es=ps.get(p)?.after_entries??ctx.get(sha);ck("path/"+path+"/"+i+"/context",!!es);const e=es.find(e=>e.path===chain[i]);ck("path/"+path+"/"+i+"/exists",!!e);if(i===chain.length-1)return e;ck("path/"+path+"/"+i+"/tree",e.type==="tree");sha=e.sha;p=p?p+"/"+chain[i]:chain[i];}}
 for(const r of O.exact_existing_reuses){ck("reuse/"+r.identity.git_blob+"/actual-typed-path",U.eq(n(actualPath(r.canonical_path)),{mode:"100644",type:"blob",sha:r.identity.git_blob,size:r.identity.bytes}));for(const proof of [r.canonical_path_proof,r.original_path_proof]){const e=proof.entry;ck("reuse/"+r.identity.git_blob+"/"+proof.root,U.eq(n(e),{mode:"100644",type:"blob",sha:r.identity.git_blob,size:r.identity.bytes}));}}
 const corr=I.correspondence.pairs[0];ck("pair/exact1",I.correspondence.pairs.length===1&&corr.forward.spans.length===1&&corr.inverse.spans.length===1);
 for(const side of ["before","after"])ck("pair/"+side+"/whole",U.eq(H.pin(corr[side].complete_utf8),corr[side].identity));
 function apply(text,span){const data=H.utf8(text),del=H.utf8(span.delete_utf8),ins=H.utf8(span.insert_utf8),i=span.offset_utf8;ck("pair/span/precondition",Array.from(data.slice(i,i+del.length)).join(",")===Array.from(del).join(","));return U.cat([data.slice(0,i),ins,data.slice(i+del.length)]);}
 ck("pair/forward",H.sha256(apply(corr.before.complete_utf8,corr.forward.spans[0]))===corr.after.identity.sha256);
 ck("pair/inverse",H.sha256(apply(corr.after.complete_utf8,corr.inverse.spans[0]))===corr.before.identity.sha256);
 ck("pair/all-old-prose-retained",corr.forward.spans[0].delete_utf8===""&&corr.after.complete_utf8.replace(corr.forward.spans[0].insert_utf8,"")===corr.before.complete_utf8);
 function normalized(base,path){const s=base.split("/").filter(Boolean);for(const c of path.split("/")){if(c===".."&&!s.length)throw Error("link outside root");if(c==="..")s.pop();else if(c&&c!==".")s.push(c);}return s.join("/");}
 const newText=[{path:M.subject_root+"/README.md",body:I.navigation},{path:corr.path,body:corr.forward.spans[0].insert_utf8}],links=[];
 for(const t of newText)for(const m of t.body.matchAll(/\[[^\]]*\]\(([^)]+)\)/g)){const target=m[1],file=target.split("#")[0],resolved=normalized(parent(t.path),file),e=actualPath(resolved);ck("navigation/"+resolved+"/type",file.endsWith("/")?e.type==="tree":e.type==="blob");if(target.includes("#"))ck("navigation/"+resolved+"/anchor",resolved==="docs/OPEN_PROBLEMS.md"&&target.endsWith("#authoritative-obligation-table")&&/^## Authoritative obligation table$/m.test(I.ledger));links.push({from:t.path,target,resolved});}
 ck("scope/40-inert-Lean",M.rows.filter(r=>!r.reuse&&r.canonical_path.endsWith(".lean.txt")).length===40&&!O.operations.some(o=>o.path.startsWith("lean/")||o.path.endsWith(".olean")||o.path.startsWith(".github/")));
 ck("scope/four-inert-CI",M.rows.filter(r=>!r.reuse&&r.subject==="publication/inert-ci").length===4&&M.rows.filter(r=>r.subject==="publication/inert-ci").every(r=>/\.((py)|(yml))\.txt$/.test(r.canonical_path)));
 ck("scope/no-agent-canonical-paths",O.operations.every(o=>!/(^|\/)[^/]*agent[0-9]+/i.test(o.path)&&!o.path.includes("2fda-native-symbolic")));
 ck("counts/derived-only",O.counts.after_files_derived===37112+301&&O.counts.fresh_census===false);
 ck("counts/payload-bytes",M.rows.filter(r=>!r.reuse).reduce((n,r)=>n+r.identity.bytes,0)===44688535);
 ck("status/literal-original",U.eq(M.historical_status,I.routing_input.modules.length?I.original_state:null));
 ck("status/no-new-adoption",M.counts.new_native_acceptance===0&&M.historical_status.unresolved.actual196_resolved===false);
 ck("status/navigation-qualified",["Decimal196 remains open","The p=0,a=1 continuation","no b=0 theorem is asserted","No full inherited-API review","R30/R31","execution scope, not a count of new mathematical discoveries","zero new canonical admissions","Final accounting capacity"].every(x=>I.navigation.includes(x)));
 return {schema:"p196.main25.author-canonical-route-overlay-checks.v1",status:"PASS",checks,total:checks.length,complete_links:links,counts:O.counts,computed_prospective_tree:O.computed_prospective_tree,qualification:"Pure SOURCE construction and static checks; no physical tree/commit/native/runtime acceptance."};
};