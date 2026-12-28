"use strict";
function declarations(source){
 const starts=[...source.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)\b/gm)],out={};
 for(let i=0;i<starts.length;i++){const end=i+1<starts.length?starts[i+1].index:source.indexOf("\nend ",starts[i].index);out[starts[i][1]]=source.slice(starts[i].index,end).replace(/\n\/--[\s\S]*$/,"").trimEnd();}
 return out;
}
function rawType(source,name){const tag="theorem "+name,a=source.indexOf(tag),b=source.indexOf(":= by",a+tag.length);if(a<0||b<0)throw Error(name);return source.slice(a+tag.length,b);}
function checkRepair(input,hash){
 const rows=[],check=(name,pass,evidence)=>rows.push({name,pass:!!pass,evidence}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),T=input.texts;
 const before=T.before,source=T["core/sources/TenThirteenEightReturnObstruction.lean.txt"],audit=T["core/sources/ImportedAudit.lean.txt"];
 const old=declarations(before),cur=declarations(source),oldApi=JSON.parse(T["before-api"]),api=JSON.parse(T["bound/API_BINDINGS.json"]),binding=JSON.parse(T["bound/ACTUAL_SOURCE_BINDING.json"]);
 const delta=JSON.parse(T["core/REPAIR_DELTA.json"]),invariance=JSON.parse(T["core/DECLARATION_INVARIANCE.json"]),prov=JSON.parse(T["core/PROVENANCE.json"]),status=JSON.parse(T["bound/STATUS.json"]),commit=JSON.parse(T["actual-core"]);
 for(const r of input.references)check("whole ordinary input "+r.id,["bytes","sha256","git_blob"].every(k=>hash(T[r.id])[k]===r[k]),{url:r.url,pin:hash(T[r.id])});
 check("exact current source core",input.source_core==="fc0768763f6e6286855c2af11ca79b1e28ce167b"&&commit.sha===input.source_core,commit.sha);
 check("actual core parent and tree",commit.parents.length===1&&commit.parents[0].sha==="ecd5e57bdc8547f2586af6d7c45a0b06a91f3275"&&commit.tree.sha==="ba6b6cb9b0e0c97bf06d2d43145ba5ac8d83d590",commit.tree);
 check("whole before identity",eq(hash(before),delta.before_pin)&&prov.previous_source.origin==="8c71b5b9163fae7428ad1f5730aec0255dab859c",prov.previous_source);
 check("whole after identity",eq(hash(source),delta.after_pin)&&hash(source).bytes-hash(before).bytes===205,delta.after_pin);
 check("exactly four reversible frames",delta.frames.length===4,4);
 let fwd=before;
 for(const f of delta.frames){check("unique forward frame "+f.id,fwd.split(f.before).length-1===f.count&&f.count===1,f.count);check("frame pins "+f.id,eq(hash(f.before),f.before_pin)&&eq(hash(f.after),f.after_pin),f.after_pin);fwd=fwd.replace(f.before,f.after);}
 check("complete forward source equality",fwd===source,hash(fwd));
 let inverse=source;for(const f of [...delta.frames].reverse()){check("unique inverse frame "+f.id,inverse.split(f.after).length-1===1,1);inverse=inverse.replace(f.after,f.before);}
 check("complete inverse source equality",inverse===before,hash(inverse));
 check("zero remaining unsupported wrappers",(before.match(/\bby_contra\b/g)||[]).length===4&&!/\bby_contra\b/.test(source),true);
 check("all31 declaration identities",Object.keys(old).length===31&&eq(Object.keys(old),Object.keys(cur))&&invariance.records.length===31,Object.keys(cur));
 const changed=delta.frames.map(f=>f.declaration);
 for(const n of Object.keys(old)){
   const header=t=>t.slice(0,t.indexOf(":=")),rec=invariance.records.find(x=>x.name===n);
   check("literal header "+n,header(old[n])===header(cur[n])&&rec.header_literal===true,hash(header(cur[n])));
   check("declaration body scope "+n,(changed.includes(n)?old[n]!==cur[n]:old[n]===cur[n])&&rec.body_literal===!changed.includes(n)&&eq(hash(old[n]),rec.before)&&eq(hash(cur[n]),rec.after),rec.body_literal);
 }
 check("exact27 unrelated literal declarations",invariance.records.filter(x=>x.body_literal).length===27,27);
 for(const n of changed.slice(0,3)){
   const a=old[n].slice(old[n].indexOf("    have hb :=")),b=cur[n].slice(cur[n].indexOf("    have hb :="));
   check("whole negative arithmetic tail "+n,a===b,hash(a));
   check("explicit equality/False elimination "+n,cur[n].includes("by_cases hnot : carry p L = 0\n    · exact hnot\n    apply False.elim\n"),true);
 }
 const sel=changed[3];
 check("whole selector negative branch literal",old[sel].slice(old[sel].indexOf("  have hb0"))===cur[sel].slice(cur[sel].indexOf("  have hb0")),true);
 check("selector exact proposition and positive branch",cur[sel].includes("by_cases hbnot : b = 1\n  · exact hbnot\n  apply False.elim\n"),true);
 check("original complete audit literal",audit===T.audit&&eq(hash(audit),{bytes:oldApi.audit.bytes,sha256:oldApi.audit.sha256,git_blob:oldApi.audit.git_blob}),hash(audit));
 check("unchanged imports",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),oldApi.direct_imports)&&eq(api.direct_imports,oldApi.direct_imports),api.direct_imports);
 check("unchanged options",eq(source.split("\n").filter(x=>x.startsWith("set_option ")),before.split("\n").filter(x=>x.startsWith("set_option "))),true);
 check("unchanged source prints",eq(source.split("\n").filter(x=>x.startsWith("#print ")),before.split("\n").filter(x=>x.startsWith("#print "))),true);
 check("four public endpoints",eq(api.endpoints,oldApi.endpoints)&&api.endpoints.length===4&&api.explicit_imported_types===4&&api.full_type_count===4&&api.full_endpoint_count===4,api.endpoints);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])
   check("literal complete API map "+key,eq(api[key],oldApi[key])&&eq(binding[key],api[key]),Object.keys(api[key]));
 for(const f of api.endpoints){
   const n=f.split(".").at(-1),raw=rawType(source,n),prior=rawType(before,n),order=api.argument_order[f];
   check("same full raw public type "+n,raw===prior&&raw===api.raw_public_types[f]&&raw===api.raw_expanded_types[f],raw);
   check("same full trimmed public type "+n,raw.trim()===api.full_public_types[f]&&raw.trim()===api.full_expanded_types[f],raw.trim());
   check("full imported example "+n,audit.includes("example"+raw+":= by"),raw);
   check("explicit original imported caller "+n,audit.includes("exact "+f+" "+order.join(" "))&&order.length===api.explicit_argument_counts[f],order);
   check("source and audit print "+n,source.includes("#print axioms "+f)&&audit.includes("#print axioms "+f),f);
   if(n!==sel)check("whole public proof literal "+n,old[n]===cur[n],hash(cur[n]));
 }
 check("current source origin strings",api.source_origin===input.source_core&&api.source_commit===input.source_core&&api.source.origin===input.source_core&&binding.source_origin===input.source_core,api.source_origin);
 check("current source path and pin",api.source_path===input.prefix+"/sources/TenThirteenEightReturnObstruction.lean.txt"&&api.source.path===api.source_path&&eq(hash(source),{bytes:api.source.bytes,sha256:api.source.sha256,git_blob:api.source.git_blob}),api.source);
 check("original audit authority strings",api.audit_origin==="f29f68e27175b4a3fd823970faae2830ba448ec4"&&api.audit_commit===api.audit_origin&&api.audit.origin===api.audit_origin&&binding.audit_origin===api.audit_origin&&api.audit_path===oldApi.audit_authority.path,api.audit);
 check("audit copy separately bound",api.audit_copy.origin===input.source_core&&api.audit_copy.path===input.prefix+"/sources/ImportedAudit.lean.txt"&&api.audit_copy.git_blob===api.audit.git_blob,api.audit_copy);
 check("historical source and genuine not upgraded",api.previous_source_authority.origin===prov.previous_source.origin&&prov.previous_genuine.applies_to_new_source===false&&api.current_genuine_review.status==="PENDING_DISTINCT_REVIEW",prov.previous_genuine);
 check("native/source distinctions",api.native_acceptance===false&&binding.native_acceptance===false&&status.native_acceptance===false&&status.source_binding_pending===false&&status.independent_genuine_pending===true,status.status);
 check("no new mathematical primitive",!/^\s*(?:axiom|sorry|admit)\b/m.test(source)&&!source.includes("native_decide"),true);
 check("no prior-suite or operational execution",prov.old_suites_reexecuted===false&&Object.values(prov.actual_operations).every(x=>x===0),prov.actual_operations);
 const trees=input.references.filter(x=>x.id.startsWith("actual-tree/")).map(r=>JSON.parse(T[r.id]));let sha=commit.tree.sha;
 input.prefix.split("/").forEach((part,i)=>{const e=trees[i].tree.find(x=>x.path===part&&x.type==="tree");check("actual tree component "+part,trees[i].sha===sha&&!!e,e);sha=e.sha;});
 const pt=trees[3],st=trees[4],dir=pt.tree.find(x=>x.path==="sources");check("actual current source directory",pt.sha===sha&&dir?.sha===st.sha,dir);
 for(const[n,p]of Object.entries(binding.whole_core_files)){const e=(n.startsWith("sources/")?st.tree:pt.tree).find(x=>x.path===n.split("/").at(-1)&&x.type==="blob");check("actual core file "+n,e?.sha===p.git_blob&&eq(hash(T["core/"+n]),p),p);}
 return {schema:"p196-task30-four-wrapper-source-author-checks-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,checks:rows,lean_executions:0,old_suite_replays:0,native_acceptance:false};
}
module.exports={checkRepair};
