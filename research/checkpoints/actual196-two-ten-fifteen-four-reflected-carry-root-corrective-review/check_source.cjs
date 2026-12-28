"use strict";
function checkRepair(T,E,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(s,p)=>{const h=H(s);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);};
 for(const r of E.references)C("whole ordinary reference "+r.id,pin(T[r.id],r));
 const D=JSON.parse(T["REPAIR_DELTA.json"]),F=JSON.parse(T["FULL_PUBLIC_TYPES.json"]),B=JSON.parse(T.baseline_review),N=JSON.parse(T["NATIVE_FAILURE_BINDING.json"]),R=JSON.parse(T.actual_result),s=T.source,b=T.before,a=T.audit;
 C("current actual source metadata",E.source_metadata.sha===E.source_commit&&E.source_path.chain[0].sha===E.source_metadata.tree.sha&&E.source_path.leaf.sha===H(s).git_blob&&E.source_path.leaf.size===H(s).bytes);
 C("actual audit copy metadata",E.audit_copy_path.chain[0].sha===E.source_metadata.tree.sha&&E.audit_copy_path.leaf.sha===H(a).git_blob&&E.audit_copy_path.leaf.size===H(a).bytes&&T.audit_copy===a);
 C("all three original source audit review paths",E.original_source_paths.length===3&&E.original_source_paths.every(x=>x.pass&&x.metadata.sha===x.commit&&x.path_readback.leaf.sha===x.git_blob));
 C("source before pin",pin(b,D.before_source)&&pin(b,B.source));
 C("source after pin",pin(s,D.after_source_pin));
 C("original audit remains literal",pin(a,D.original_audit)&&pin(a,B.audit)&&T.audit_copy===a);
 const f=D.frames[0];C("exact unique repair frame",D.frames.length===1&&f.before==="  · simp only [hg]\n"&&f.after==="  · simp only [hg,a,b,c,t]\n"&&b.split(f.before).length===2&&s.split(f.after).length===2);
 C("complete inverse restores previous source",s.replace(f.after,f.before)===b&&H(s).bytes-H(b).bytes===8);
 function decls(x){const ms=[...x.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)\b/gm)];return ms.map((m,i)=>({name:m[1],header:x.slice(m.index,x.indexOf(":=",m.index)),body:x.slice(m.index,ms[i+1]?.index??x.indexOf("\nend P196.",m.index))}));}
 const ds=decls(s),db=decls(b);C("all23 declarations",ds.length===23&&db.length===23);
 for(let i=0;i<23;i++){C("literal header "+db[i].name,ds[i].name===db[i].name&&ds[i].header===db[i].header);if(db[i].name!=="one_five_seven_twelve_growing_profile")C("literal body "+db[i].name,ds[i].body===db[i].body);}
 const changed=ds.filter((x,i)=>x.body!==db[i].body).map(x=>x.name);C("only intended private declaration changes",eq(changed,["one_five_seven_twelve_growing_profile"]));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])C("complete retained map "+k,eq(F[k],B[k]));
 C("same3 public endpoints",F.endpoints.length===3&&eq(F.endpoints,B.endpoints)&&F.explicit_imported_types===3);
 for(const endpoint of F.endpoints){const short=endpoint.split(".").pop(),dec=ds.find(x=>x.name===short),raw=dec.header.slice(dec.header.indexOf(short)+short.length);C("full declaration header "+short,raw===F.raw_public_types[endpoint]);C("full imported type "+short,a.includes("example"+raw+":= by")&&a.includes("exact "+endpoint+" "+F.argument_order[endpoint].join(" ")));C("both axiom commands "+short,s.includes("#print axioms "+endpoint)&&a.includes("#print axioms "+endpoint));}
 C("all existing imports unchanged",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),D.imports_before)&&eq(D.imports_before,D.imports_after));
 for(const [name,off] of [["a",1],["b",2],["c",3],["t",4]])C("retained local carry definition "+name,s.includes("let "+name+" := carry p (L-"+off+")"));
 C("repair occurs on original line365",s.split("\n")[364]==="  · simp only [hg,a,b,c,t]");
 C("original failure explicitly matches goal",T.original.includes(".lean:365:2: error: unsolved goals")&&T.original.includes("⊢ [1, carry p (L - 1), carry p (L - 2), carry p (L - 3), carry p (L - 4)] = [1, a, b, c, t]"));
 C("original pin matches retained failure record",pin(T.original,N.original));
 C("no actual acceptance inherited from failure",R.transcript_valid===true&&R.accepted_module_count===0&&R.checks_failed===0&&R.partition.failed.length===1&&R.partition.unattempted.length===2);
 C("baseline source/API status is not native credit",B.status==="SOURCE_API_PASS_NATIVE_PENDING"&&B.native_acceptance===false&&R.accepted_module_count===0);
 C("distinct author and genuine reviewer",E.source_author!==E.reviewer);
 C("no source holes or added axioms",!/^\s*(?:axiom|unsafe|opaque)\b/m.test(s)&&!/(?<![A-Za-z_])(?:sorry|admit)(?![A-Za-z_])/.test(s));
 C("no review operation replays",Object.values(E.operations).every(x=>x===0));
 return {passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={checkRepair};
