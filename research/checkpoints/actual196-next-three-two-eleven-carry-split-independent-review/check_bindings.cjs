"use strict";
function stable(x){return Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;}
function run(bind,input,apis,metadata){
 const checks=[];function ck(name,v){checks.push({name,ok:!!v});}function eq(a,b){return JSON.stringify(stable(a))===JSON.stringify(stable(b));}
 ck("actual binding source core",bind.source_commit===input.current_source_commit&&bind.source_tree===metadata.source_commit.tree.sha);
 ck("actual binding native pending",bind.native_acceptance===false&&bind.modules.length===3);
 for(const u of input.modules){const b=bind.modules.find(b=>b.module===u.module),A=apis[u.module],n=u.module.split(".").pop();
  ck(n+" actual source identity",eq(b.source,{commit:u.after.ref,path:u.after.path,...u.after.hash}));
  ck(n+" original audit identity",eq(b.audit,{commit:u.audit.ref,path:u.audit.path,...u.audit.hash}));
  ck(n+" exact current source Git leaf",metadata.source_leaves.some(x=>x.path===u.after.path.slice(metadata.prefix.length+1)&&x.sha===u.after.hash.git_blob&&x.size===u.after.hash.bytes));
  ck(n+" original audit copy Git leaf",metadata.source_leaves.some(x=>x.path===u.current_audit.path.slice(metadata.prefix.length+1)&&x.sha===u.audit.hash.git_blob&&x.size===u.audit.hash.bytes));
  ck(n+" final author preserves source leaf",metadata.author_leaves.some(x=>x.path===u.after.path.slice(metadata.prefix.length+1)&&x.sha===u.after.hash.git_blob&&x.size===u.after.hash.bytes));
  ck(n+" final author preserves audit leaf",metadata.author_leaves.some(x=>x.path===u.current_audit.path.slice(metadata.prefix.length+1)&&x.sha===u.audit.hash.git_blob&&x.size===u.audit.hash.bytes));
  ck(n+" exact final endpoints",eq(b.endpoints,A.public_names));
  ck(n+" numeric imported count",Number.isInteger(b.explicit_imported_types)&&b.explicit_imported_types===A.public_names.length);
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])
   ck(n+" exact final "+key,eq(b[key],A[key]));
 }
 const failed=checks.filter(c=>!c.ok);return {passed:checks.length-failed.length,failed:failed.length,checks};
}
module.exports={run};
