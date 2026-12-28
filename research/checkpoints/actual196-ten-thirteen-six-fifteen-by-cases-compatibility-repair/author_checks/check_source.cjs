"use strict";
const {H}=require("./hash_runtime.cjs");
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function decls(s){
 const ms=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_']+)/gm)];
 return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index),stop=end<0?s.length:end,cut=s.indexOf(":=",m.index);if(cut<0||cut>=stop)throw Error("Declaration boundary "+m[3]);return{name:m[3],private:!!m[1],header:s.slice(m.index,cut),raw:s.slice(m.index+m[0].length,cut),whole:s.slice(m.index,stop)};});
}
function checkTask38(input){
 const checks=[],add=(id,ok)=>checks.push({id,ok:!!ok});
 const refs=Object.fromEntries(input.references.map(r=>[r.id,r]));
 const text=id=>{if(typeof refs[id]?.content!=="string")throw Error("Missing full input "+id);return refs[id].content;},json=id=>JSON.parse(text(id));
 for(const r of input.references)add("reference-pin:"+r.id,eq(H(r.content),r.pin));
 add("unique-complete-references",Object.keys(refs).length===input.references.length&&input.reference_count===input.references.length);
 const before=text("original_source"),after=text("current_source"),audit=text("original_audit");
 const delta=json("REPAIR_DELTA.json"),authority=json("ORIGINAL_AUTHORITY.json"),oldApi=json("original_api"),expected=json("API_EXPECTATIONS.json"),api=json("current_api"),binding=json("actual_binding");
 const core="3981319eb391fa11ae79a66d0c5148d4de009832",auditCore="40cdc9f1f59c2bba75857ee37c0cf807aa71c13a",bound="dd10664efe1c589fed80abb6d657808c54c6dcbd";
 const prefix="research/checkpoints/actual196-ten-thirteen-six-fifteen-by-cases-compatibility-repair",pinKeys=["bytes","sha256","git_blob"];
 add("current-source-pin",pinKeys.every(k=>H(after)[k]===delta.after[k])&&H(after).bytes===31603&&H(after).git_blob==="162abf69449330b73caa5835aad6bdb632eb8581");
 add("original-source-pin",pinKeys.every(k=>H(before)[k]===authority.source[k])&&H(before).bytes===31359);
 add("five-preserved-frames",delta.frames.length===5&&delta.frame_count===5);
 let fwd=before;
 for(const f of delta.frames){
   add("single-before:"+f.id,fwd.split(f.before).length-1===1);
   add("before-frame-pin:"+f.id,eq(H(f.before),f.before_pin));
   add("after-frame-pin:"+f.id,eq(H(f.after),f.after_pin));
   add("frame-byte-delta:"+f.id,H(f.after).bytes-H(f.before).bytes===f.byte_delta);
   const replacement="    by_cases "+f.hypothesis_name+" : "+f.goal+"\n    · exact "+f.hypothesis_name+"\n    apply False.elim\n";
   add("same-goal-wrapper:"+f.id,f.before.replace("    by_contra "+f.hypothesis_name+"\n",replacement)===f.after);
   add("negative-tail-literal:"+f.id,f.before.endsWith(f.negative_tail)&&f.after.endsWith(f.negative_tail));
   fwd=fwd.replace(f.before,f.after);
 }
 add("whole-forward",fwd===after);
 let inv=after;
 for(const f of [...delta.frames].reverse()){add("single-after:"+f.id,inv.split(f.after).length-1===1);inv=inv.replace(f.after,f.before);}
 add("whole-inverse",inv===before);
 add("exact-plus244",H(after).bytes-H(before).bytes===244&&delta.frames.reduce((n,f)=>n+f.byte_delta,0)===244);
 add("five-old-zero-current-by-contra",(before.match(/\bby_contra\b/g)||[]).length===5&&(after.match(/\bby_contra\b/g)||[]).length===0);
 const a=decls(before),b=decls(after),changed=new Set(delta.frames.map(f=>f.declaration));
 add("thirty-declarations",a.length===30&&b.length===30);
 add("four-changed-declarations",changed.size===4);
 for(let i=0;i<a.length;i++){
   add("literal-header:"+a[i].name,a[i].name===b[i].name&&a[i].header===b[i].header);
   if(!changed.has(a[i].name))add("literal-unrelated-body:"+a[i].name,a[i].whole===b[i].whole);
   else {let s=a[i].whole;for(const f of delta.frames.filter(f=>f.declaration===a[i].name))s=s.replace(f.before,f.after);add("position-bound-frames:"+a[i].name,s===b[i].whole);}
 }
 add("twenty-six-unrelated",a.filter(d=>!changed.has(d.name)).length===26);
 const lines=(s,p)=>s.split("\n").filter(l=>l.startsWith(p));
 add("imports-literal",eq(lines(before,"import "),lines(after,"import ")));
 add("actual-five-imports",eq(lines(after,"import ").map(s=>s.slice(7)),api.direct_dependencies)&&api.direct_dependencies.length===5);
 add("options-literal",eq(lines(before,"set_option "),lines(after,"set_option ")));
 add("source-print-commands-literal",eq(lines(before,"#print axioms "),lines(after,"#print axioms "))&&lines(after,"#print axioms ").length===2);
 add("original-audit-pin",pinKeys.every(k=>H(audit)[k]===authority.audit[k])&&H(audit).bytes===9401);
 add("literal-current-audit-copy",text("current_audit_copy")===audit);
 add("two-public-declarations",b.filter(d=>!d.private).length===2);
 const auditMs=[...audit.matchAll(/^example\b/gm)],examples=auditMs.map((m,i)=>{const end=i+1<auditMs.length?auditMs[i+1].index:audit.indexOf("\n#print axioms",m.index),cut=audit.indexOf(":=",m.index);return{raw:audit.slice(m.index+7,cut),body:audit.slice(cut+2,end<0?audit.length:end).trim()};});
 add("two-complete-audit-examples",examples.length===2);
 add("endpoint-order",eq(api.endpoints,expected.endpoints));
 for(let i=0;i<api.endpoints.length;i++){
   const endpoint=api.endpoints[i],name=endpoint.split(".").pop(),d=b.find(d=>d.name===name),raw=d.raw,args=api.argument_order[endpoint];
   for(const k of ["raw_public_types","raw_expanded_types"]){add("current-"+k+":"+name,api[k][endpoint]===raw);add("inherited-"+k+":"+name,api[k][endpoint]===oldApi[k][endpoint]&&api[k][endpoint]===expected[k][endpoint]);}
   for(const k of ["full_public_types","full_expanded_types"]){add("current-"+k+":"+name,api[k][endpoint]===raw.trim());add("inherited-"+k+":"+name,api[k][endpoint]===oldApi[k][endpoint]&&api[k][endpoint]===expected[k][endpoint]);}
   add("audit-full-raw-type:"+name,examples[i].raw===raw);
   add("audit-explicit-caller:"+name,examples[i].body==="by\n  exact "+endpoint+" "+args.join(" "));
   add("explicit-argument-count:"+name,args.length===[13,9][i]&&api.explicit_argument_counts[endpoint]===args.length);
   add("raw-byte-count:"+name,H(raw).bytes===[2478,6166][i]);
   add("raw-type-binding:"+name,eq(H(raw),binding.raw_type_pins[endpoint]));
   add("full-type-binding:"+name,eq(H(raw.trim()),binding.full_type_pins[endpoint]));
 }
 add("numeric-imported-two",api.explicit_imported_types===2&&binding.explicit_imported_types===2);
 add("all-four-map-keys",["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"].every(k=>eq(Object.keys(api[k]),api.endpoints)));
 for(const k of ["source_origin","source_origin_commit","source_snapshot"])add("strict-source-alias:"+k,api[k]===core);
 for(const k of ["audit_origin","audit_origin_commit","audit_snapshot"])add("strict-audit-alias:"+k,api[k]===auditCore);
 add("full-current-source-locator",api.source.commit===core&&api.source.path===prefix+"/sources/TenThirteenSixFifteenSelection.lean.txt"&&pinKeys.every(k=>api.source[k]===H(after)[k]));
 add("full-original-audit-locator",eq(api.audit,authority.audit)&&api.audit.commit===auditCore);
 add("api-bound-pin",eq(H(text("current_api")),binding.api_pin));
 const commit=json("core_commit"),subtree=json("core_subtree");
 add("actual-current-core",commit.sha===core&&commit.tree.sha===binding.source_tree&&commit.parents.length===1&&commit.parents[0].sha===binding.sole_parent);
 add("core-sole-original-parent",binding.sole_parent==="c7e48ed421863d64ea8bb7aeb213ab412eca1681");
 add("actual-core-subtree",subtree.sha===binding.source_subtree&&!subtree.truncated&&subtree.tree.filter(e=>e.type==="blob").length===7);
 const ids={"API_EXPECTATIONS.json":"API_EXPECTATIONS.json","ORIGINAL_AUTHORITY.json":"ORIGINAL_AUTHORITY.json","README.md":"README.md","REPAIR_DELTA.json":"REPAIR_DELTA.json","SOURCE_STATUS.json":"SOURCE_STATUS.json","sources/ImportedAudit.lean.txt":"current_audit_copy","sources/TenThirteenSixFifteenSelection.lean.txt":"current_source"};
 for(const [path,id]of Object.entries(ids)){const e=subtree.tree.find(e=>e.path===path&&e.type==="blob"),p=H(text(id));add("actual-core-leaf:"+path,!!e&&e.sha===p.git_blob&&e.size===p.bytes);}
 for(const [id,dir,r]of[["original_source","before_directory",authority.source],["original_audit","audit_directory",authority.audit],["original_api","api_directory",authority.api]]){
  const e=json(dir).find(e=>e.path===r.path),p=H(text(id));add("actual-original-leaf:"+id,!!e&&e.sha===p.git_blob&&e.size===p.bytes&&refs[id].commit===r.commit);
 }
 const bc=json("binding_commit"),bt=json("binding_subtree"),oldLeaves=subtree.tree.filter(e=>e.type==="blob"),newLeaves=bt.tree.filter(e=>e.type==="blob");
 add("actual-binding-lineage",bc.sha===bound&&bc.parents.length===1&&bc.parents[0].sha===core&&bc.tree.sha===input.binding_tree);
 add("actual-binding-subtree",bt.sha===input.binding_subtree&&!bt.truncated);
 add("exact-two-documentary-additions",newLeaves.length===oldLeaves.length+2&&newLeaves.filter(e=>!oldLeaves.some(o=>o.path===e.path)).map(e=>e.path).sort().join("|")==="API_BINDINGS.json|binding/ACTUAL_SOURCE_BINDING.json");
 for(const e of oldLeaves)add("bound-core-preservation:"+e.path,newLeaves.some(n=>n.path===e.path&&n.sha===e.sha&&n.mode===e.mode&&n.size===e.size));
 for(const [path,id]of[["API_BINDINGS.json","current_api"],["binding/ACTUAL_SOURCE_BINDING.json","actual_binding"]]){const e=newLeaves.find(e=>e.path===path),p=H(text(id));add("actual-binding-leaf:"+path,!!e&&e.sha===p.git_blob&&e.size===p.bytes&&refs[id].commit===bound);}
 add("complete-parent-attachment-literal",a.find(d=>d.name==="actual196_ten_four_eight_one_high_second_frontier").whole===b.find(d=>d.name==="actual196_ten_four_eight_one_high_second_frontier").whole);
 add("author-only-native-pending",api.native_acceptance===false&&binding.native_acceptance===false&&binding.author_completion_only===true&&binding.independent_review_pending===true);
 add("no-mathematical-revalidation",api.compatibility_scope.new_mathematics===false&&api.compatibility_scope.full_math_revalidated===false);
 return{schema:"p196-task38-recovered-current-author-checks-v1",author:"Serotine134 /root/verification_access",source_core:core,binding_commit:bound,checks_passed:checks.filter(c=>c.ok).length,checks_failed:checks.filter(c=>!c.ok).length,checks};
}
module.exports={checkTask38};
