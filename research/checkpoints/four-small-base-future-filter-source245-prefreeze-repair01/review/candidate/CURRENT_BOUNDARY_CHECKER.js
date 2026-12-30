function check245SingleProofRemoval(c,H){
 const rows=[],eq=(id,a,b)=>rows.push({id,pass:JSON.stringify(a)===JSON.stringify(b)}),ok=(id,v)=>rows.push({id,pass:!!v});
 const decls=s=>{const m=[...s.matchAll(/^(?:private\s+)?(theorem|def)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];return m.map((x,i)=>{const whole=s.slice(x.index,i+1<m.length?m[i+1].index:s.length),k=whole.indexOf(":=");if(k<0)throw Error("missing body");return{name:x[2],kind:x[1],header:whole.slice(0,k),body:whole.slice(k),whole};});};
 const a=decls(c.original),b=decls(c.current),g=c.delta.groups[0];
 eq("original_source_pin",H.fingerprint(c.original).git_blob_sha1,"86a56ba917550fa41d017038c32c443f09fbe6bd");
 eq("current_source_pin",H.fingerprint(c.current).git_blob_sha1,"e592ff8e8c1bb77b556475259fd916a3a1a8105d");
 eq("complete_audit_pin",H.fingerprint(c.audit).git_blob_sha1,"ccd5fc02686c89c3fb932f26fc770223aec13439");
 eq("one_exact_group",c.delta.groups.length,1);eq("unique_old_anchor",c.original.split(g.before).length-1,1);eq("unique_new_anchor",c.current.split(g.after).length-1,1);
 eq("full_forward",c.original.replace(g.before,g.after),c.current);eq("full_inverse",c.current.replace(g.after,g.before),c.original);
 eq("exact_one_line_deletion",g.before.replace("  decide\n",""),g.after);eq("exact_nine_byte_reduction",H.fingerprint(c.original).bytes-H.fingerprint(c.current).bytes,9);
 eq("all_declaration_inventory",a.map(x=>[x.name,x.kind]),b.map(x=>[x.name,x.kind]));
 const changed=[];for(let i=0;i<a.length;i++){eq("header_"+a[i].name,a[i].header,b[i].header);if(a[i].body===b[i].body)eq("other_body_"+a[i].name,a[i].body,b[i].body);else changed.push(a[i].name);}
 eq("only_selected_private_body",changed,["low100_high000_forces_one"]);
 const get=(s,name)=>{const start=s.indexOf("private theorem "+name),end=s.indexOf("\nprivate theorem",start+20);if(start<0||end<0)throw Error("missing selected declaration");return s.slice(start,end).trimEnd()+"\n";};
 eq("original_declaration_exact_failed244_copy",get(c.original,"low100_high000_forces_one"),get(c.failed244,"low100_high000_forces_one"));
 eq("current_declaration_exact_reviewed244_repair",get(c.current,"low100_high000_forces_one"),get(c.repaired244,"low100_high000_forces_one"));
 const qs=s=>s.split("\n").filter(x=>/^#(?:check|print axioms)\s/.test(x));
 eq("four_source_queries_unchanged",qs(c.current),qs(c.original));eq("source_and_audit_query_counts",[qs(c.current).length,qs(c.audit).length],[4,4]);
 eq("prior172_source_pair",[c.peer.source,c.peer.full_literal_audit],[H.fingerprint(c.original),H.fingerprint(c.audit)]);
 ok("no_new_axiom_or_placeholder",!/\b(?:sorry|admit|axiom|unsafe|partial)\b/.test(c.current));
 return {schema:"p196-source245-one-line-prefreeze-focused-author-checks-v1",status:rows.every(x=>x.pass)?"PASS_EXACT_PRIVATE_ONE_LINE_REPAIR":"FAIL",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),declarations:a.length,unchanged_headers:a.length,unchanged_other_bodies:a.length-1,rows,old172_source_suite_executed:false,actual245_native_execution:0,provider:0,ref:0};
}
