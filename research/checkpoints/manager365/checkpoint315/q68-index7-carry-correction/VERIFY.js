return function(I,H) {
  const checks=[];
  const add=(id,ok,detail)=>checks.push({id,pass:!!ok,detail});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const get=(o,p)=>p.split(".").reduce((v,k)=>v[k],o);
  const put=(o,p,v)=>{const a=p.split(".");let c=o;for(const k of a.slice(0,-1))c=c[k];c[a[a.length-1]]=v;};
  for(const x of I.sets) {
    const tag=x.tag;
    add(tag+".old_audit_hash",eq(H.ident(x.old),x.old_identity),x.old_identity.git_blob);
    add(tag+".new_audit_hash",eq(H.ident(x.selected),x.selected_identity),x.selected_identity.git_blob);
    add(tag+".old_api_hash",eq(H.ident(x.old_api_body),x.old_api_identity),x.old_api_identity.git_blob);
    add(tag+".new_api_hash",eq(H.ident(x.selected_api_body),x.selected_api_identity),x.selected_api_identity.git_blob);
    const matches=[...x.old.matchAll(/\bFoldedDecimal\.carry\b/g)];
    add(tag+".two_old_tokens",matches.length===2,matches.map(m=>m.index));
    add(tag+".no_old_token_in_selected",!/\bFoldedDecimal\.carry\b/.test(x.selected),"Exact recursion-owner substitutions only");
    add(tag+".two_declared_owner_additions",(x.selected.match(/\bDecimalDigits\.carry\b/g)||[]).length===(x.old.match(/\bDecimalDigits\.carry\b/g)||[]).length+2,"No query or assertion removed");
    let forward=x.old;
    for(const s of [...x.spans].reverse()){add(tag+".old_span."+s.offset,forward.slice(s.offset,s.offset+s.old.length)===s.old,s.old);forward=forward.slice(0,s.offset)+s.new+forward.slice(s.offset+s.old.length);}
    add(tag+".whole_forward",forward===x.selected,"Both complete bodies");
    let backward=x.selected;
    for(const s of [...x.spans].reverse()){add(tag+".new_span."+s.after_offset,backward.slice(s.after_offset,s.after_offset+s.new.length)===s.new,s.new);backward=backward.slice(0,s.after_offset)+s.old+backward.slice(s.after_offset+s.new.length);}
    add(tag+".whole_inverse",backward===x.old,"Both complete bodies");
    const oq=[...x.old.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),nq=[...x.selected.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
    add(tag+".axiom_queries_literal",eq(oq,nq),oq.length);
    add(tag+".query_count",nq.length===x.counts.queries,nq.length);
    add(tag+".query_names_unique",new Set(nq).size===nq.length,nq.length);
    add(tag+".example_count",(x.selected.match(/^example\b/gm)||[]).length===x.counts.queries,x.counts.queries);
    add(tag+".imports_literal",eq(x.old.match(/^import .+$/gm),x.selected.match(/^import .+$/gm)),"Import list unchanged");
    add(tag+".no_holes_added",eq(x.old.match(/\b(?:sorry|admit|axiom|native_decide)\b/g)||[],x.selected.match(/\b(?:sorry|admit|axiom|native_decide)\b/g)||[]),"No new proof placeholder or native tactic");
    const a=JSON.parse(x.old_api_body);for(const path of x.api_changed_paths)put(a,path,get(x.selected_api,path));
    add(tag+".api_whole_forward",JSON.stringify(a,null,2)+"\n"===x.selected_api_body,x.api_changed_paths);
    const b=JSON.parse(x.selected_api_body);for(const path of x.api_changed_paths)put(b,path,get(x.old_api,path));
    add(tag+".api_whole_inverse",JSON.stringify(b,null,2)+"\n"===x.old_api_body,x.api_changed_paths);
    add(tag+".api_public_contracts_literal",eq(x.old_api.public,x.selected_api.public),"Full public headers and bodies retained");
    add(tag+".api_inventory_literal",eq(x.old_api.inventory,x.selected_api.inventory),x.counts);
    add(tag+".api_original_nine_literal",eq(x.old_api.original_nine,x.selected_api.original_nine),"Actual original-nine binders retained");
  }
  add("foundation.whole_hash",eq(H.ident(I.foundation),I.owner.source),I.owner.source.git_blob);
  add("foundation.exact_span",I.foundation.slice(I.owner.start_offset,I.owner.end_offset)===I.owner.whole_namespace_prefix,"Exact complete namespace prefix through carry declaration");
  add("foundation.declared_owner",I.owner.whole_namespace_prefix.startsWith("namespace DecimalDigits\n")&&I.owner.whole_namespace_prefix.includes(I.owner.definition),"DecimalDigits.carry");
  for(const x of I.sets)add(x.tag+".exact_corrected_assertion",x.selected.includes(I.corrected_assertion),"Literal recursion and unchanged axiom query");
  add("index7.corrected_parent_identity",eq(I.sets[1].selected_api.retained_post_return.existing_full_audit,I.sets[0].selected_identity),"Same corrected q68 full audit");
  for(const x of I.sources)add("source_unchanged."+x.module,eq(H.ident(x.body),x.identity),x.identity.git_blob);
  return {schema:"p196.carry-owner.executed-data-checks.v1",checks,passed:checks.filter(c=>c.pass).length,total:checks.length,failed:checks.filter(c=>!c.pass),scope:"Cloud JS text/hash/identity only; no Lean/parser/native/provider/ref action."};
};