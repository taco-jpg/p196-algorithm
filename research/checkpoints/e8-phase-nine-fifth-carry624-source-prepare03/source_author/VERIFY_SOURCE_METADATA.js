function verifyFifthSource03(x,H,G){
 const checks=[], C=(id,pass)=>checks.push({id,pass:!!pass}), eq=(id,a,b)=>C(id,JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)));
 for(const [k,v] of Object.entries(x))if(v&&typeof v.text==="string"&&v.pin)eq("fullpin."+k,G.textPin(v.text),v.pin);
 const a=x.old_api.json,b=x.api.json,d=x.delta.json,iv=x.inverse.json,od=x.old_dependencies.json,nd=x.dependencies.json;
 eq("source.before",d.before,x.old_source.pin);eq("source.after",d.after,x.source.pin);
 const old=d.change.old,now=d.change.replacement,at=x.old_source.text.indexOf(old);
 C("source.unique.old",at>=0&&x.old_source.text.indexOf(old,at+1)<0);
 C("source.unique.current",x.source.text.indexOf(now)>=0&&x.source.text.indexOf(now,x.source.text.indexOf(now)+1)<0);
 eq("source.forward",x.old_source.text.replace(old,now),x.source.text);eq("source.reverse",x.source.text.replace(now,old),x.old_source.text);
 eq("inverse.count",iv.group_count,1);eq("inverse.current",iv.current_source,x.source.pin);eq("inverse.failed",iv.failed_source,x.old_source.pin);
 eq("inverse.root_delta",iv.root_delta,x.delta.pin);eq("inverse.group.old",iv.groups[0].old_text,old);eq("inverse.group.new",iv.groups[0].new_text,now);
 eq("inverse.offsets",iv.groups[0].old_offsets_utf16,[at]);eq("inverse.current_offsets",iv.groups[0].new_offsets_utf16,[at]);
 C("inverse.forward_reverse",iv.forward_exact&&iv.reverse_exact);
 eq("API.source",b.source,x.source.pin);eq("API.headers.count",b.own_declarations.length,8);eq("API.types.count",b.public_types.length,2);
 eq("API.public_types.unchanged",b.public_types,a.public_types);
 for(let i=0;i<8;i++){const p=a.own_declarations[i],q=b.own_declarations[i];eq("decl.name."+i,q.name,p.name);eq("decl.header."+i,q.header,p.header);
 eq("decl.old.range."+i,x.old_source.text.slice(p.start_utf16,p.end_utf16),p.text);
 eq("decl.current.range."+i,x.source.text.slice(q.start_utf16,q.end_utf16),q.text);eq("decl.body.pin."+i,G.textPin(q.text),q.pin);
 eq("decl.header.range."+i,x.source.text.slice(q.header_start_utf16,q.header_end_utf16),q.header);eq("decl.header.pin."+i,G.textPin(q.header),q.header_pin);
 C("decl.header.containment."+i,q.start_utf16<=q.header_start_utf16&&q.header_start_utf16<q.header_end_utf16&&q.header_end_utf16<=q.end_utf16);
 eq("decl.body.delta."+i,p.text.replace(old,now),q.text);}
 eq("API.changed_body_count",b.own_declarations.filter((v,i)=>v.text!==a.own_declarations[i].text).length,1);
 for(let i=0;i<2;i++){const q=b.public_type_bindings[i];eq("type.source."+i,q.source,x.source.pin);eq("type.header."+i,q.header,a.public_type_bindings[i].header);
 eq("type.range."+i,x.source.text.slice(q.start_utf16,q.end_utf16),q.header);eq("type.pin."+i,G.textPin(q.header),q.header_pin);C("type.containment."+i,q.start_utf16<q.end_utf16&&q.end_utf16<=q.declaration_end_utf16);}
 for(const key of ["imports","complete_supplier_source_files","complete_consumed_supplier_spans","inherited_private_alias_count","new_private_alias_count","math_interface","scope_limitations","limits","expected_axioms","span_pin_semantics"])eq("API.unchanged."+key,b[key],a[key]);
 eq("suppliers.source_count",b.complete_supplier_source_files.length,13);eq("suppliers.span_count",b.complete_consumed_supplier_spans.length,53);
 eq("suppliers.aliases",b.inherited_private_alias_count,14);eq("suppliers.new_aliases",b.new_private_alias_count,0);
 eq("dependencies.source",nd.source,x.source.pin);
 for(const key of Object.keys(od))if(!["schema","source","repair_history"].includes(key))eq("dependencies.unchanged."+key,nd[key],od[key]);
 eq("dependencies.count",Object.keys(nd.complete_accepted_records).length,104);
 for(const [name,value]of Object.entries(od.complete_accepted_records))eq("record."+name,nd.complete_accepted_records[name],value);
 const syntax=t=>({imports:t.split("\n").filter(l=>/^import /.test(l)),options:t.split("\n").filter(l=>/^set_option /.test(l)),prints:t.split("\n").filter(l=>/^#print axioms /.test(l))});
 eq("source.imports_options_prints",syntax(x.source.text),syntax(x.old_source.text));
 C("source.raw_forbidden_guard",!(/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(x.source.text)));
 C("diagnostic.exact_message",x.log.text.includes("no goals to be solved"));eq("diagnostic.pin",d.native_failure.complete_strict_log,x.log.pin);
 eq("repair.current_pin",b.repair.source_inverse,x.inverse.pin);eq("repair.region",b.repair.region_count,1);
 function applyJSON(t,g,rev){const v=JSON.parse(t);for(const q of g.groups){const present=rev?q.old_present:q.new_present,value=rev?q.old_value:q.new_value;if(present)v[q.key]=value;else delete v[q.key];}const order=rev?g.old_key_order:g.new_key_order;return JSON.stringify(Object.fromEntries(order.map(k=>[k,v[k]])),null,2)+"\n";}
 for(const [k,oldV,newV]of [["API",x.old_api,x.api],["dependencies",x.old_dependencies,x.dependencies]]){const g=x.metadata_inverse.json[k];eq("metadata."+k+".forward",applyJSON(oldV.text,g,false),newV.text);eq("metadata."+k+".reverse",applyJSON(newV.text,g,true),oldV.text);}
 const failed=checks.filter(c=>!c.pass);return {schema:"p196.e8-fifth-source03-author-metadata-checks.v1",status:failed.length?"BLOCKED":"PASS_SOURCE_METADATA_ONLY_UNCOMPILED",checks,check_count:checks.length,passed:checks.length-failed.length,failed,source:x.source.pin,source_regions:1,unchanged_headers:8,unchanged_public_types:2,accepted_records:104,source_math_re_review:false,compiler_invoked:false,new_acceptance:false,original_requests:0,opaque_reads:0,LOCAL_gets:0,ref_writes:0,runtime_actions:0};
}
