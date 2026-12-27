// Independent immutable-source, dependency and Library checkers; no Lean, runtime, original or ref operation.
const verifySource = (function(input,pin){
const checks=[],add=(id,pass,detail={})=>{checks.push({id,pass,detail});};
const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const source=input.source.text,base=input.payloads["baseline/EightBulkLeftBoundaryCropClock.lean"].text,inv=input.inverse.json,api=input.api.json,packet=input.packet.json,files=input.payloads;
const fullPin=(t,p)=>{const q=pin(t);return q.git_blob===p.git_blob&&q.sha256===p.sha256&&q.bytes===p.bytes;};
add("source.full_pin",fullPin(source,packet.source));add("baseline.full_pin",fullPin(base,packet.baseline_source));
for(const m of packet.members)add("member."+m.path,!!files[m.path]&&fullPin(files[m.path].text,m));
let t=base;const stages=[];
const locations=(s,needle)=>{const a=[];let i=0;while((i=s.indexOf(needle,i))>=0){a.push(i);i+=Math.max(1,needle.length);}return a;};
for(const g of inv.groups){
add("forward."+g.id+".before_stage",fullPin(t,g.before_stage));
add("forward."+g.id+".count",g.before_offsets_utf16.length===g.count&&same(locations(t,g.before),g.before_offsets_utf16));
for(const o of [...g.before_offsets_utf16].sort((a,b)=>b-a)){add("forward."+g.id+"."+o,t.slice(o,o+g.before.length)===g.before);t=t.slice(0,o)+g.after+t.slice(o+g.before.length);}
add("forward."+g.id+".after_stage",fullPin(t,g.after_stage));add("forward."+g.id+".after_offsets",g.after_offsets_utf16.every(o=>t.slice(o,o+g.after.length)===g.after));
stages.push({id:g.id,pin:pin(t)});
}
add("inverse.groups",inv.groups.length===16&&inv.group_count===16);add("inverse.sites",inv.groups.reduce((s,g)=>s+g.count,0)===17&&inv.site_count===17);add("whole.forward",t===source);
for(const g of [...inv.groups].reverse()){
add("reverse."+g.id+".after_stage",fullPin(t,g.after_stage));
for(const o of [...g.after_offsets_utf16].sort((a,b)=>b-a)){add("reverse."+g.id+"."+o,t.slice(o,o+g.after.length)===g.after);t=t.slice(0,o)+g.before+t.slice(o+g.after.length);}
add("reverse."+g.id+".before_stage",fullPin(t,g.before_stage));}
add("whole.reverse",t===base);
const decls=s=>[...s.matchAll(/^(private\s+)?theorem\s+([A-Za-z0-9_]+)/gm)].map(m=>{const end=s.indexOf(" := by",m.index);return{name:m[2],private:!!m[1],start:m.index,header:s.slice(m.index,end)};});
const old=decls(base),now=decls(source),byName=Object.fromEntries(now.map(d=>[d.name,d]));
add("declaration.counts",old.length===13&&now.length===15);add("declaration.new_names",same(now.filter(d=>!old.some(x=>x.name===d.name)).map(d=>d.name),["repair02_ten_quotient_one","repair02_even_first_cases"]));
for(const d of old)add("old_type."+d.name,byName[d.name]?.header===d.header&&byName[d.name]?.private===d.private);
const lines=(s,re)=>s.split("\n").filter(l=>re.test(l));
add("imports.unchanged",same(lines(source,/^import /),lines(base,/^import /))&&same(lines(source,/^import /),["import P196.NeutralNineCap.EightBulkLocalColumns"]));
add("options.unchanged",same(lines(source,/^set_option /),lines(base,/^set_option /))&&same(lines(source,/^set_option /),api.options));
add("prints.unchanged",same(lines(source,/^#print axioms /),lines(base,/^#print axioms /)));
const ns=source.match(/^namespace\s+(\S+)/m)?.[1],prints=lines(source,/^#print axioms /).map(x=>ns+"."+x.slice("#print axioms ".length));
add("public.counts",now.filter(d=>!d.private).length===5&&api.public_types.length===5&&prints.length===5);
add("public.endpoint_order",same(prints,packet.scope.endpoints));
add("namespace.unchanged",same(lines(source,/^(namespace|end) /),lines(base,/^(namespace|end) /)));
for(const r of api.original_declaration_preservation){
const oldPart=base.slice(r.baseline_span.start_utf16,r.baseline_span.end_utf16),newPart=source.slice(r.current_span.start_utf16,r.current_span.end_utf16);
add("preservation."+r.name+".old_full_pin",fullPin(oldPart.trimEnd(),r.baseline_full));add("preservation."+r.name+".new_full_pin",fullPin(newPart.trimEnd(),r.current_full));add("preservation."+r.name+".body_claim",(oldPart===newPart)===r.body_exact);add("preservation."+r.name+".header",fullPin(byName[r.name].header,r.header_pin)&&r.header_exact===true);
}
add("preservation.unchanged_complete_count",api.original_declaration_preservation.filter(x=>x.body_exact).length===7);
const byGit=Object.fromEntries(Object.values(files).map(f=>[f.pin.git_blob,f]));byGit[input.source.pin.git_blob]=input.source;
for(const field of ["public_types","declaration_headers","changed_source_regions","accepted_api_spans","core_Nat_spans"]){
 for(const s of api[field]){const f=byGit[s.source.git_blob];add("api."+field+"."+s.label+".source",!!f&&fullPin(f.text,s.source));add("api."+field+"."+s.label+".exact_range",!!f&&f.text.slice(s.start_utf16,s.end_utf16)===s.text);add("api."+field+"."+s.label+".text_pin",fullPin(s.text,s.text_pin));}
}
add("api.accepted_counts",api.accepted_api_spans.length===15&&api.core_Nat_spans.length===4&&api.changed_source_regions.length===17&&api.declaration_headers.length===15);
const errors=[...input.diagnostic.text.matchAll(/\.lean:(\d+):(\d+): error: ([^\n]+)/g)].map(m=>({line:Number(m[1]),column:Number(m[2]),diagnostic:m[3]}));
add("diagnostic.error_count",errors.length===21);add("diagnostic.locations",new Set(errors.map(e=>e.line+":"+e.column)).size===13);
const diag=input.diagnosis.json;for(let i=0;i<errors.length;i++){const e=errors[i],d=diag.errors[i];add("diagnostic.mapping."+i,e.line===d.line&&e.column===d.column&&e.diagnostic===d.diagnostic&&d.repair_groups.every(id=>inv.groups.some(g=>g.id===id)));add("diagnostic.line_exists."+i,base.split("\n")[e.line-1]!==undefined);}
add("diagnostic.terminal_failed",diag.failure.diagnostic.exit_code===1&&diag.failure.diagnostic.wall_timeout===false&&diag.failure.new_mathematical_acceptance===0);
add("diagnostic.source_binding",same(diag.baseline_source,packet.baseline_source)&&same(diag.repaired_source,input.source.pin)&&same(diag.original_diagnostic,input.diagnostic.pin));
add("source.no_forbidden_proofs",!/(?:^|\s)(?:sorry|admit|native_decide|by_contra|axiom|unsafe)\b/m.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
add("source.no_doc_then_moduledoc",!/\/--[\s\S]*?-\s*\/\s*\/-!/g.test(source));
const sourceEnd=base.indexOf("private theorem fixed_odd_high_zero");add("all_initial_import_macros_options_exact",source.slice(0,sourceEnd)===base.slice(0,sourceEnd));
return{checks,stages,old_headers:old,current_headers:now,errors};
});
const verifyDependencies = (function(dep,original,api,packet,files,pin){
const checks=[],add=(id,pass,detail={})=>checks.push({id,pass,detail}),canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v,same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const records=dep.records,names=Object.keys(records),module=packet.module;
add("dependencies.count",names.length===100&&dep.count===100&&packet.scope.original622_project_records===100);
add("dependencies.original_authority",dep.actual622_map.git_blob==="15acb7d1388025ec7c8ab92f17d066e2d38bf37c"&&dep.actual622_map.sha256==="5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0"&&dep.actual622_receipt.sha256==="ab3298da8211f9d563bfd006e77a0a1861a2bb323e437c41bac04eda1cfd79a3"&&original.count===102);
for(const name of names){const r=records[name];add("record."+name+".whole_original_equal",same(r,original.records[name]));add("record."+name+".source_object",typeof r.source_sha256==="string"&&typeof r.object_sha256==="string"&&!!r.provenance&&Array.isArray(r.imports));add("record."+name+".imports_present",r.imports.filter(x=>x.startsWith("P196.")).every(x=>!!records[x]));}
const seen=new Set(),pending=[...api.imports];while(pending.length){const x=pending.pop();if(seen.has(x))continue;seen.add(x);if(!records[x]){add("closure.missing."+x,false);continue;}pending.push(...records[x].imports.filter(x=>x.startsWith("P196.")));}
add("closure.exact_100",seen.size===100&&names.every(n=>seen.has(n)));
const order=dep.per_target[module].topological_order,pos=Object.fromEntries(order.map((n,i)=>[n,i]));
add("closure.one_target",Object.keys(dep.per_target).length===1&&dep.per_target[module].count===100);
add("closure.names_exact",same([...dep.per_target[module].names].sort(),[...names].sort()));add("closure.order_exact_set",new Set(order).size===100&&same([...order].sort(),[...names].sort()));
for(const n of order)add("topology."+n,records[n].imports.filter(x=>x.startsWith("P196.")).every(x=>pos[x]<pos[n]));
const refs=[["P196.NeutralNineCap.EightBulkLocalColumns","references/LocalColumns.lean"],["P196.NeutralNineCap.EightBulkRotation","references/Rotation.lean"],["P196.NeutralNineCap.EightBulkPrefixReturn","references/PrefixReturn.lean"]];
for(const[name,path]of refs)add("accepted_API_body."+name,pin(files[path].text).sha256===records[name].source_sha256,{source:files[path].pin});
add("closure.no_pending_imports",packet.scope.pending_imports.length===0&&api.pending_project_imports.length===0&&packet.scope.same_cohort_edges.length===0);
add("closure.no_new_context",packet.scope.new_context_created===false&&packet.scope.new_mathematical_acceptance===0);
return checks;
});
const verifyFullLibrary = (function(m,pages,payloads,pin){
const checks=[],add=(id,pass,detail={})=>checks.push({id,pass,detail}),same=(a,b)=>a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;let bytes=0,fragments=0;
for(const f of m.payloads){
const parts=[...f.segments].sort((a,b)=>a.part-b.part);let text="";
add("library."+f.path+".parts",parts.length===parts[0].total);
for(let i=0;i<parts.length;i++){
const s=parts[i],b=pages[s.page_id]?.content?.blocks?.find(x=>x.id===s.block_id),match=b?.markdown?.match(/^```(?:json)?\n([\s\S]*?)\n```\s*$/);let obj=null;try{if(match)obj=JSON.parse(match[1]);}catch{}
add("library."+f.path+"."+i+".block",!!b&&b.hash===s.block_hash&&!!obj);if(!obj)continue;
add("library."+f.path+"."+i+".identity",obj.path===f.path&&same(obj.pin,f.pin)&&obj.part===i&&obj.total===parts.length);
add("library."+f.path+"."+i+".range",s.start_utf16===text.length&&obj.start_utf16===s.start_utf16&&obj.end_utf16===s.end_utf16&&s.end_utf16-s.start_utf16===obj.text.length);
add("library."+f.path+"."+i+".segment",same(pin(obj.text),s.segment_pin));text+=obj.text;fragments++;
}
add("library."+f.path+".full_pin",same(pin(text),f.pin));add("library."+f.path+".Git_full_body",payloads[f.path]?.text===text);
bytes+=pin(text).bytes;
}
add("library.total_counts",m.payloads.length===24&&m.payload_count===24&&bytes===838364&&m.total_utf8_bytes===bytes&&fragments===57&&m.fragment_count===57);
add("library.page_set",[...new Set(m.payloads.flatMap(f=>f.segments.map(s=>s.page_id)))].length===4);
return{checks,stats:{files:m.payloads.length,bytes,fragments,pages:4}};
});
