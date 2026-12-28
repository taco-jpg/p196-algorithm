(function verifyClosure(F,N,D,W,Refs,A,H,G){
const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
const ck=(name,pass,detail={})=>checks.push({name,pass:!!pass,detail});
const textBy={};for(const f of [...Object.values(F),...Object.values(Refs),N.descriptor,N.inputcontract,N.proofplan,N.staticfile,D.driver,D.assembler,W.outer,W.workflow])if(f&&f.pin&&typeof f.text==="string")textBy[f.pin.git_blob]=f.text;
for(const item of A.api.full_function_sources){
const text=textBy[item.source.git_blob];ck("api.source."+item.role,typeof text==="string"&&eq(G.textPin(text),item.source));
for(const d of item.declarations){
const prefix="api."+item.role+"."+d.name;
ck(prefix+".range",d.start_utf16>=0&&d.header_end_utf16===d.start_utf16+d.header.length&&d.header_end_utf16<=d.end_utf16&&d.end_utf16<=text.length);
ck(prefix+".header",text.slice(d.start_utf16,d.header_end_utf16)===d.header&&eq(G.textPin(d.header),d.header_pin));
ck(prefix+".definition",text.slice(d.start_utf16,d.end_utf16)===d.definition&&eq(G.textPin(d.definition),d.definition_pin));
}}
for(const [kind,inv] of Object.entries(A.inverse).filter(([k])=>["driver","workflow","assembler"].includes(k))){
const before=textBy[inv.before.git_blob],after=textBy[inv.after.git_blob];
ck("inverse."+kind+".pins",eq(G.textPin(before),inv.before)&&eq(G.textPin(after),inv.after));
let fw=before,rv=after,lastOld=0,lastNew=0;
for(let i=0;i<inv.groups.length;i++){const q=inv.groups[i];
ck("inverse."+kind+".region."+i,q.old_start_utf16>=lastOld&&q.new_start_utf16>=lastNew&&before.slice(q.old_start_utf16,q.old_end_utf16)===q.old_text&&after.slice(q.new_start_utf16,q.new_end_utf16)===q.new_text);
lastOld=q.old_end_utf16;lastNew=q.new_end_utf16;}
for(const q of [...inv.groups].reverse()){fw=fw.slice(0,q.old_start_utf16)+q.new_text+fw.slice(q.old_end_utf16);rv=rv.slice(0,q.new_start_utf16)+q.old_text+rv.slice(q.new_end_utf16);}
ck("inverse."+kind+".forward",fw===after);ck("inverse."+kind+".reverse",rv===before);
}
for(const [kind,inv] of Object.entries(A.inverse.json)){
const oldText=textBy[inv.before.git_blob],newText=textBy[inv.after.git_blob],old=JSON.parse(oldText),cur=JSON.parse(newText);
let fw={...old},rv={...cur};
for(const q of inv.changes){
ck("json."+kind+"."+q.key+".before",Object.hasOwn(old,q.key)===q.before_exists&&(!q.before_exists||eq(old[q.key],q.before)));
ck("json."+kind+"."+q.key+".after",Object.hasOwn(cur,q.key)===q.after_exists&&(!q.after_exists||eq(cur[q.key],q.after)));
if(q.after_exists)fw[q.key]=q.after;else delete fw[q.key];if(q.before_exists)rv[q.key]=q.before;else delete rv[q.key];}
const ordered=(o,keys)=>JSON.stringify(Object.fromEntries(keys.map(k=>[k,o[k]])),null,2)+"\n";
ck("json."+kind+".forward",ordered(fw,inv.after_key_order)===newText);ck("json."+kind+".reverse",ordered(rv,inv.before_key_order)===oldText);
}
ck("api.header.one_line_obj",A.api.full_function_sources.find(x=>x.role==="unchanged_base_5ed8f93d").declarations.find(x=>x.name==="obj").header==="def obj(h):");
ck("scope.exact_counts",W.paths.length===124&&N.bundle.length===21&&N.proofplan.value.evidence.length===486&&N.proofplan.value.support_files.length===28);
return {schema:"e8-postseven-late-complete-inverse-api-verification-v1",status:checks.every(x=>x.pass)?"PASS_STATIC_ONLY":"BLOCKED",checks,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass)};
})