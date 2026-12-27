function verifySplit(input,H) {
const {oldPartition,oldContext,data,partition,context,delta,api}=input;
const checks=[], add=(name,pass)=>checks.push({name,pass:!!pass});
const pinEqual=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
for(const [name,s] of Object.entries({oldPartition,oldContext,data,partition,context}))add("whole "+name,pinEqual(H.pin(s.text),s.pin));
add("partition inverse",partition.text.slice(delta.partition_import_insertion.after.length)===oldPartition.text.replace(delta.moved_definitions.text,""));
add("context inverse",delta.context_import_replacement.before+context.text.slice(delta.context_import_replacement.after.length)===oldContext.text);
const sources={[data.pin.git_blob]:data,[partition.pin.git_blob]:partition,[context.pin.git_blob]:context};
for(const d of api.own){const s=sources[d.source.git_blob], b=H.utf8(s.text).slice(d.start_byte,d.end_byte), f=H.utf8(d.full);add("span "+d.qualified_name,b.length===f.length&&b.every((x,i)=>x===f[i]));add("assembly "+d.qualified_name,d.type+d.separator+d.body===d.full);for(const k of ["type","body","full"])add(k+" pin "+d.qualified_name,pinEqual(H.pin(d[k]),d[k+"_pin"]));}
return checks;
}
