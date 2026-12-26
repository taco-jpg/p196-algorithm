function checkRepair(i,parse,pin){
const b=parse(i.before),a=parse(i.after),out=[];
const add=(name,pass)=>out.push({name,pass:!!pass});
add("one exact forward replacement",i.before.split(i.delta.before).length===2&&i.before.replace(i.delta.before,i.delta.after)===i.after);
add("complete inverse",i.after.split(i.delta.after).length===2&&i.after.replace(i.delta.after,i.delta.before)===i.before);
add("exact two-byte increase",pin(i.after).bytes===pin(i.before).bytes+2);
add("all 37 headers unchanged",a.length===37&&b.every((d,j)=>d.header===a[j].header));
add("35 private bodies unchanged",b.filter(d=>d.private).length===35&&b.every((d,j)=>!d.private||d.body===a[j].body));
add("first public proof unchanged",b.find(d=>d.name===i.names[0]).raw===a.find(d=>d.name===i.names[0]).raw);
add("second public proof exact selected substitution",b.find(d=>d.name===i.names[1]).raw.replace(i.delta.before,i.delta.after)===a.find(d=>d.name===i.names[1]).raw);
add("full audit unchanged",i.audit===i.old_audit);
for(const n of i.names){const f=i.api.module+"."+n,t=a.find(d=>d.name===n).header.slice(("theorem "+n).length);add("raw full type "+n,t===i.api.raw_public_types[f]&&t===i.api.raw_expanded_types[f]);}
add("both current origins",i.api.source.commit===i.pair&&i.api.audit.commit===i.pair);
return {checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out};}
