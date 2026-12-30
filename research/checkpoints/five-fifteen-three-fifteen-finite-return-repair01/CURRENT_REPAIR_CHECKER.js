function review286Repair(I,fingerprint,R){
const checks=[];function check(name,ok,details){checks.push({name,pass:!!ok,...(details===undefined?{}:{details})});}
const p=I.previous.body,c=I.current.body,a=I.audit.body,l=I.failure.body,d=JSON.parse(I.delta.body);
const count=(s,re)=>(s.match(re)||[]).length;
for(const k of ["current","previous","delta","audit","failure"])check(k+" complete byte fingerprint",JSON.stringify(fingerprint(I[k].body))===JSON.stringify(I[k].pin));
for(const [k,key]of[["previous","original"],["current","repaired"],["audit","unchanged_full_audit"]])check("delta "+key+" joins exact body",JSON.stringify(d[key])===JSON.stringify(I[k].pin));
check("delta complete actual log joins",JSON.stringify(d.actual_failure.complete_log)===JSON.stringify(I.failure.pin));
check("exact original run and head",d.actual_failure.run===52827415864&&d.actual_failure.job===163528211074&&d.actual_failure.head==="aba556bf7abd3fc5727a4afaedf5aff662e87361");
check("original local name occurs 13 times",count(p,/\bmatches\b/g)===13);
check("new local name originally absent",count(p,/\bmatchedCase\b/g)===0);
check("current original local name absent",count(c,/\bmatches\b/g)===0);
check("new local name occurs 13 times",count(c,/\bmatchedCase\b/g)===13);
check("old private binder unique",count(p,/\(bit : d≤1\)/g)===1);
check("new private binder unique",count(c,/\(_bit : d≤1\)/g)===1);
check("whole forward exact",p.replace("(bit : d≤1)","(_bit : d≤1)").replace(/\bmatches\b/g,"matchedCase")===c);
check("whole inverse exact",c.replace("(_bit : d≤1)","(bit : d≤1)").replace(/\bmatchedCase\b/g,"matches")===p);
check("byte difference 53",I.current.pin.bytes-I.previous.pin.bytes===53);
function chunks(s){const ms=[...s.matchAll(/^(?:private )?(?:theorem|def)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];return ms.map((m,i)=>({name:m[1],text:s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)}));}
const ps=chunks(p),cs=chunks(c);
check("declaration inventory exact",JSON.stringify(ps.map(x=>x.name))===JSON.stringify(cs.map(x=>x.name)),ps.map(x=>x.name));
const changed=ps.filter((x,i)=>x.text!==cs[i].text).map(x=>x.name);
check("only two declaration spans changed",JSON.stringify(changed)===JSON.stringify(["selected_base_not_head","three_six_nine_one_step"]),changed);
const get=(xs,n)=>xs.find(x=>x.name===n).text;
const oldBit=get(ps,"selected_base_not_head"),newBit=get(cs,"selected_base_not_head");
check("unused binder rename is exact complete declaration",oldBit.replace("(bit : d≤1)","(_bit : d≤1)")===newBit);
check("unused binder is absent from old proof body",!/\bbit\b/.test(oldBit.split(":= by")[1]));
const oldStep=get(ps,"three_six_nine_one_step"),newStep=get(cs,"three_six_nine_one_step");
check("local alpha rename is exact complete declaration",oldStep.replace(/\bmatches\b/g,"matchedCase")===newStep);
check("changed step header exact",oldStep.split(":= by")[0]===newStep.split(":= by")[0]);
check("three independent local bindings retained",count(oldStep,/have matches\s*:/g)===3&&count(newStep,/have matchedCase\s*:/g)===3);
check("all other complete declaration spans exact",ps.every((x,i)=>changed.includes(x.name)||x.text===cs[i].text));
const name="same_selected_five_fifteen_three_fifteen_finite_return";
check("whole public theorem span unchanged",get(ps,name)===get(cs,name));
const pub=R.declaration(c,name),lit=R.declaration(a,"literal_"+name);
check("original 22 caller arguments retained",pub.groups.length===22);
check("complete literal has 22 caller arguments",lit.groups.length===22);
check("public argument/result text exact to original",JSON.stringify({g:pub.groups,r:pub.result})===JSON.stringify((()=>{let q=R.declaration(p,name);return{g:q.groups,r:q.result};})()));
for(const [label,re]of[["imports",/^import .*$/gm],["namespace and open declarations",/^(?:namespace|open|end) .*$/gm],["options",/^set_option .*$/gm],["queries",/^#(?:check|print).*$/gm]])check(label+" unchanged",JSON.stringify(p.match(re))===JSON.stringify(c.match(re)));
check("source query count 2",count(c,/^#(?:check|print).*$/gm)===2);
check("audit query count 2",count(a,/^#(?:check|print).*$/gm)===2);
check("no linter or safety configuration added",!/set_option\s+(?:linter|debug\.skipKernelTC)/.test(c));
const errors=l.split("\n").filter(x=>/\.lean:\d+:\d+: error:/.test(x));
check("complete log has four reported error records",errors.length===4,errors);
check("complete log exact error locations",JSON.stringify(errors.map(x=>x.match(/\.lean:(\d+):(\d+): error:/).slice(1).join(":")))===JSON.stringify(["101:5","354:9","354:4","250:43"]));
check("actual unused binder diagnostic bound",l.includes("unused variable \`bit\`")&&p.split("\n")[100].includes("(bit : d≤1)"));
check("actual reserved-name diagnostic bound",l.includes("unexpected token 'matches'")&&p.split("\n")[353].includes("have matches :"));
check("error-recovery sorryAx retained as failure",l.includes("sorryAx")&&!/^\s*(?:axiom|sorry|admit)\b/m.test(c));
return checks;
}