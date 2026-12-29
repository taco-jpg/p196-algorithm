(function(input,F){
 const checks=[], check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail?{detail}:{})});
 const old=input.old_audit,now=input.new_audit,d=input.delta,count=(s,x)=>s.split(x).length-1;
 check("closed audit exact binding",F.canon(F.fingerprint(old))===F.canon(d.old_audit));
 check("current audit exact binding",F.canon(F.fingerprint(now))===F.canon(d.current_audit));
 check("one old replacement site",count(old,d.before)===1);
 check("one current replacement site",count(now,d.after)===1);
 check("whole inverse",now.replace(d.after,d.before)===old);
 check("whole forward",old.replace(d.before,d.after)===now);
 check("exact44byte increase",F.fingerprint(now).bytes-F.fingerprint(old).bytes===44);
 function decls(s){const starts=[...s.matchAll(/^theorem\s+([^\s(]+)/gm)];return starts.map((x,i)=>{const end=i+1<starts.length?starts[i+1].index:s.indexOf("\nend P196.Research.HeadTenTransientReflectedCarriesLiteral",x.index),text=s.slice(x.index,end),cut=text.lastIndexOf(":= by");if(end<0||cut<0)throw Error("Declaration boundary");return{name:x[1],header:text.slice(0,cut),text};});}
 const a=decls(old),b=decls(now);
 check("five declarations retained",a.length===5&&b.length===5&&a.map(x=>x.name).join("|")===b.map(x=>x.name).join("|"));
 for(let i=0;i<5;i++)check("literal header "+a[i].name,a[i].header===b[i].header,{binding:F.fingerprint(a[i].header)});
 check("other four declarations unchanged",a.slice(0,4).every((x,i)=>x.text===b[i].text));

 const oldApp=d.before.replace(/^\s*by\s+exact\s+/,"").replace(/\s+/g," ").trim();
 const newApp=d.after.match(/have checkedResult :=([\s\S]+)\n  exact checkedResult$/)?.[1]?.replace(/\s+/g," ").trim();
 check("provider and all arguments retained",oldApp===newApp,{application:oldApp});
 check("fresh inferred local name",!/\bcheckedResult\b/.test(old));
 check("imports options namespace prefix unchanged",old.slice(0,old.indexOf("theorem "))===now.slice(0,now.indexOf("theorem ")));
 const commands=s=>s.split("\n").filter(x=>/^#check |^#print axioms /.test(x)),oq=commands(old),nq=commands(now);
 check("all20 commands and order",oq.length===20&&F.canon(oq)===F.canon(nq));
 check("ten checks and ten axiom reports",nq.filter(x=>x.startsWith("#check ")).length===10&&nq.filter(x=>x.startsWith("#print axioms ")).length===10);
 const boundary="\nend P196.Research.HeadTenTransientReflectedCarriesLiteral";
 check("namespace and query suffix unchanged",old.slice(old.indexOf(boundary))===now.slice(now.indexOf(boundary)));
 check("compiled source unchanged",F.fingerprint(input.source).sha256==="6ab1db9d0513a4ab31ae350d517694d09ab1140f547b33fc7abd840b7b222f58");
 const r=JSON.parse(input.closed_report);
 check("actual failed history preserved",r.status==="FAILED"&&r.stages[0].returncode===-9&&r.current_charge_seconds==="463.825113432");
 check("lower bound and unknown remainder retained",r.all_column50_known_lower_bound_seconds==="2848.3006073149926"&&r.all_column50_seconds===null&&r.unknown_remainders[0].session===70705&&r.unknown_remainders[0].status==="UNQUANTIFIED");
 return {schema:197,status:checks.every(x=>x.pass)?"PASS_CURRENT_INDEPENDENT_AUDIT_DELTA":"FAIL",checks,count:checks.length,failed:checks.filter(x=>!x.pass).map(x=>x.name),new_native:0,author14_reruns:0,performance_measured:false,termination_cause:"UNESTABLISHED"};
})