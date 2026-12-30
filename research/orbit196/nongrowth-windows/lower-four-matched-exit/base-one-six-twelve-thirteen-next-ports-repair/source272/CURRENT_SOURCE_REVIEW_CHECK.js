function current272RepairReview(i,H){
 const checks=[],eq=(label,a,b)=>checks.push({label,pass:JSON.stringify(a)===JSON.stringify(b)}),ok=(label,x)=>checks.push({label,pass:!!x});
 const old=i.original.raw,cur=i.current.raw,d=i.delta.doc;
 eq("Original whole fingerprint",H.fingerprint(old),d.baseline);
 eq("Current whole fingerprint",H.fingerprint(cur),d.current);
 eq("Unchanged full audit fingerprint",H.fingerprint(i.audit.raw),d.unchanged_audit);
 eq("Exactly five inverse groups",d.edit_groups.length,5);
 let f=old;for(const e of d.edit_groups){eq("Unique forward span "+e.label,f.split(e.before).length-1,1);f=f.replace(e.before,e.after);}eq("Whole forward reconstruction",f,cur);
 let b=cur;for(const e of [...d.edit_groups].reverse()){eq("Unique inverse span "+e.label,b.split(e.after).length-1,1);b=b.replace(e.after,e.before);}eq("Whole inverse reconstruction",b,old);
 eq("Exact byte delta",H.fingerprint(cur).bytes-H.fingerprint(old).bytes,1386);
 const declarations=s=>{const m=[...s.matchAll(/^(?:private )?(?:theorem|def|lemma|abbrev)\s+([A-Za-z0-9_]+)/gm)];return m.map((x,j)=>{const raw=s.slice(x.index,m[j+1]?.index??s.length),cut=raw.indexOf(":=");if(cut<0)throw Error("Missing body "+x[1]);return{name:x[1],raw,header:raw.slice(0,cut),private:x[0].startsWith("private ")};});};
 const a=declarations(old),z=declarations(cur),zm=Object.fromEntries(z.map(x=>[x.name,x]));
 const added=["repair_digit_cases","repair_bit_cases","repair_nine_fourteen_cases","repair_twelve_fourteen_cases"],changed=["twelve_q_support","thirteen_q_support","twelve_rows","thirteen_rows"];
 eq("Original declaration count",a.length,25);eq("Current declaration count",z.length,29);
 eq("Exactly four new suppliers",z.filter(x=>!a.some(y=>y.name===x.name)).map(x=>x.name),added);
 eq("Original declaration order",z.filter(x=>!added.includes(x.name)).map(x=>x.name),a.map(x=>x.name));
 for(const x of a){eq("Original exact header "+x.name,x.header,zm[x.name].header);if(!changed.includes(x.name))eq("Unchanged complete declaration "+x.name,x.raw,zm[x.name].raw);}
 for(const n of [...added,...changed])ok("Private scope "+n,zm[n].private);
 const lines=(s,r)=>s.split("\n").filter(x=>r.test(x));
 for(const [label,re] of [["imports",/^import /],["namespace",/^namespace |^end /],["opens",/^open /],["options",/^set_option /],["source queries",/^#check |^#print axioms /]])eq("Unchanged "+label,lines(old,re),lines(cur,re));
 eq("Sole accepted264 parent import",lines(cur,/^import /),["import OneEightLow111BaseOneFifteenNextPortsCore"]);
 eq("Source query count",lines(cur,/^#check |^#print axioms /).length,2);eq("Full audit query count",lines(i.audit.raw,/^#check |^#print axioms /).length,2);
 ok("Full audit uses all22 existing arguments",i.audit.raw.includes("exact same_selected_base_one_six_twelve_thirteen_next_ports\n    P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall atExit"));
 const pn="same_selected_base_one_six_twelve_thirteen_next_ports",header=zm[pn].header;
 const binderNames=s=>{const body=s.slice(s.indexOf("theorem "+pn)+("theorem "+pn).length);let dep=0,start=-1,names=[];for(let j=0;j<body.length;j++){const c=body[j];if(dep===0&&c===":")break;if("({[".includes(c)){if(dep===0)start=j;dep++;}else if(")}]".includes(c)){dep--;if(dep===0){const g=body.slice(start+1,j),colon=g.indexOf(":");if(colon<0)throw Error("Binder colon");names.push(...g.slice(0,colon).trim().split(/\s+/));}}}return names;};
 eq("Original22 public binder names",binderNames(header),["P","U","W","L","finish","hP","hU","hT","hR","hQ","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","hcQ","hcB","hcC","hsmall","atExit"]);
 for(const [n,bind,count] of [
 ["repair_digit_cases","(q : Nat) (_bound : q≤18)",19],
 ["repair_bit_cases","(a : Nat) (_bound : a≤1)",2],
 ["repair_nine_fourteen_cases","(u : Nat) (_lower : 9≤u) (_upper : u≤14)",6],
 ["repair_twelve_fourteen_cases","(u : Nat) (_lower : 12≤u) (_upper : u≤14)",3]]){
 ok("Nat-only exact supplier input "+n,zm[n].header.includes(bind));
 eq("Exact finite disjunct count "+n,(zm[n].header.match(/\b(?:q|a|u)=\d+/g)||[]).length,count);
 ok("Isolated linear supplier proof "+n,/:= by omega\s*$/.test(zm[n].raw));
 }
 for(const n of ["twelve_q_support","thirteen_q_support"]){const s=zm[n].raw;ok("Exact bounded q supplier "+n,s.includes("rcases repair_digit_cases q _qBound"));ok("Exact e-bit supplier "+n,s.includes("all_goals rcases repair_bit_cases e _eBit with rfl | rfl"));ok("Numeralize and eliminate v row before omega "+n,s.includes("simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at _row\n    cases _row\n    omega"));}
 ok("Twelve uses exact old bounds",zm.twelve_rows.raw.includes("repair_nine_fourteen_cases u _uLower _uUpper"));
 ok("Thirteen consumes actual retained range pair",zm.thirteen_rows.raw.includes("repair_twelve_fourteen_cases u range.1 range.2"));
 ok("Retained scalar range is12..14",zm.low010_high101_scalar.header.includes("(12≤u ∧ u≤14)"));
 for(const [n,p] of [["twelve_rows","_"],["thirteen_rows",""]]){const s=zm[n].raw;for(const x of ["a","b","c"])ok("Explicit reflected bit "+n+"/"+x,s.includes("repair_bit_cases "+x+" "+p+x+"Bit with rfl | rfl"));ok("Ordered t/r/q elimination "+n,s.indexOf("cases "+p+"tRow")<s.indexOf("cases "+p+"rRow")&&s.indexOf("cases "+p+"rRow")<s.indexOf("cases "+p+"qRow"));ok("Only closed final omega after q substitution "+n,new RegExp("cases "+p+"qRow\\n\\s+omega").test(s));}
 const special=s=>s.slice(s.indexOf("  have scalar :="),s.indexOf("  · ",s.indexOf("    exact Or.inl")));
 eq("Thirteen special-nine proof retained",special(d.edit_groups[4].before),special(d.edit_groups[4].after));
 eq("No added escape or option",d.edit_groups.some(e=>/\bsorry\b|\badmit\b|\baxiom\b|native_decide|set_option/.test(e.after)),false);
 eq("Complete exact OOM raw log",i.failure.raw,"INTERNAL PANIC: out of memory\n");eq("OOM raw byte length",H.fingerprint(i.failure.raw).bytes,30);eq("OOM log exact Git",H.fingerprint(i.failure.raw).git_blob_sha1,"cb85efa92d272a43e2093a97fc1e6bcaaac62c7c");
 ok("No declaration localization claimed",d.qualification.includes("does not attribute")&&d.qualification.includes("no declaration marker"));
 return{schema:"p196-source272repair01-independent-focused-comparisons-v1",comparison_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,old_headers:a.length,unchanged_complete_declarations:a.length-changed.length,new_private_helpers:added.length,changed_private_bodies:changed.length,public_inputs:22,source_queries:2,audit_queries:2,native_execution:0};
}
function current272ClosedCases(){
 const cells=[],div=(a,b)=>Math.floor(a/b),supports={12:[1,2,3,6,7,8,10,11,12,15,16,17],13:[0,1,2,5,6,7,9,10,11,14,15,16]};
 for(const inlet of [12,13])for(let q=0;q<=18;q++)for(let e=0;e<=1;e++){const v=(q+1)%10+(inlet+div(q+e,10))%10,antecedent=[0,1,4].includes(v%5),conclusion=supports[inlet].includes(q);cells.push({proof:inlet+"_q_support",q,e,v,antecedent,conclusion,pass:!antecedent||conclusion});}
 for(let u=9;u<=14;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
 const t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10,q=r%10+(r+c)%10,antecedent=div(u+a,10)===1&&div(t+b,10)===0&&div(r+c,10)===0&&supports[12].includes(q);
 const one=u===10&&t===a&&r===1+2*a+b&&q===2+4*a+2*b+c&&[2,3,6,7,8].includes(q),two=u===11&&t===2+a&&r===5+2*a+b&&q===10+4*a+2*b+c&&[10,11,12,15,16,17].includes(q),conclusion=div(u,10)===1&&div(t+1,10)===0&&div(r,10)===0&&(one||two);
 cells.push({proof:"twelve_rows",u,a,b,c,t,r,q,antecedent,conclusion,pass:!antecedent||conclusion});}
 for(let u=12;u<=14;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
 const t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10,q=r%10+(r+c)%10,antecedent=div(u+a,10)===1&&div(t+b,10)===0&&div(r+c,10)===1&&supports[13].includes(q);
 const one=u===12&&t===4+a&&r===9+2*a+b&&[0,1,2,5,9].includes(q),two=u===13&&t===6+a&&r===13+2*a+b&&[6,7,9,10,11].includes(q),three=u===14&&((a===0&&t===8&&r===17+b&&[14,15,16].includes(q))||(a===1&&b===0&&c===1&&t===9&&r===9&&q===9)),conclusion=one||two||three;
 cells.push({proof:"thirteen_rows_range_only",u,a,b,c,t,r,q,antecedent,conclusion,pass:!antecedent||conclusion});}
 return{schema:"p196-source272repair01-independent-current-closed-substitutions-v1",qualification:"Independent DATA evaluation of the four changed finite substitutions only. The retained scalar theorem and public proof are reused, not reexecuted; necessary local implications are not actual trajectories or native acceptance.",total:cells.length,applicable:cells.filter(x=>x.antecedent).length,failed:cells.filter(x=>!x.pass),groups:Object.fromEntries([...new Set(cells.map(x=>x.proof))].map(k=>[k,{total:cells.filter(x=>x.proof===k).length,applicable:cells.filter(x=>x.proof===k&&x.antecedent).length}])),cells,native_execution:0};
}
