return function check(input,H){
 const checks=[]; const add=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const k of ["before","after","audit","types","log"])add("whole "+k+" fingerprint",eq(H.fingerprint(input[k]),input.pins[k]));
 add("unique original span",input.before.split(input.edit.before).length===2);
 add("unique successor span",input.after.split(input.edit.after).length===2);
 add("whole forward",input.before.replace(input.edit.before,input.edit.after)===input.after);
 add("whole inverse",input.after.replace(input.edit.after,input.edit.before)===input.before);
 function decls(raw){const m=[...raw.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)];return m.map((x,i)=>{const end=m[i+1]?.index??raw.indexOf("\nend ",x.index);const body=raw.slice(x.index,end<0?raw.length:end);return{name:x[3],private:!!x[1],kind:x[2],body,header:body.slice(0,body.indexOf(":="))};});}
 const a=decls(input.before), b=decls(input.after);
 add("exact complete declaration inventory",eq(a.map(x=>[x.name,x.private,x.kind]),b.map(x=>[x.name,x.private,x.kind])));
 for(let i=0;i<a.length;i++){add("complete header unchanged: "+a[i].name,a[i].header===b[i].header);if(a[i].name!=="flat_even_prefix_carries")add("whole unaffected declaration unchanged: "+a[i].name,a[i].body===b[i].body);}
 const opts=raw=>raw.split("\n").filter(x=>/^(import |open |namespace |set_option )/.test(x));
 add("all imports, namespace and options unchanged",eq(opts(input.before),opts(input.after)));
 const queries=raw=>raw.split("\n").filter(x=>/^#(check|print axioms) /.test(x));
 add("eight current source queries unchanged",queries(input.before).length===8&&eq(queries(input.before),queries(input.after)));
 add("eight full-audit queries retained",queries(input.audit).length===8);
 const T=JSON.parse(input.types);
 add("complete original arities 9/10/7/0",eq(T.interfaces.map(x=>x.arity),[9,10,7,0]));
 for(const spec of T.interfaces)add("complete old type header remains current: "+spec.name,b.find(x=>x.name===spec.name)?.header===spec.header);
 add("one complete measured compiler diagnostic",[...input.log.matchAll(/: error:/g)].length===1);
 add("measured row still contains additive zero",input.log.includes("row : carry q (i + 1) = (q i + 0) / 10"));
 add("original already had Nat.add_zero",input.edit.before.includes("Nat.add_zero"));
 add("new explicit definitional normalization",input.edit.after.includes("change carry q (i+1)=q i/10 at row"));
 add("new exact transitive equality proof",input.edit.after.includes("exact row.trans quotient"));
 add("no bypass or changed resource option",!/\b(sorry|admit|axiom|unsafe|native_decide|set_option)\b/.test(input.edit.after));
 return {schema:"p196.focused-proof-repair-author-checks.v1",author:"/root/cap_continuation",reviewer:null,checks,current_comparisons:checks.length,passed:checks.every(x=>x.pass),inventory:{declarations:a.length,unaffected_whole:a.length-1,public:4,arities:[9,10,7,0],source_queries:8,audit_queries:8},targets:{source:input.pins.after,full_audit:input.pins.audit},status:"SOURCE_ONLY_NATIVE_PENDING"};
};