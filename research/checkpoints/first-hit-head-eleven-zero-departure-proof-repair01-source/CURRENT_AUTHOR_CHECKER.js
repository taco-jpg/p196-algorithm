return function check(input,H) {
 const checks=[];
 const check=(name,pass)=>checks.push({name,pass:!!pass});
 const fingerprint=raw=>H.fingerprint(raw);
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 check("baseline whole source fingerprint",same(fingerprint(input.before),input.expected.before));
 check("current whole source fingerprint",same(fingerprint(input.after),input.expected.after));
 check("unchanged whole full-audit fingerprint",same(fingerprint(input.audit),input.expected.audit));
 check("retained complete type-input fingerprint",same(fingerprint(input.types),input.expected.types));
 check("complete actual compiler-log fingerprint",same(fingerprint(input.log),input.expected.log));
 let forward=input.before;
 for(const e of input.edits){check("unique forward span: "+e.name,forward.split(e.before).length===2);forward=forward.replace(e.before,e.after);}
 check("whole forward reconstruction",forward===input.after);
 let reverse=input.after;
 for(const e of [...input.edits].reverse()){check("unique inverse span: "+e.name,reverse.split(e.after).length===2);reverse=reverse.replace(e.after,e.before);}
 check("whole inverse reconstruction",reverse===input.before);
 function declarations(raw){
  const matches=[...raw.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)];
  return matches.map((m,i)=>{
   const next=matches[i+1]?.index??raw.indexOf("\nend ",m.index);
   const body=raw.slice(m.index,next<0?raw.length:next);
   return {name:m[3],kind:m[2],private:!!m[1],raw:body,header:body.slice(0,body.indexOf(":="))};
  });
 }
 const old=declarations(input.before), now=declarations(input.after);
 check("exact 19 declaration inventory",old.length===19&&same(old.map(x=>[x.name,x.kind,x.private]),now.map(x=>[x.name,x.kind,x.private])));
 for(let i=0;i<old.length;i++){
  check("complete header unchanged: "+old[i].name,old[i].header===now[i].header);
  if(!["zero_run_word_getD","terminal_scalar"].includes(old[i].name))check("whole unaffected declaration unchanged: "+old[i].name,old[i].raw===now[i].raw);
 }
 const options=raw=>raw.split("\n").filter(x=>/^(import |open |set_option |namespace )/.test(x));
 check("imports, namespaces and all resource/diagnostic options unchanged",same(options(input.before),options(input.after)));
 const query=raw=>raw.split("\n").filter(x=>/^#(check|print axioms) /.test(x));
 check("six source outputs unchanged",query(input.before).length===6&&same(query(input.before),query(input.after)));
 check("six full-audit outputs retained",query(input.audit).length===6);
 const T=JSON.parse(input.types);
 for(const api of T.interfaces){
  const d=now.find(x=>x.name===api.name);
  check("complete retained type header join: "+api.name,d.header===api.header);
 }
 check("original complete arities 9/7/0 retained",same(T.interfaces.map(x=>x.arity),[9,7,0]));
 check("four mathematical definition templates retain original authority",T.new_definition_names.length===4&&T.new_definition_names.every(n=>old.find(x=>x.name===n)?.raw===now.find(x=>x.name===n)?.raw));
 check("only two actual compiler diagnostics", [...input.log.matchAll(/: error:/g)].length===2);
 check("actual missing replicate-bound diagnostic bound",input.log.includes("150:6: error: unsolved goals")&&input.log.includes("if i - 3 < m then some 0 else none"));
 check("actual terminal scalar diagnostic bound",input.log.includes("184:45: error: omega could not prove the goal"));
 const getD=now.find(x=>x.name==="zero_run_word_getD").raw;
 const scalar=now.find(x=>x.name==="terminal_scalar").raw;
 check("replicate bound is derived internally from original interval",getD.includes("have insideTail : i-3<m := by omega")&&getD.includes("if_pos insideTail,Option.getD_some"));
 check("terminal proof exposes bounded v then v=10",scalar.includes("have vBound : v≤10 := by omega")&&scalar.includes("have vTen : v=10 := by"));
 check("terminal proof exposes high bit and remainder",scalar.includes("have hOne : h=1 := by omega")&&scalar.includes("have remNine : x%10=9 := by omega"));
 check("terminal proof uses x<=18 and original decomposition",scalar.includes("Nat.mod_add_div x 10")&&scalar.includes("have xNine : x=9 := by omega"));
 check("terminal proof exposes a=0 quotient contradiction",scalar.includes("have below : x+a<10 := by omega")&&scalar.includes("have divided : (x+a)/10=0 := Nat.div_eq_of_lt below"));
 check("no proof bypass or new computation tactic",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(input.edits.map(x=>x.after).join("\n")));
 return {schema:"p196.focused-source-repair-author-comparisons.v1",author:"/root/cap_continuation",reviewer:null,status:"SOURCE_ONLY_NATIVE_PENDING",checks,current_comparisons:checks.length,passed:checks.every(x=>x.pass),targets:{source:input.expected.after,full_audit:input.expected.audit},suite_scope:"Current two-proof repair preservation only; no prior 250/18 source suite, 151/16 controller suite, finite experiment, provider or native execution."};
};