function check292(I){
 const R=(0,eval)(I.reader+"\nmakeTypeReader()"),H=(0,eval)(I.hash+"\n({fingerprint})"),rows=[];
 const add=(id,ok,detail)=>rows.push({id,status:ok?"PASS":"FAIL",detail});
 const norm=a=>JSON.stringify(R.normalizer(I.defs)(a));
 const names=["same_nongrowing_head_ten_initial_constraints","same_actual196_outer_ten_predecessor_split"];
 for(let k=0;k<2;k++){
  const d=R.declaration(I.source,names[k]),l=R.declaration(I.audit,names[k]+"_literal");
  add(names[k]+":arity",d.groups.length===[7,5][k]&&l.groups.length===[7,5][k],d.groups.length);
  d.groups.forEach((g,i)=>add(names[k]+":input:"+i,norm(g.ast)===norm(l.groups[i].ast),g.name));
  add(names[k]+":result",norm(d.resultAst)===norm(l.resultAst),"complete result");
  add(names[k]+":application",l.body==="by\n  exact "+names[k]+" "+d.groups.map(g=>g.name).join(" "),"same ordered arguments");
 }
 for(const [label,b]of[["source",I.source],["audit",I.audit]]){
  add(label+":checks",[...b.matchAll(/^#check /gm)].length===2,2);
  add(label+":axioms",[...b.matchAll(/^#print axioms /gm)].length===2,2);
  add(label+":no_shortcut",!/\b(sorry|admit|native_decide|unsafe|axiom)\b/.test(R.strip(b).replace(/^#print axioms.*$/gm,"")),"ordinary proof terms");
 }
 add("public_names",JSON.stringify([...I.source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]))===JSON.stringify(names),names);
 add("literal_expansion",!/\b(Canonical|Admissible)\b/.test(R.strip(I.audit)),"both Prop definitions");
 const d=R.declaration(I.source,names[1]);
 for(const t of I.resultTokens)add("result:"+t,d.result.includes(t),t);
 for(const t of I.proofTokens)add("proof:"+t,d.body.includes(t),t);
 add("single_actual_selection",d.body.split("canonical_exists").length-1===1,"one actual previous canonical row");
 add("no_added_input",d.groups.map(g=>g.name).join(",")==="t,d,W,hc,houter","5 inputs");
 add("growing_supplier7",R.declaration(I.parent,"same_growing_head_ten_initial_constraints").groups.length===7,7);
 add("growing_supplier_once",I.source.split("same_growing_head_ten_initial_constraints A (columnSum d W) V").length-1===1,"same A,P,V");
 for(const n of["same_canonical_columns","digits196","canonical196"]){
  const old=R.declaration(n==="same_canonical_columns"?I.outerImage:I.outerGlobal,n),cur=R.declaration(I.source,n);
  add("zero_credit:"+n,R.strip(old.body).replace(/\s+/g,"")===R.strip(cur.body).replace(/\s+/g,""),"exact body tokens");
 }
 for(const [n,p,b]of I.pins)add("whole:"+n,JSON.stringify(H.fingerprint(b))===JSON.stringify(p),p);
 const cells=[];
 for(let a=0;a<=18;a++)for(let h=0;h<=1;h++){
  const g=Math.floor((a+h)/10),l=Math.floor(a/10),p=g===0?a%10+(a+h)%10:1+a%10,active=a>0&&p===10;
  cells.push({a,h,g,l,p,active,pass:!active||(g===0&&a===5&&l===0&&h===0)||(g===1&&a===9&&l===0&&h===1)});
 }
 return{schema:"P196_SOURCE292_AUTHOR_CHECKS_V1",records:rows,passed:rows.filter(r=>r.status==="PASS").length,failed:rows.filter(r=>r.status!=="PASS").length,head_cells:{count:cells.length,applicable:cells.filter(c=>c.active).length,passed:cells.every(c=>c.pass),rows:cells,qualification:"Necessary scalar head equations only; no trajectory screen."},native:false,old_suites_repeated:false};
}