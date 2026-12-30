function check293(I){
 const R=(0,eval)(I.reader+"\nmakeTypeReader()"),H=(0,eval)(I.hash+"\n({fingerprint})"),rows=[];
 const add=(id,ok,detail)=>rows.push({id,status:ok?"PASS":"FAIL",detail});
 const norm=a=>JSON.stringify(R.normalizer(I.defs)(a));
 const name="same_actual196_outer_ten_temporal_descent",d=R.declaration(I.source,name),l=R.declaration(I.audit,name+"_literal");
 add("full5",d.groups.length===5&&l.groups.length===5,5);
 d.groups.forEach((g,i)=>add("input:"+i,norm(g.ast)===norm(l.groups[i].ast),g.name));
 add("whole_result",norm(d.resultAst)===norm(l.resultAst),"complete result");
 add("literal_application",l.body==="by\n  exact "+name+" t d W hc houter","same actual row arguments");
 add("sole_Foundation_import",[...I.source.matchAll(/^import (\S+)/gm)].map(m=>m[1]).join()==="P196.Foundations.LychrelDigitSums","sole accepted Foundation");
 add("sole_public_theorem",[...I.source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]).join()===name,name);
 for(const [key,b]of[["source",I.source],["audit",I.audit]]){
  add(key+":checks",[...b.matchAll(/^#check /gm)].length===1,1);
  add(key+":axioms",[...b.matchAll(/^#print axioms /gm)].length===1,1);
  add(key+":no_shortcut",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(R.strip(b).replace(/^#print axioms.*$/gm,"")),"ordinary proof terms");
 }
 add("no_opaque_Prop",!/\b(Canonical|OuterTenEntry|FourStepTenReturn)\b/.test(R.strip(I.audit)),"all three expanded");
 add("Canonical_origin",JSON.stringify(R.defFrom(I.foundation,"Canonical").ast)===JSON.stringify(I.defs.Canonical.ast),"exact Foundation");
 for(const [label,name,token]of I.tokens)add(label,R.declaration(I.source,name).body.includes(token),token);
 for(const [label,token]of I.resultTokens)add(label,d.result.includes(token),token);
 for(const n of [10,5,2,1])add("seed_boundary:"+n,I.source.includes("(by decide : ActualHead 0≠"+n+")"),"initial head7");
 add("caller_inputs",d.groups.map(g=>g.name).join()==="t,d,W,hc,houter","no first-hit caller premise");
 const old=JSON.parse(I.oldCells);
 add("reused38",old.head_cells.count===38&&old.head_cells.rows.length===38,"retained report, not reexecuted");
 add("reused2_outer_ten",old.head_cells.applicable===2,"original author observation");
 for(const [n,p,b]of I.pins)add("whole:"+n,JSON.stringify(H.fingerprint(b))===JSON.stringify(p),p);
 return{schema:"P196_SOURCE293_AUTHOR_COMPARISONS_V1",records:rows,passed:rows.filter(r=>r.status==="PASS").length,failed:rows.filter(r=>r.status!=="PASS").length,reused_head_cells:38,new_scalar_or_trajectory_cells:0,native:false};
}