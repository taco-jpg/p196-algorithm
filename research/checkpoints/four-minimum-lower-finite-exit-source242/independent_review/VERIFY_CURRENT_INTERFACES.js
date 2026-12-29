function review242Interfaces(source,audit,parent,defs,p,extract){
 const rows=[],expanded=[];
 const names=["same_lower_four_low010_has_finite_matched_exit","same_small_low110_four_six_eleven_lower_finite_exit"];
 const expected=["P","U","W","L","i","hP","hU","hT","hR","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","state"];
 const c=x=>JSON.stringify(p.canonicalAst(x));
 const ex=x=>p.expand(x,defs);
 const parsedParent=extract(parent,"same_small_low110_surviving_next_support"),parentBinders=p.binders(parsedParent.header);
 for(const name of names){
  const a=extract(source,name),b=extract(audit,"literal_"+name);
  const aa=p.binders(a.header),bb=p.binders(b.header),used=new Set();
  rows.push({name:name+" exact explicit17/17",pass:aa.length===17&&bb.length===17});
  for(let i=0;i<17;i++){
   rows.push({name:name+" binder "+i+" exact name",pass:aa[i]?.name===expected[i]&&bb[i]?.name===expected[i]});
   rows.push({name:name+" binder "+expected[i]+" complete type",pass:c(p.expand(aa[i].type,defs,used))===c(bb[i].type)});
  }
  const left=p.expand(p.parseLean(a.result),defs,used),right=p.parseLean(b.result);
  rows.push({name:name+" whole expanded result",pass:c(left)===c(right)});
  rows.push({name:name+" unchanged original first16 types",pass:aa.slice(0,16).every((x,i)=>c(ex(x.type))===c(ex(parentBinders[i].type)))});
  rows.push({name:name+" exact literal17 application",pass:audit.includes("exact "+name+" "+expected.join(" "))});
  expanded.push({name,source_binders:aa.map(x=>({name:x.name,type:p.canonicalAst(ex(x.type))})),literal_binders:bb.map(x=>({name:x.name,type:p.canonicalAst(x.type)})),source_result:p.canonicalAst(left),literal_result:p.canonicalAst(right),used_definitions:[...used].sort()});
 }
 const wrapper=extract(source,names[1]),wb=p.binders(wrapper.header);
 rows.push({name:"wrapper state is exact original parent state",pass:c(ex(wb[16].type))===c(ex(parentBinders[16].type))});
 const wr=p.parseLean(wrapper.result);
 rows.push({name:"whole original parent conclusion is first conjunct",pass:wr.k==="op"&&wr.op==="∧"&&c(ex(wr.a))===c(ex(p.parseLean(parsedParent.result)))});
 rows.push({name:"conclusion guards preserve Q4 U6 Q11 at exact indices",pass:wrapper.result.includes("L i=4 →")&&wrapper.result.includes("U (i+1)=6 →")&&wrapper.result.includes("L (i+1)=11 →")&&wrapper.result.includes("LowerFourFirstMatchedExit P U W L ((i+1)+1)")});
 return {rows,comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),expanded};
}
