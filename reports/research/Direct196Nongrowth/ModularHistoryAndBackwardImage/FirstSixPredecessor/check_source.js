function review(input) {
  const {H,U,T}=new Function(input.engine+input.parser+"return {H,U,T};")();
  const checks=[],findings=[];
  function check(id,condition,detail){checks.push({id,pass:!!condition,...(detail===undefined?{}:{detail})});if(!condition)throw Error(id);}
  const source=input.source,audit=input.audit,meta=input.endpoints;
  check("source exact pinned",JSON.stringify(H.textPin(source))===JSON.stringify(input.pins.source));
  check("audit exact pinned",JSON.stringify(H.textPin(audit))===JSON.stringify(input.pins.audit));
  check("sole literal Foundation import",source.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums");
  check("Foundation exact source pin",H.textPin(input.foundation).git_blob===input.pins.foundation.git_blob);
  check("no prohibited proof placeholders or native arithmetic",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(T.strip(source+"\n"+audit)));
  check("two public theorem declarations",(source.match(/^theorem /gm)||[]).length===2);
  check("six exact private supplier helpers",source.includes(input.literal_helpers));
  const module=meta.module, names=meta.names, exampleParts=audit.split("\nexample").slice(1);
  check("two whole imported examples",exampleParts.length===2);
  const boundaries=[];
  names.forEach((name,j)=>{
    const s=U.signature(source,name);
    check("full domain "+name,s.names.join(",")==="q,L,ha,hL,hg,hp");
    check("full return type "+name,T.compact(s.returnType)===T.compact(meta.return_types[name]));
    const ex="theorem audit"+j+exampleParts[j].split("\n#print axioms")[0].replace(" :="," := by exact");
    const a=U.signature(ex,"audit"+j);
    check("literal full audit domain "+name,T.compact(a.binderText)===T.compact(s.binderText));
    check("literal full audit return "+name,T.compact(a.returnType)===T.compact(s.returnType));
    check("explicit application "+name,ex.includes("@"+module+"."+name+" q L ha hL hg hp"));
    check("axiom printer "+name,source.includes("#print axioms "+module+"."+name)&&audit.includes("#print axioms "+module+"."+name));
    boundaries.push({name,arity:s.names.length,binderText:s.binderText,returnType:s.returnType});
  });
  const foundationNames=["next_column_overflow_outer","next_column_overflow_interior","column_equation","back_column_equation","output_bounded","carry_bounded"];
  const foundationInterfaces={};
  for(const n of foundationNames){const s=U.signature(input.foundation,n);check("public Foundation API "+n,!!s&&s.names.length>0);foundationInterfaces[n]={args:s.names,type:s.source_type};}
  const r=input.old_row;
  check("exact prior target",JSON.stringify(r.X)==="[10,5,12,11,4,9]");
  check("exact prior three rows",r.earlier.length===3);
  check("no prior row rank used",r.earlier.every(x=>x.finite_rank===null));
  const profiles=[];
  for(let k=0;k<r.earlier.length;k++){
    const e=r.earlier[k],q=e.Y,l=e.low_carry_0_through_6;
    check("profile"+k+" length six",q.length===6&&l.length===7);
    check("profile"+k+" one reflected trace",e.back_carry_0_through_6.length===1);
    const b=e.back_carry_0_through_6[0], g=e.growing?1:0;
    check("profile"+k+" genuine starting states",l[0]===0&&b[0]===g&&q[0]>0);
    let delay=g,emissions=[];
    for(let i=0;i<6;i++){
      check("profile"+k+" coefficient bound"+i,Number.isInteger(q[i])&&q[i]>=0&&q[i]<=18);
      check("profile"+k+" lower transition"+i,l[i+1]===Math.floor((q[i]+l[i])/10));
      check("profile"+k+" reflected transition"+i,b[i]===Math.floor((q[i]+b[i+1])/10));
      const low=(q[i]+l[i])%10,high=(q[i]+b[i+1])%10;
      const emission=low+(g?delay:high);emissions.push(emission);
      check("profile"+k+" output"+i,emission===r.X[i]);
      delay=high;
    }
    if(!g){
      check("NG fixed coefficients",JSON.stringify(q)==="[5,2,16,5,2,4]");
      check("NG fixed lower trace",JSON.stringify(l)==="[0,0,0,1,0,0,0]");
      check("NG fixed reflected trace",JSON.stringify(b)==="[0,0,1,0,0,0,1]");
    }else{
      check("G actual correlated coefficient",q[2]===6+9*b[2]);
      check("G actual correlated lower trace",JSON.stringify(l)===JSON.stringify([0,0,1,b[2],1,1,1]));
      check("G actual correlated reflected trace",JSON.stringify(b)===JSON.stringify([1,1,b[2],1,0,0,0]));
      check("G actual delayed digit at6",delay===9);
    }
    profiles.push({q,l,b,growing:!!g,emissions,delayed_after_six:delay});
  }
  check("both actual growing bit cases retained",JSON.stringify(profiles.filter(x=>x.growing).map(x=>x.b[2]).sort())==="[0,1]");
  check("one NG plus two G rows reused",profiles.filter(x=>!x.growing).length===1&&profiles.filter(x=>x.growing).length===2);
  findings.push("The two public six-argument statements preserve q,L,Admissible,width,actual overflow and the complete six-column next-word equation.");
  findings.push("The growing conclusion keeps epsilon equal to the actual reflected carry at column2, with complete correlated lower/reflected traces.");
  findings.push("All three saved first-six profiles satisfy the complete local lower/reflected transition and output equations. No old producer or rank/census is executed.");
  findings.push("Completeness is represented by the Lean omega proofs; this source/API/profile review is not Lean compilation.");
  findings.push("The first-six supplier is intended for the new columns6–8 obstruction; it does not itself assert actual196 exclusion.");
  return {schema:"p196-x-prefix-first-six-author-source-review-v1",status:"PASS_SOURCE_API_PROFILE_ONLY_UNCOMPILED",pins:input.pins,boundaries,foundationInterfaces,profiles,old_data_authority:input.old_data_authority,checks,passed:checks.length,failed:0,findings,findings_count:findings.length,operations:{native:0,host:0,prior_producer:0,old_census:0,accepted_proof_reexecution:0},remaining:["independent source review","native compile, replay and imported full-type/axiom audit"]};
}