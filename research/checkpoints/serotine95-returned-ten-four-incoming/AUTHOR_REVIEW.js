function reviewReturnedTenFourSource(I) {
  const C=[], R=[];
  const ck=(name,pass)=>{C.push({name,pass:!!pass});if(!pass)throw Error(name);};
  const s=I.source,a=I.audit,m=I.module,t=I.theorem,p=I.statement;
  ck("foundation_only",s.startsWith("import P196.Foundations.LychrelDigitSums\n")&&(s.match(/^import /gm)||[]).length===1);
  ck("single_public_endpoint",(s.match(/^theorem /gm)||[]).length===1);
  ck("complete_public_type",s.includes("theorem "+t+"\n    "+p+" := by\n"));
  ck("complete_audit_type",a.includes("example "+p+" := by\n"));
  ck("complete_fourteen_argument_call",a.includes("exact "+m+"."+t+" k W v w d hk hc hW hv hw h0 h1 h2 h3"));
  ck("single_audit_import",a.startsWith("import "+m+"\n")&&(a.match(/^import /gm)||[]).length===1);
  ck("no_holes_or_custom_axioms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s+"\n"+a));
  ck("source_print_inside_namespace",s.indexOf("#print axioms "+m+"."+t)<s.lastIndexOf("\nend "+m));
  ck("one_source_print",(s.match(/^#print axioms /gm)||[]).length===1);
  ck("one_audit_print",(a.match(/^#print axioms /gm)||[]).length===1&&a.includes("#print axioms "+m+"."+t));
  ck("same_actual_bridge_once",(s.match(/:=\n    actual_predecessor k W d hk hc hW/g)||[]).length===1);
  ck("same_previous_orbit",p.includes("Canonical (orbit 196 (k-1)) a L"));
  ck("full_next_columns",p.includes("nextColumns (columnSum a L) L i = columnSum d W i"));
  ck("both_widths",p.includes("L = W")&&p.includes("L+1 = W"));
  ck("no_w_le_v_added",!p.includes("w ≤ v")&&!p.includes("hwv"));
  ck("growth_v_w_zero",p.includes("(v = 0 ∧ w = 0 ∧ carry"));
  ck("ng_last_carry_correlated",p.includes("[0, 0, 0, v, 1-w]"));
  ck("thirteen_helpers",I.reused.length===13);
  for(const h of I.reused)ck("exact_reuse_"+h.name,s.includes(h.body)&&I.original.includes(h.body.trim()));
  for(let v=0;v<=1;v++)for(let w=0;w<=1;w++){
    const q=[5,2,3+4*v,1+10*v+5*w],l=[0,0,0,0,v],h=[0,0,0,v,1-w],y=[10,4,6+9*v,3+9*w];
    R.push({clock:"NG",v,w,predecessor:q,low:l,reflected:h,target:y});
    for(let i=0;i<4;i++)ck("NG_"+v+w+"_cell"+i,l[i+1]===Math.floor((q[i]+l[i])/10)&&h[i]===Math.floor((q[i]+h[i+1])/10)&&y[i]+10*(l[i+1]+h[i])===2*q[i]+l[i]+h[i+1]);
  }
  for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let e=0;e<=1;e++){
    const q=[9,14,1+9*b,2+9*c],l=[0,0,1,b,c],h=[1,1,b,c,e],y=[10,4,6,3];
    R.push({clock:"G",b,c,e,predecessor:q,low:l,reflected:h,target:y});
    for(let i=0;i<4;i++){
      const z=i===0?q[0]+1-10*l[1]:(q[i]+l[i])%10+(q[i-1]+h[i])%10;
      ck("G_"+b+c+e+"_cell"+i,l[i+1]===Math.floor((q[i]+l[i])/10)&&h[i]===Math.floor((q[i]+h[i+1])/10)&&z===y[i]);
    }
  }
  return{schema:"p196-r95-returned-ten-four-author-review-v1",status:"AUTHOR_SOURCE_CHECKS_PASS_NATIVE_PENDING",checks:C,checks_passed:C.length,checks_failed:0,correlated_rows:R,qualification:"Source checks and the displayed48 cell identities only. No converse, necessity proof, orbit realization or native acceptance is inferred.",native_acceptance:false,independent_review:false,original196_status:"UNDECIDED"};
}
