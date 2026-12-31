function checkCase100SeventhLedger(I){
 const checks=[];function check(id,pass,detail){checks.push({id,pass:!!pass,detail});}
 const eqs=[
  {Z7:1,lw7:10,fw5:10,W7:-1,lw6:-1,W6:-1,fw6:-1},
  {Y7:1,lz7:10,fz6:10,Z7:-2,lz6:-1,fz7:-1},
  {D7:1,ly7:10,fy6:10,Y7:-2,ly6:-1,fy7:-1},
  {X7:1,ld7:10,fd5:10,D7:-1,ld6:-1,D6:-1,fd6:-1},
  {A7:1,lx7:10,fx6:10,X7:-2,lx6:-1,fx7:-1}
 ],weights=[8,4,2,2,1],sum={};
 eqs.forEach((e,i)=>Object.entries(e).forEach(([k,v])=>sum[k]=(sum[k]||0)+weights[i]*v));
 for(const k of Object.keys(sum))if(sum[k]===0)delete sum[k];
 const expected={A7:1,lw7:80,fw5:80,lz7:40,fz6:40,ly7:20,fy6:20,ld7:20,fd5:20,lx7:10,fx6:10,W7:-8,lw6:-8,W6:-8,fw6:-8,lz6:-4,fz7:-4,ly6:-2,fy7:-2,ld6:-2,D6:-2,fd6:-2,lx6:-1,fx7:-1};
 const canon=x=>JSON.stringify(Object.entries(x).sort((a,b)=>a[0].localeCompare(b[0])));
 check("exact_weighted_coefficient_identity",canon(sum)===canon(expected),{weights,combined:sum,expected});
 check("middle_rows_cancel",["Z7","Y7","D7","X7"].every(k=>!sum[k]));
 const run=new Function(I.center_code+";return {centralOverlapWidths,forwardColumns};")();
 const center=run.centralOverlapWidths();
 check("fixed_center_reproduction",JSON.stringify(center)===JSON.stringify(I.center_result));
 for(const [i,r]of center.records.entries()){
  const cw=run.forwardColumns(r.w).carry,cz=run.forwardColumns(r.z).carry,cy=run.forwardColumns(r.y).carry,cd=run.forwardColumns(r.d).carry,cx=run.forwardColumns(r.x).carry,out=run.forwardColumns(r.x).q,W=r.W;
  const lhs=out[6]+10*(8*(cw[7]+cw[W+1-6])+4*(cz[7]+cz[W+1-6])+2*(cy[7]+cy[W+1-6])+2*(cd[7]+cd[W+2-6])+cx[7]+cx[W+2-6]);
  const rhs=8*(r.w[6]+cw[6]+r.w[5]+cw[W-6])+4*(cz[6]+cz[W+1-1-6])+2*(cy[6]+cy[W+1-1-6])+2*(cd[6]+r.d[5]+cd[W+1-6])+1+cx[W+2-1-6];
  check("actual_forward_physical_ledger."+i,lhs===rhs&&cx[6]===1&&out[5]+19===2*r.x[5]+cx[W+2-6]&&((out[5]===0)===(r.x[5]===9)),{W,a:r.a,u:r.u,lhs,rhs});
 }
 const scalar=[];for(let u=0;u<2;u++)for(let w=0;w<=18;w++)for(let f=0;f<2;f++){
  const k=Math.floor(w/10),z=w%10+1+2*u+k,cz=Math.floor((z+1)/10),y=(z+1)%10+(z+cz)%10,cy=Math.floor(y/10),d=y%10+(y+cy)%10,cd=Math.floor((d+u)/10),s=(d+u)%10+(5+9*u+f)%10,v=2*((d+cd)%10),cs=Math.floor((s+1)/10),cv=Math.floor((v+cs)/10);
  if(w%2===0&&Math.floor((z+cz)/10)===u&&Math.floor((y+cy)/10)===1-u&&Math.floor((d+cd)/10)===f&&Math.floor((s+cv)/10)===1)scalar.push({u,w,f,k,z,y,d,s,v});
 }
 check("center_scalar_three_frames",JSON.stringify(scalar)===JSON.stringify(I.center_scalar_rows),scalar);
 const source=I.source;
 check("two_public_theorems",(source.match(/^theorem /gm)||[]).length===2);
 check("full_two_audit",(I.audit.match(/^example /gm)||[]).length===2&&(I.audit.match(/^#print axioms/gm)||[]).length===2);
 for(let i=0;i<I.full_types.length;i++)check("literal_full_type."+i,source.includes(I.full_types[i])&&I.audit.includes(I.full_types[i].replace(/^theorem \w+/,"example")));
 check("accepted_growing_supplier",source.includes("Lean.mkPrivateNameCore supplier name")&&I.ten_source.includes("private theorem growing_emission"));
 check("accepted_growing_supplier_exact_module",source.includes("`P196.Direct196Overflow.BTenEighteenZeroNineReturn"));
 check("no_copied_supplier_proof",!source.includes("have hdelay := folded_delay_update"));
 check("actual_ng_emission_reuse",source.includes("folded_emission_no_overflow q L i fit ad.2.2.2.1 zero"));
 check("actual_carry_transition_reuse",source.includes("folded_carry_transition q L (i-1)")&&source.includes("folded_carry_transition x L 5"));
 check("all_five_maps_retained",["mw","mz","my","md","mx"].every(n=>source.includes("rw ["+n+" 6 (by omega)")));
 check("same_row_low6_reused",source.includes("rw [mx 6 (by omega),low6] at h5"));
 check("own_width_at_least7",I.full_types[1].includes("(room : 7≤W)"));
 check("no_width11_assumption",!source.includes("W=11")&&!source.includes("W=12"));
 check("no_native_or_admission",!source.includes("native_decide")&&!/(?:^|\\s)(?:sorry|admit|axiom)(?:\\s|$)/m.test(source));
 const P=JSON.parse(I.plan_text),O=JSON.parse(I.original_plan_text);
 check("old124_rows_literal",JSON.stringify(P.providers)===JSON.stringify(O.providers));
 check("zero_pending_imports",Object.keys(P.pending_providers).length===0);
 check("source_only",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0);
 check("closed_graph125",P.node_count===125&&P.accepted_provider_count===124);
 check("center_auxiliary_not_actual_theorem",I.center_source.includes("This file proves no actual orbit statement")&&I.center_source.includes("physical bridge from an actual history is not included"));
 return {schema:"p196.case100.seventh-ledger.author-checks.v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FINDING",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,native_actions:0,accepted_provider_replays:0,inverse_searches:0,qualification:"Symbolic coefficient identity and fixed-width forward samples, not native acceptance or an occurrence/exclusion claim."};
}