function verify287(I,R,H){
 const rows=[],cells=[];
 const check=(name,pass,evidence)=>{rows.push({name,pass:!!pass,evidence});};
 const defs=I.definitions,normal=R.normalizer(defs);
 const s18=R.declaration(I.source,"same_zero_nine_low100_finite_four_exit_continuation");
 const s22=R.declaration(I.source,"same_selected_five_four_nine_four_exit_continuation");
 const p18=R.declaration(I.parent,"same_zero_nine_low100_finite_exit_without_six");
 const p22=R.declaration(I.parent,"same_selected_five_four_nine_finite_return_without_six");
 const pairs=[[s18,p18],[s22,p22]];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [s,p] of pairs){
   check(s.name+":input_count",s.groups.length===p.groups.length,{actual:s.groups.length,parent:p.groups.length});
   const lit=R.declaration(I.audit,s.name+"_literal");
   check(s.name+":literal_input_count",lit.groups.length===s.groups.length,{actual:lit.groups.length});
   for(let n=0;n<s.groups.length;n++){
     check(s.name+":original_input:"+n,s.groups[n].name===p.groups[n].name&&eq(normal(s.groups[n].ast),normal(p.groups[n].ast)),{name:s.groups[n].name});
     check(s.name+":literal_input:"+n,eq(normal(s.groups[n].ast),normal(lit.groups[n].ast)),{name:s.groups[n].name});
   }
   check(s.name+":complete_literal_result",eq(normal(s.resultAst),normal(lit.resultAst)),{sha256:H.fingerprint(JSON.stringify(normal(s.resultAst))).sha256});
 }
 check("original22:whole285_left_result",s22.resultAst[0]==="op"&&s22.resultAst[1]==="∧"&&eq(normal(s22.resultAst[2]),normal(p22.resultAst)),{parent:I.pins.parent});
 function dropGuard(a){
  if(a[0]==="bind")return [...a.slice(0,-1),dropGuard(a.at(-1))];
  if(a[0]==="op"&&a[1]==="∧"){
   if(a[3][0]==="op"&&a[3][1]==="→")return a[2];
   return ["op","∧",a[2],dropGuard(a[3])];
  }
  throw Error("Unexpected finite guard boundary");
 }
 const oldDef=R.defFrom(I.parent,"ZeroNineLow100FirstExitWithoutSix");
 for(const name of ["ZeroNineLow100FirstExitFourContinuation","ZeroNineLow100FirstExitGlobalFourContinuation"]){
  const d=R.defFrom(I.source,name);
  check(name+":same_old_selected_interval",eq(normal(dropGuard(d.ast)),normal(oldDef.ast)),{retained:"same existential binder, interval bounds, all frames, all edges, complete old exit"});
 }
 const newBranch=normal(R.defFrom(I.source,"FiveFourNineFiniteFourContinuation").ast);
 const oldBranch=normal(R.defFrom(I.parent,"FiveFourNineFiniteReturnWithoutSix").ast);
 check("original22:Lower8_alternative_unchanged",eq(newBranch[3],oldBranch[3]),{scope:"No overlap with Cap Lower8 continuation"});
 for(const x of I.copies){
  const d=R.declaration(I.source,x.name);const actual=d.header+":= "+d.body+"\n\n";
  check("exact_copy:"+x.name,actual===x.body,{origin:x.origin.git_blob_sha1,new_credit:0});
 }
 const sourceQueries=I.source.match(/^#(?:check|print).*$/gm)||[],auditQueries=I.audit.match(/^#(?:check|print).*$/gm)||[];
 check("source:4_exact_queries",eq(sourceQueries,[s18,s22].flatMap(s=>["#check "+s.name,"#print axioms "+s.name])),sourceQueries);
 check("audit:4_exact_queries",eq(auditQueries,[s18,s22].flatMap(s=>["#check "+s.name+"_literal","#print axioms "+s.name+"_literal"])),auditQueries);
 check("source:no_admission_shortcuts",!/(^|\W)(sorry|admit|axiom|native_decide|unsafe)(\W|$)/.test(R.strip(I.source)),{runtime:"SOURCE_ONLY"});
 check("source:exact_imports",eq(I.source.match(/^import .*$/gm),["import OneEightLow111ZeroNineLow100SixExitExclusionCore","import HeadTenTransientReflectedCarries","import OneEightLow111GlobalSmallModFiveCore"]),{});
 const count=(s,t)=>s.split(t).length-1;
 check("generic18:existing_finite_supplier_once",count(s18.body,"same_zero_nine_low100_finite_exit_without_six")===1,{});
 check("original22:existing_parent_once",count(s22.body,"same_selected_five_four_nine_finite_return_without_six")===1,{});
 check("original22:same_guarded_parent_and_first_carry",s22.body.includes("parent.1.1.2 pOne qEleven uNineBefore qFifteen uFive qFour qNineBefore")&&s22.body.includes("change carry B l=1 at firstCarry"),{});
 check("finite_refinement:same_selected_witness",s18.body.includes("⟨e,after,room,frames,edges,exit,?_⟩")&&s22.body.includes("⟨matchedZero,e,after,room,frames,edges,exit,?_⟩"),{});
 check("native_fields:strict_unchanged_options",I.source.includes("set_option maxHeartbeats 8000000")&&I.source.includes("set_option autoImplicit false")&&I.source.includes("set_option Elab.async false"),{});
 check("supplier:accepted_upper_reflected_zero_once",count(I.source,"same_head_ten_upper_reflected_zero P U W L m")===1,{origin:I.pins.headten});
 check("supplier:accepted_small_ports_two_actual_indices",count(I.source,"same_two_nongrowing_small_ports B (L+1)")===2,{origin:I.pins.core258});
 check("B_carry:interval_propagation_not_assumed_public",s18.groups.every(g=>g.name!=="firstCarry")&&s22.groups.every(g=>g.name!=="firstCarry")&&I.source.includes("carry_through_nines B start j jAfter firstCarry bValues"),{});
 const bits=[0,1];
 const nextRows=(u,t,r,q,a,b,c,d)=>
  (u===4&&t===9&&r===9&&q===9&&a===1&&b===1&&c===1&&d===1)||
  (u===7&&t===14&&r===9&&q===9&&a===0&&b===1&&c===1&&d===1)||
  (u===8&&t===17&&a===1&&((r===14&&q===9&&b===0&&c===1&&d===1)||
    (r===15&&b===1&&((q===10&&c===0)||(q===11&&c===1)))))||
  (u===9&&t===18&&a===0&&((r===16&&b===0&&((q===12&&c===0)||(q===13&&c===1)))||
    (r===17&&b===1&&((q===14&&c===0)||(q===15&&c===1)))));
 for(const a of bits)for(const b of bits)for(const c of bits)for(const d of bits){
  const t=5+(4+a)%10,r=t%10+(t+b)%10,q=r%10+(r+c)%10;
  const premise=Math.floor((t+b)/10)===1&&Math.floor((r+c)/10)===1&&Math.floor((q+d)/10)===1;
  const goal=t===9&&r===9&&q===9&&a===0&&b===1&&c===1&&d===1;
  cells.push({family:"four_exit",a,b,c,d,t,r,q,premise,pass:!premise||goal});
 }
 for(let u=0;u<=9;u++)for(const a of bits)for(const b of bits)for(const c of bits)for(const d of bits){
  const t=u%10+(u+a)%10,r=t%10+(t+b)%10,q=r%10+(r+c)%10;
  const premise=Math.floor((u+a)/10)===0&&Math.floor((t+b)/10)===1&&Math.floor((r+c)/10)===1&&Math.floor((q+d)/10)===1;
  cells.push({family:"next_rows",u,a,b,c,d,t,r,q,premise,pass:premise===nextRows(u,t,r,q,a,b,c,d)});
 }
 for(let u=0;u<=14;u++)for(const a of bits)for(const b of bits)for(const c of bits){
  const t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10,q=(r+1)%10+(r+c)%10;
  const common=Math.floor((u+a)/10)===1&&Math.floor((t+b)/10)===1;
  const bad=common&&Math.floor((r+c)/10)===1;
  cells.push({family:"eleven_exclusion",u,a,b,c,t,r,premise:bad,pass:!bad});
  const good=common&&Math.floor((r+c)/10)===0;
  const goal=(u===9||u===14)&&t===9&&r===0&&a===1&&b===1&&((q===1&&c===0)||(q===2&&c===1));
  cells.push({family:"ten_return",u,a,b,c,t,r,q,premise:good,pass:!good||goal});
 }
 for(const q of [9,10,11,12,13,14,15]){
  const premise=q!==11&&[0,1,4].includes((q%10)%5);
  cells.push({family:"global_filter",q,premise,pass:premise===[9,10,14,15].includes(q)});
 }
 for(const q of [1,2]){const v=(q+1)%10+(10+0)%10;cells.push({family:"fixed_B_return",q,v,premise:v!==3,pass:v===3||(q===1&&v===2)});}
 const families=[...new Set(cells.map(c=>c.family))].map(f=>({name:f,count:cells.filter(c=>c.family===f).length,applicable:cells.filter(c=>c.family===f&&c.premise).length,passed:cells.filter(c=>c.family===f&&c.pass).length}));
 check("new_scalar_cells:all_pass",cells.every(c=>c.pass),{count:cells.length,families,qualification:"Necessary closed scalar implications only; no histories, trajectories, provider execution or old-suite replay."});
 return {schema:"P196_SOURCE287_AUTHOR_CURRENT_COMPARISONS_V1",comparisons:rows,summary:{total:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length},scalar:{cells,families,total:cells.length},qualification:"Author-only static/type/data checks; no Lean execution or admission."};
}