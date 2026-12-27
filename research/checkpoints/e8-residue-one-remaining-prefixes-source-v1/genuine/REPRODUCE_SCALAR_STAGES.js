/* Independent bounded source/API review. No I/O, native execution, or graph census. */
function reproducePostSevenScalarStages(api,source,foundationReviewPin){
 const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const checks=[],ck=(name,pass,evidence)=>{checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);};
 const configs=[
 {name:"seventeen_phase_eight",u:8,first:[7,17,18],fourth:[18,18],out:[7,15,17,18]},
 {name:"six_clock_8",u:8,first:[15,6,18],fourth:[18,18],out:[6,12,15],outFourth:[18,18]},
 {name:"six_clock_9",u:9,first:[6,12,15],fourth:[18,18],out:[14,5,12],outFourth:[17,18]},
 {name:"six_clock_10",u:10,first:[14,5,12],fourth:[17,18],out:[5,10,8],outFourth:[11,12]},
 {name:"six_clock_11",u:11,first:[5,10,8],fourth:[11,12],out:[12,0,18],outFourth:[2,5]},
 {name:"six_clock_12",u:12,first:[12,0,18],fourth:null,out:[3,3,9],high13zero:true},
 {name:"sixteen_clock_8",u:8,first:[15,16,18],fourth:[18,18],out:[6,13,16],outFourth:[18,18]},
 {name:"sixteen_clock_9",u:9,first:[6,13,16],fourth:[18,18],out:[14,7,14],outFourth:[17,18]},
 {name:"sixteen_clock_10",u:10,first:[14,7,14],fourth:[17,18],out:[5,12,12],outFourth:[13,14]},
 {name:"sixteen_clock_11",u:11,first:[5,12,12],fourth:[13,14],out:[12,5,6],outFourth:[7,10]},
 {name:"sixteen_clock_12",u:12,first:[12,5,6],fourth:null,out:[3,8,11],high13zero:true}
 ];
 const allCases=[],helperEvidence=[];
 for(const cfg of configs){
  const decl=api.declarations.find(x=>x.name===cfg.name);if(!decl)throw Error("missing helper");
  ck("helper input phase and exact first-three assumptions "+cfg.name,cfg.first.every((v,i)=>decl.header.includes("A "+cfg.u+" "+(8+i)+"="+v)),{header_pin:decl.header_pin,source_phase:cfg.u,first_three:cfg.first});
  ck("helper output exact first coefficients "+cfg.name,cfg.out.every((v,i)=>decl.header.includes("A "+(cfg.u+1)+" "+(8+i)+"="+v)),{header_pin:decl.header_pin,output:cfg.out});
  if(cfg.fourth&&cfg.name!=="seventeen_phase_eight")ck("helper fourth input range exact "+cfg.name,decl.header.includes(cfg.fourth[0]+"≤A "+cfg.u+" 11")&&decl.header.includes("A "+cfg.u+" 11≤"+cfg.fourth[1]),{range:cfg.fourth});
  if(cfg.outFourth)ck("helper fourth output range exact "+cfg.name,decl.header.includes(cfg.outFourth[0]+"≤A "+(cfg.u+1)+" 11")&&decl.header.includes("A "+(cfg.u+1)+" 11≤"+cfg.outFourth[1]),{range:cfg.outFourth});
  if(!cfg.fourth)ck("last helper needs no fourth-cell premise "+cfg.name,!decl.header.includes("A 12 11"),{header_pin:decl.header_pin,boundary_bit_location:11});
  const rows=cfg.fourth?Array.from({length:cfg.fourth[1]-cfg.fourth[0]+1},(_,i)=>[...cfg.first,cfg.fourth[0]+i]):[cfg.first];
  const cases=[];
  for(const row of rows)for(const boundary of [0,1]){
   const low=[cfg.u%2],high=Array(row.length+1);high[row.length]=boundary;
   for(const x of row)low.push(Math.floor((x+low[low.length-1])/10));
   for(let i=row.length-1;i>=0;i--)high[i]=Math.floor((row[i]+high[i+1])/10);
   const target=row.map((x,i)=>cfg.u%2===0?(x+low[i])%10+((i===0?0:row[i-1])+high[i])%10:(x+low[i])%10+(x+high[i+1])%10);
   const c={helper:cfg.name,phase:cfg.u,row,boundary_bit_index:8+row.length,boundary_bit:boundary,low,high,target};cases.push(c);allCases.push(c);
   ck("complete bounded scalar implication "+cfg.name+" "+row.join(",")+"/"+boundary,eq(target.slice(0,cfg.out.length),cfg.out)&&(!cfg.outFourth||target[3]>=cfg.outFourth[0]&&target[3]<=cfg.outFourth[1]),c);
   ck("same-row exact recurrence and carry bounds "+cfg.name+" "+row.join(",")+"/"+boundary,low.every(x=>x<=1)&&high.every(x=>x<=1)&&row.every((x,i)=>low[i+1]===Math.floor((x+low[i])/10)&&high[i]===Math.floor((x+high[i+1])/10)),{low,high});
   if(cfg.high13zero)for(const next of [0,1])ck("phase13 actual reverse zero "+cfg.name+" "+boundary+"/"+next,Math.floor((target[1]+next)/10)===0,{phase13_second:target[1],high13_at10:next,high13_at9:Math.floor((target[1]+next)/10)});
  }
  const claims=[...decl.definition.matchAll(/have\s+(\w+)\s*:\s*(L|H)\s+(\d+)\s+(\d+)=(\d+)\s*:=/g)].map(m=>({name:m[1],scan:m[2],phase:Number(m[3]),index:Number(m[4]),value:Number(m[5])}));
  for(const q of claims)ck("each stated carry value "+cfg.name+"."+q.name,q.phase===cfg.u&&cases.every(c=>(q.scan==="L"?c.low:c.high)[q.index-8]===q.value),q);
  const steps=[...decl.definition.matchAll(/have eqn := tr\.step (\d+) \(by decide\) \(by decide\) (\d+) \(by decide\) \(by decide\)\n    change ([^\n]+) at eqn/g)];
  for(const [i,z]of steps.entries()){
   const u=Number(z[1]),j=Number(z[2]),expected=u%2===0?"A "+(u+1)+" "+j+"=(A "+u+" "+j+"+L "+u+" "+j+")%10+(A "+u+" "+(j-1)+"+H "+u+" "+j+")%10":"A "+(u+1)+" "+j+"=(A "+u+" "+j+"+L "+u+" "+j+")%10+(A "+u+" "+j+"+H "+u+" "+(j+1)+")%10";
   ck("exact actual step index expression "+cfg.name+":"+i,u===cfg.u&&j>=8&&j<=11&&z[3]===expected,{phase:u,index:j,expression:z[3]});
  }
  ck("all displayed step rewrites checked "+cfg.name,steps.length===(decl.definition.match(/have eqn := tr\.step /g)||[]).length&&steps.length>0,{count:steps.length});
  helperEvidence.push({helper:cfg.name,header:decl.header,header_pin:decl.header_pin,definition_pin:decl.definition_pin,configuration:cfg,carry_claims:claims,scalar_cases:cases});
 }
 ck("exact 11 new scalar helpers covered",configs.length===11&&api.declarations.filter(x=>x.private).every(x=>configs.some(c=>c.name===x.name)),{count:configs.length});
 ck("complete scalar domain coverage",allCases.length===30,{cases:allCases.length,qualification:"Per-lemma complete quoted ranges and actual binary entering reverse scan; no finite graph or orbit search"});
 const pub=api.public_types;
 ck("both public adapters use exact SAME trace arguments",pub.every(x=>x.definition.includes("have tr := existingRemainingActualPrefixTrace k R hk h hw")),{foundation_review:foundationReviewPin,public_names:pub.map(x=>x.name)});
 ck("seven17 composition reuses only after exact phase9 match",pub[0].definition.includes("seventeen_phase_eight _ _ _ tr ha hb hc hd")&&pub[0].definition.includes("existingRemainingNinePrefix _ _ _ tr")&&pub[0].definition.includes("rcases crop.2.2.2.1 with three | seven"),{source_header:pub[0].header_pin,foundation_phase9_state:[7,15,17,18]});
 ck("fifteen cases retain exact disjunction and SAME row11/13 facts",pub[1].definition.includes("rcases hb with six | sixteen")&&pub[1].definition.includes("exact Or.inl ⟨six,row11.1,row11.2.1,\n      row13.1,row13.2.1,row13.2.2.1,row13.2.2.2⟩")&&pub[1].definition.includes("exact Or.inr ⟨sixteen,row11.1,row11.2.1,\n      row13.1,row13.2.1,row13.2.2.1,row13.2.2.2⟩"),{source_header:pub[1].header_pin,conclusion:"two necessary profiles, not an existence or contradiction claim"});
 return{schema:"e8-postseven-independent-scalar-and-composition-review-v1",status:"PASS_BOUNDED_SCALAR_AND_SAME_TRACE_COMPOSITION_SOURCE_ONLY_UNCOMPILED",source:api.source,foundation_review:foundationReviewPin,helper_evidence:helperEvidence,component_case_count:allCases.length,public_types:pub.map(x=>({name:x.name,header:x.header,header_pin:x.header_pin})),checks,check_count:checks.length,actions:{lean_compilation:0,originals:0,proof_replay:0,runtime:0,refs:0,graph_census:0}};
}
