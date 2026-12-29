function buildUntouchedDepthFiveSources(template,calibrations,H){
 const checks=[],check=(ok,label)=>{if(!ok)throw Error(label);checks.push({check:label,pass:true});},pin=H.textPin(template);
 check(pin.git_blob==="555649fcd8d064a8ce470b67312a71c364c80911"&&pin.bytes===2553&&pin.sha256==="1d7c239c9733e725ae86656f70cecc7b1da436108eb4d500768f6483c29cbca5","Exact frozen Spatial first1088 source");
 check(calibrations.length===2&&calibrations[0].range.start===0&&calibrations[0].range.count===64&&calibrations[1].range.start===64&&calibrations[1].range.count===1024,"Reuse two admitted calibration intervals");
 const baseNs="NeutralNineCap.DepthChainProduction.Depth5.BulkV1.Source001088Count001024",pad=n=>String(n).padStart(6,"0"),records=[];
 const sourceRecord=(start,count,body,kind,privateDecisions,typedJoins)=>{
   const ns="NeutralNineCap.DepthChainProduction.Depth5.BulkV1.Source"+pad(start)+"Count"+pad(count),module="P196."+ns;
   check(body.includes("namespace "+ns+"\n")&&body.endsWith("end "+ns+"\n"),"Exact namespace "+start);
   check(!/\b(sorry|admit|axiom|native_decide)\b/.test(body),"No prohibited proof mechanism "+start);
   check((body.match(/decide \+kernel/g)||[]).length===privateDecisions,"Kernel decisions "+start);
   check((body.match(/ValidRange\.join/g)||[]).length===typedJoins,"Typed join count "+start);
   check((body.match(/^theorem valid \(hI : D2Inverse\)/gm)||[]).length===1,"Original universal D2Inverse parameter "+start);
   return{module,relative:module.replaceAll(".","/")+".lean",source:H.textPin(body),body,range:{start,count,end_exclusive:start+count},endpoints:[ns+".valid"],full_intended_type:ns+".valid (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) : P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck5 hI) "+start+" "+count,imports:["P196.NeutralNineCap.EightBulkDepthChainProduction.Depth5","P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"],kind,private_decisions:privateDecisions,typed_joins:typedJoins,status:"SOURCE_ONLY_NATIVE_GATE_REQUIRED",accepted:false,finite_index_credit:0};
 };
 for(let k=0;k<371;k++){
   const start=2112+1024*k,offset=start-1088,ns="NeutralNineCap.DepthChainProduction.Depth5.BulkV1.Source"+pad(start)+"Count001024";
   let body=template.replaceAll(baseNs,ns).replace(/\b(1088|1344|1600|1856)\b/g,n=>String(Number(n)+offset));
   const reverse=body.replaceAll(ns,baseNs).replace(new RegExp("\\b("+[1088,1344,1600,1856].map(n=>n+offset).join("|")+")\\b","g"),n=>String(Number(n)-offset));
   check(reverse===template,"Whole-source exact inverse offset "+start);
   records.push(sourceRecord(start,1024,body,"FOUR256_PRIVATE_DECISIONS_THREE_TYPED_JOINS",4,3));
 }
 const first=template.indexOf("private theorem checked_0"),second=template.indexOf("private theorem checked_1"),left=template.indexOf("private theorem left_half"),right=template.indexOf("private theorem right_half"),tailStart=382016,tailNs="NeutralNineCap.DepthChainProduction.Depth5.BulkV1.Source382016Count000454";
 check(first>0&&second>first&&left>second&&right>left,"Exact tail template slices");
 const header=template.slice(0,first).replaceAll(baseNs,tailNs),block=template.slice(first,second),leftBlock=template.slice(left,right);
 const b0=block.replaceAll("1088","382016"),b1=block.replaceAll("checked_0","checked_1").replaceAll("1088","382272").replaceAll("256","198");
 const join=leftBlock.replace("private theorem left_half","theorem valid").replaceAll("1088","382016").replace("382016 512 :=","382016 454 :=").replace("382016 256 256","382016 256 198");
 const tail=header+b0+b1+join+"#print axioms valid\nend "+tailNs+"\n";
 check(b0.replaceAll("382016","1088")===block&&b1.replaceAll("checked_1","checked_0").replaceAll("382272","1088").replaceAll("198","256")===block,"Two exact private tail proof inverses");
 check(join.replace("theorem valid","private theorem left_half").replace("382016 454 :=","382016 512 :=").replace("382016 256 198","382016 256 256").replaceAll("382016","1088")===leftBlock,"Exact tail typed-join inverse");
 records.push(sourceRecord(tailStart,454,tail,"PRIVATE256_AND198_WITH_TYPED_JOIN",2,1));
 check(records.length===372&&records[0].range.start===2112&&records.at(-1).range.end_exclusive===382470&&records.every((r,n)=>n===0||records[n-1].range.end_exclusive===r.range.start),"Exact new contiguous [2112,382470) partition");
 const spatial={module:"P196."+baseNs,source:pin,range:{start:1088,count:1024,end_exclusive:2112},endpoints:[baseNs+".valid"],accepted:false};
 const ranges=[...calibrations.map(r=>({module:r.module,source:r.source,range:r.range,endpoints:r.endpoints,accepted:true,acceptance:r.acceptance})),spatial,...records.map(({body,...r})=>r)];
 check(ranges.length===375&&ranges.every((r,n)=>n===0?r.range.start===0:ranges[n-1].range.end_exclusive===r.range.start),"All375 full-range inputs partition [0,382470)");
 let joinCount=0;
 function proof(rs,indent){
   if(rs.length===1)return"("+rs[0].endpoints[0]+" hI)";
   const split=Math.floor(rs.length/2),ls=rs.slice(0,split),rt=rs.slice(split),start=rs[0].range.start,lc=ls.reduce((n,r)=>n+r.range.count,0),rc=rt.reduce((n,r)=>n+r.range.count,0);
   check(ls.at(-1).range.end_exclusive===rt[0].range.start&&start+lc===rt[0].range.start,"Full consumer join seam "+start+"/"+lc+"/"+rc);joinCount++;
   return"(ValidRange.join (sourceCheck5 hI) "+start+" "+lc+" "+rc+"\n"+" ".repeat(indent+2)+proof(ls,indent+2)+"\n"+" ".repeat(indent+2)+proof(rt,indent+2)+")";
 }
 const p=proof(ranges,2),ns="NeutralNineCap.RangeAssemblies.DepthFiveSource";
 const consumerBody=ranges.map(r=>"import "+r.module).join("\n")+"\n\n/-! Full depth-five source range, pending original native acceptance of every input. -/\nnamespace "+ns+"\n\nopen P196.PackedRankData\nopen NeutralNineCap.EightBulkDepthChainProduction\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 1000\n\ntheorem full_range (hI : D2Inverse) :\n    ValidRange (sourceCheck5 hI) 0 (domain5 hI).count := by\n  change ValidRange (sourceCheck5 hI) 0 382470\n  exact "+p+"\n\ntheorem full_fin (hI : D2Inverse) :\n    ∀ i : Fin (domain5 hI).count, sourceCheck5 hI i.val=true :=\n  ValidRange.fin (sourceCheck5 hI) (full_range hI)\n\n#print axioms full_range\n#print axioms full_fin\n\nend "+ns+"\n";
 check(joinCount===374&&(consumerBody.match(/ValidRange\.join/g)||[]).length===374,"374 balanced typed joins");
 check((consumerBody.match(/\.valid hI/g)||[]).length===375&&new Set(ranges.map(r=>r.module)).size===375,"Each original range endpoint used exactly once");
 check(!/\b(sorry|admit|axiom|native_decide)\b/.test(consumerBody),"Consumer contains no prohibited proof mechanism");
 const consumer={module:"P196."+ns,relative:"P196/NeutralNineCap/RangeAssemblies/DepthFiveSource.lean",source:H.textPin(consumerBody),body:consumerBody,imports:ranges.map(r=>r.module),endpoints:[ns+".full_range",ns+".full_fin"],range:{start:0,count:382470,end_exclusive:382470},typed_joins:374,private_decisions:0,status:"SOURCE_ONLY_NATIVE_GATE_REQUIRED",accepted:false,finite_index_credit:0};
 return{schema:"p196.root190.untouched-d5-range-source-author.v1",status:"EXACT_SOURCE_CONSTRUCTION_ONLY_NO_NATIVE_ACCEPTANCE",template:pin,calibration_authority:{git_blob:"6288f63ce5d85c45efdfa9ca3366dcce9ab5a69d",bytes:23905,sha256:"5582af929a5bcca28c0f2055324ddd44cb45a84783825ed775e9a96f048152c9"},new_records:records,full_range_inputs:ranges,consumer,new_range_count:372,new_candidate_indices:380358,new_finite_index_credit:0,native_invocations:0,old_proof_repeat:0,checks,check_count:checks.length,P196:"UNRESOLVED"};
}
