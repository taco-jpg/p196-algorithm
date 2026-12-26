function verifyFixedIncoming(source,header,api,audit,stages){
 const checks=[],C=(name,ok,details)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS",details});};
 const specs=[[14,0,0,0,0],[0,0,0,0,0],[3,0,0,0,1],[6,0,1,1,0],[3,1,0,0,0],[6,0,0,0,0],[8,1,0,0,1],[0,1,0,null,null]];
 let tested=0;
 for(const[y,l,r,uo,zo]of specs){const hits=[];
  for(let x=0;x<19;x++)for(let u=0;u<2;u++)for(let z=0;z<2;z++){tested++;if(u===Math.floor((x+l)/10)&&r===Math.floor((x+z)/10)&&y+10*(u+r)===2*x+l+z)hits.push({x,u,z});}
  C("scalar-"+[y,l,r],uo===null?hits.length===0:hits.length>0&&hits.every(v=>v.u===uo&&v.z===zo),hits);
 }
 C("fixed-prefix",JSON.stringify(stages.map(s=>s.target))==="[14,0,3,6,3,6,3,6,8,6,0]");
 for(let i=0;i<11;i++){const l=i?"(carry t "+i+")":"0";
  C("actual-cut-"+i,source.includes("physical_cell t 46 "+i+" ht hNG (by decide)")&&source.includes("change Cell (t "+i+") "+l+" (carry t "+(46-i)+")\n      (carry t "+(i+1)+") (carry t "+(45-i)+") "+stages[i].target+" at hc"+i)&&(i?source.includes("rw [hp"+i+".1, hp"+i+".2] at hc"+i):source.includes("rw [hNG] at hc0")));
 }
 C("literal-five-argument-type",source.includes(header+" := by")&&api.full_literal_header===header&&api.explicit_arguments===5&&audit.includes(header.slice(header.indexOf("\n"))));
 C("full-width-and-join",header.includes("nextWidth t U = 46")&&header.includes("∀ i, i < 46 → nextColumns t U i = controlRow 0 i"));
 C("both-clocks-derived",source.includes("rcases hcases with hNG | hG"));
 C("growing-output-bound",source.includes("next_column_overflow_outer t U ht.1 hG")&&source.includes("output_bounded t 0")&&source.includes("column_equation t 0"));
 C("no-placeholder-or-native",!/(^|\s)(sorry|admit|native_decide|by_contra|congrArg2|elab)(\s|$)/m.test(source));
 return {status:"SOURCE_AND_BOUNDED_SCALAR_PASS_NOT_LEAN_ACCEPTANCE",checks,count:checks.length,scalar_assignments_examined:tested,native:false};
}