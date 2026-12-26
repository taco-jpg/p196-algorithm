function incomingPrefixStates(target,growing){
 if(!Array.isArray(target)||target.length!==4||target.some(x=>!Number.isInteger(x)||x<0||x>18))throw Error("four paired coefficients required");
 let states=[{pairs:[],low:[0],high:[growing?1:0]}];
 for(let j=0;j<4;j++){
  const next=[];
  for(const st of states)for(let x=j===0?1:0;x<=18;x++)for(let hiNext=0;hiNext<=1;hiNext++){
   const lo=st.low[j],hi=st.high[j],loNext=Math.floor((x+lo)/10);
   if(Math.floor((x+hiNext)/10)!==hi)continue;
   const y=!growing?2*x+lo+hiNext-10*(loNext+hi):
     j===0?x+1-10*loNext:x+st.pairs[j-1]+lo+hi-10*(loNext+st.high[j-1]);
   if(y===target[j])next.push({pairs:[...st.pairs,x],low:[...st.low,loNext],high:[...st.high,hiNext]});
  }
  states=next;
 }
 return states;
}
function runFourIncomingProbe(){
 const targets=[[10,13,14,18],[5,6,17,8],[2,13,8,4],[1,6,14,1]];
 const results=targets.map(target=>({target,nongrowing:incomingPrefixStates(target,false),growing:incomingPrefixStates(target,true)}));
 const forced=[[5,6,17,8],[2,13,8,4],[1,6,14,1]];
 for(let i=0;i<3;i++){if(results[i].growing.length!==0||results[i].nongrowing.length!==1||JSON.stringify(results[i].nongrowing[0].pairs)!==JSON.stringify(forced[i]))throw Error("Unexpected incoming prefix table");}
 if(results[3].growing.length||results[3].nongrowing.length)throw Error("Final obstruction has a local solution");
 return {schema:"p196-ten-thirteen-fourteen-eighteen-local-incoming-probe-v1",status:"COMPUTATIONAL_NECESSARY_EQUATIONS_ONLY",results,source_width_assumption:"K >= 4, so every enumerated growing interior index 1,2,3 lies below K",outer_positivity:"a0 >= 1",source_pair_bounds:[0,18],carry_bounds:[0,1],formulae:{nongrowing:"T_j = 2*a_j+c_j+s_(j+1)-10*(c_(j+1)+s_j)",growing_outer:"T_0 = a_0+1-10*c_1",growing_interior:"T_j = a_j+a_(j-1)+c_j+s_j-10*(c_(j+1)+s_(j-1))",forward_carry:"c_(j+1)=floor((a_j+c_j)/10)",reflected_carry:"s_j=floor((a_j+s_(j+1))/10)"},qualification:"Local necessary equations are an overapproximation. The script does not establish physical realization, actual orbit membership or a Lean theorem. Every inference still needs a formal transport from the existing Foundation identities."};
}