(() => {
 const counts={upper28:0,upper29:0,input32:0,domain30:0,pairs29:0};
 const pairs=[]; const domain=[1,2,5,6,7];
 for(let B=0;B<=18;B++)for(let d=0;d<=1;d++){
  const A=B%10+(4+Math.floor((B+d)/10))%10; counts.upper28++;
  if(A>14)throw Error("phase28 upper");
 }
 for(let A=0;A<=14;A++)for(let e=0;e<=1;e++){
  const S=A%10+(A+e)%10;
  if(Math.floor((A+e)/10)===1){counts.upper29++;if(S>9)throw Error("phase29 upper");
   if(domain.includes(S)){counts.pairs29++;pairs.push([A,e]);
    if(![[10,1],[11,0],[12,1],[13,0],[13,1]].some(p=>p[0]===A&&p[1]===e))throw Error("phase29 pair");
   }
  }
 }
 for(let U=0;U<=18;U++)for(let k=0;k<=1;k++)for(let l=0;l<=1;l++){
  const T=U%10+(3+Math.floor((U+k)/10))%10;
  if(Math.floor((T+l)/10)===1){counts.input32++;if(!((6<=U&&U<=9)||(15<=U&&U<=18)))throw Error("phase32 input");}
 }
 for(let S=0;S<=9;S++)for(let f=0;f<=1;f++)for(let g=0;g<=1;g++){
  const V=(S+1)%10+(11+Math.floor((S+f)/10))%10;
  const U=V%10+(V+g)%10;
  if(Math.floor((V+g)/10)===0&&((6<=U&&U<=9)||(15<=U&&U<=18))){
   counts.domain30++;if(!domain.includes(S))throw Error("phase30 domain");
  }
 }
 return {status:"PASS_FIVE_SCALAR_FORMULAS_ONLY",satisfying_input_counts:counts,paired_values:pairs,lean_compilation:false,cap_census:false};
})()
