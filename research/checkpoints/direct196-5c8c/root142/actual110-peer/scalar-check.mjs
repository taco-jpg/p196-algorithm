export function runScalar(){
 const carry=(a,z)=>Math.floor((a+z)/10),low=(a,z)=>(a+z)%10;
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 function ng(out){let rows=[{source:[],lower:[],far:[],lo:0,hi:0}];
  for(const v of out){const next=[];for(const row of rows)for(let a=0;a<=18;a++)for(let z=0;z<2;z++){
   if(carry(a,z)===row.hi&&v===low(a,row.lo)+low(a,z))next.push({source:[...row.source,a],lower:[...row.lower,carry(a,row.lo)],far:[...row.far,z],lo:carry(a,row.lo),hi:z});}rows=next;}
  return rows.map(({source,lower,far})=>({source,lower,far}));
 }
 function g(out){let rows=[];for(let a=1;a<=18;a++)if(carry(a,0)===1&&1+low(a,0)===out[0])rows.push({source:[a],lower:[carry(a,0)],far:[],lo:carry(a,0),hi:1});
  for(const v of out.slice(1)){const next=[];for(const row of rows)for(let a=0;a<=18;a++)for(let z=0;z<2;z++){
   const prev=row.source.at(-1);if(carry(prev,z)===row.hi&&v===low(a,row.lo)+low(prev,z))next.push({source:[...row.source,a],lower:[...row.lower,carry(a,row.lo)],far:[...row.far,z],lo:carry(a,row.lo),hi:z});}rows=next;}
  return rows.flatMap(row=>[0,1].filter(k=>carry(row.source.at(-1),k)===row.hi).map(k=>({source:row.source,lower:row.lower,far:[...row.far,k]})));
 }
 const first=ng([4,14,14,15,11]),middle=g([2,7,7,7,15]),last0=ng([11,5,2,5,9]),last1=ng([11,5,11,5,9]);
 add("first NG has one complete five-cell profile",equal(first,[{source:[2,7,7,7,15],lower:[0,0,0,0,1],far:[0,0,0,1,1]}]));
 const expectedMiddle=[];for(let a=0;a<2;a++)for(let b=0;b<2;b++)expectedMiddle.push({source:[11,5+9*a,2+9*b,5,9],lower:[1,a,b,0,0],far:[a,b,0,1,1]});
 add("all four middle G correlated-bit profiles retained",equal(middle,expectedMiddle));
 add("b0 neutral-nine keeps both fifth4 and fifth9",equal(last0,[{source:[5,12,10,12,4],lower:[0,1,1,1,0],far:[1,1,1,0,0]},{source:[5,12,10,12,9],lower:[0,1,1,1,1],far:[1,1,1,0,0]}]));
 add("b1 has only fifth4",equal(last1,[{source:[5,12,15,2,4],lower:[0,1,1,0,0],far:[1,1,0,0,1]}]));
 for(let b=0;b<2;b++)for(let R=5;R<=9;R++){
  const q=[11,5,2+9*b,5,9];let contradictory=false;const reasons=[];
  for(let i=0;i<5;i++){const j=R-1-i;if(j>=0&&j<5&&q[i]!==q[j])reasons.push({kind:"reflected_column",i,j,a:q[i],b:q[j]});
   if(2*i+1===R&&q[i]%2!==0)reasons.push({kind:"odd_center",i,value:q[i]});}
  contradictory=reasons.length>0;add("middle width corner R="+R+",b="+b,contradictory,reasons);
 }
 const selected=[first[0],middle[0],last0[1]],expectedCuts=[
 [[0,0,0,-1,true],[0,0,0,-1,true],[0,0,0,-1,true],[0,0,1,-1,true],[0,1,1,-1,true]],
 [[1,1,0,1,true],[1,0,0,5,true],[1,0,0,2,true],[1,0,1,6,true],[1,0,1,0,true]],
 [[0,0,1,-1,true],[0,1,1,-1,true],[0,1,1,-1,true],[0,1,0,-1,true],[0,1,0,-1,true]]
 ];
 const actualCuts=selected.map((row,j)=>row.source.map((v,i)=>[j===1?1:0,row.lower[i],row.far[i],j===1?low(v,row.far[i]):-1,true]));
 for(let j=0;j<3;j++){add("all five exact physical cut profiles row"+j,equal(actualCuts[j],expectedCuts[j]));
  add("true fifth terminal relation row"+j,carry(selected[j].source[4],selected[j].far[4])===selected[j].far[3]);}
 const strengthenedWidthRemark={status:"NONBLOCKING_DERIVED_FROM_RETAINED_CONCLUSIONS_NO_NEW_NATIVE_CLAIM",assumption:"R=10",same_index:"R-5=5",middle_low5:0,middle_far5:1,implication:"The retained middle carry equalities also rule out R=10; the public bound R>=10 is valid but not maximal."};
 add("retained middle cuts exclude width10 as a nonblocking consequence",10-5===5&&middle[0].lower[4]!==middle[0].far[4]);
 return {schema:"p196.late110.independent-scalar-check.v1",scope:"Exact finite original floor/remainder equations on five columns, including the G terminal reverse-carry bit. No actual orbit/table evaluation or native theorem execution.",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,rows:{first_ng:first,middle_g:middle,last_ng_b0:last0,last_ng_b1:last1},selected_cuts:actualCuts,nonblocking_width_remark:strengthenedWidthRemark,native_actions:0,accepted_replays:0};
}
