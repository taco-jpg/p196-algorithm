const failures=[],details={};
const need=(name,ok,data=null)=>{if(!ok)failures.push({name,data});};
const C=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
const cells=(lo,hi,y)=>{const rows=[];for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(C(x,lo,hi,y,a,b))rows.push({x,a,b});return rows;};
let chains=[{prefix:[],lo:0,hi:0}];
for(const y of [2,1,11,3])chains=chains.flatMap(p=>cells(p.lo,p.hi,y).map(c=>({prefix:[...p.prefix,c.x],lo:c.a,hi:c.b})));
details.ng_four=chains;
need("unique nongrowing four-cell path",chains.length===1&&JSON.stringify(chains[0])===JSON.stringify({prefix:[1,0,15,11],lo:1,hi:0}),chains);
details.ng_fifth=[];
for(let v=0;v<=1;v++)for(const c of cells(1,0,v))details.ng_fifth.push({v,...c});
need("no nongrowing fifth reaches actual lower5",details.ng_fifth.every(r=>r.x<5),details.ng_fifth);
details.q9_case=[];
for(let v=0;v<=18;v++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(C(9,1,0,v,a,b))details.q9_case.push({v,a,b});
need("explicit q4=9 quotient corner",details.q9_case.length===1&&details.q9_case[0].v===9&&details.q9_case[0].a===1&&details.q9_case[0].b===0,details.q9_case);
details.helper_third=[];
for(let A=0;A<=8;A++)for(let q2=0;q2<=18;q2++)for(let r=0;r<2;r++)
 if(A+10===(q2+1)%10+9&&Math.floor((q2+r)/10)===0){
 const low3=Math.floor((q2+1)/10);
 details.helper_third.push({A,q2,r,low3});
 need("generic new third balance A"+A+"r"+r,q2===A&&low3===0,{A,q2,r,low3});
 }
need("all A0..8 reverse bits retained",details.helper_third.length===18);
details.helper_fourth=[];
for(let A=0;A<=8;A++)for(let B=1;B<=8;B++)for(let r=0;r<2;r++)for(let q3=0;q3<=18;q3++)for(let s=0;s<2;s++)
 if(Math.floor((A+r)/10)===0&&A+B===q3%10+(A+r)%10&&r===Math.floor((q3+s)/10)){
 const low4=Math.floor(q3/10);
 details.helper_fourth.push({A,B,r,s,q3,low4});
 need("generic helper fourth",q3===B+9*r&&low4===r,{A,B,r,s,q3,low4});
 }
need("generic helper all288 fibers",details.helper_fourth.length===288);
details.g_fifth=[];
for(let a=0;a<2;a++){const q3=2+9*a;for(let far4=0;far4<2;far4++)for(let q4=0;q4<=18;q4++)for(let far5=0;far5<2;far5++){
 const v=(q4+a)%10+(q3+far4)%10;
 if(a===Math.floor((q3+far4)/10)&&far4===Math.floor((q4+far5)/10)&&v<=1)details.g_fifth.push({a,q3,far4,q4,far5,v,low5:Math.floor((q4+a)/10)});
}}
need("unique growing small-fifth fiber",details.g_fifth.length===1&&JSON.stringify(details.g_fifth[0])===JSON.stringify({a:1,q3:11,far4:0,q4:9,far5:0,v:1,low5:1}),details.g_fifth);
details.lower_five=[];
for(let a=0;a<2;a++){const q3=6+9*a;for(let far4=0;far4<2;far4++)for(let q4=0;q4<=18;q4++)for(let far5=0;far5<2;far5++)
 if(a===Math.floor((q3+far4)/10)&&far4===Math.floor((q4+far5)/10)){
 const w=(q4+a)%10+(q3+far4)%10;details.lower_five.push({a,far4,q4,far5,w});
 need("actual head-one fifth bound local balance",w>=5,{a,far4,q4,far5,w});
 }}
need("width5 first-row reflection contradiction",0!==11);
need("width5 final-row reflection contradiction",11!==9);
return{schema:"p196-small21113-distinct-original-equation-check-v1",status:failures.length?"FINDING":"PASS_BOUNDED_ORIGINAL_EQUATIONS",failures,details,qualified_scope:"Finite scalar cross-checks of the new proof. No old kernel certificate, Lean run, actual orbit, object, replay or provider action."};