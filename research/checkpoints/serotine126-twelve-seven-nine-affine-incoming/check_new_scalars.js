
function NgCell(x,lo,hi,y,a,h){
 return x<=18&&a<=1&&h<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+h)/10)&&y+10*(a+hi)===2*x+lo+h;
}
const claims=[
 {name:"ng_twelve",bits:[[]],ante:(x,a,h)=>NgCell(x,0,0,12,a,h),post:(x,a,h)=>x===6&&a===0&&h===0},
 {name:"ng_twelve_affine_second",bits:[[0],[1]],ante:(x,a,h,[b])=>NgCell(x,0,0,7+9*b,a,h),post:(x,a,h,[b])=>x===3+5*b&&a===0&&h===1-b},
 {name:"ng_twelve_affine_third",bits:[[0,0],[0,1],[1,1]],ante:(x,a,h,[b,c])=>NgCell(x,0,1-b,9+9*c,a,h),post:(x,a,h,[b,c])=>c===b&&x===9+5*a&&b+a<=1&&h===1-b}
];
const result={schema:"p196-new-twelve-seven-nine-scalar-diagnostic-v1",assignments:0,antecedents:0,failures:[],claims:[]};
for(const claim of claims){let assignments=0,antecedents=0;const solutions=[];
 for(const bits of claim.bits)for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let h=0;h<=1;h++){
  assignments++;if(claim.ante(x,a,h,bits)){antecedents++;solutions.push({bits,x,a,h});if(!claim.post(x,a,h,bits))result.failures.push({claim:claim.name,bits,x,a,h});}
 }
 result.assignments+=assignments;result.antecedents+=antecedents;result.claims.push({name:claim.name,assignments,antecedents,solutions});
}
result.fixed_wrap_corner={x:14,lo:0,hi:1,y:9,a:1,h:1,NgCell:NgCell(14,0,1,9,1,1)};
result.qualification="These are new scalar diagnostic assignments only. They neither execute Lean nor prove a generic necessity theorem or original196 occurrence; the paired Lean proofs remain native-pending.";
return result;
