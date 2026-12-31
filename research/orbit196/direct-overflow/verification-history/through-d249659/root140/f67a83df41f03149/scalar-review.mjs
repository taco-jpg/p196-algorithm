export function runScalarReview(){
 const carry=(a,x)=>Math.floor((a+x)/10),digit=(a,x)=>(a+x)%10;
 const ng=(target)=>{
  const rows=[];
  function go(i,lo,hi,q,lows,fars){
   if(i===target.length){rows.push({source:q,low:lows,far:fars});return;}
   for(let a=0;a<19;a++)for(let far=0;far<2;far++){
    if(carry(a,far)!==hi||digit(a,lo)+digit(a,far)!==target[i])continue;
    const next=carry(a,lo);go(i+1,next,far,[...q,a],[...lows,next],[...fars,far]);
   }
  }go(0,0,0,[],[],[]);return rows;
 };
 const growing=(target)=>{
  const rows=[];
  function go(i,prev,lo,hi,q,lows,fars){
   if(i===target.length){
    for(let r=0;r<2;r++)if(carry(prev,r)===hi)rows.push({source:q,low:lows,far:[...fars,r]});
    return;
   }
   for(let a=0;a<19;a++)for(let z=0;z<2;z++){
    if(carry(prev,z)!==hi||digit(a,lo)+digit(prev,z)!==target[i])continue;
    const next=carry(a,lo);go(i+1,a,next,z,[...q,a],[...lows,next],[...fars,z]);
   }
  }
  // Only a positive outer source with exact first emission is permitted.
  // No low=1 filter is applied; the original tail itself decides admissibility.
  for(let a=1;a<19;a++)if(1+digit(a,0)===target[0])go(1,a,carry(a,0),1,[a],[carry(a,0)],[]);
  return rows;
 };
 const scalar16=[];let tested16=0;
 for(let p=0;p<2;p++)for(let z=0;z<2;z++)for(let r=0;r<2;r++)for(let a=0;a<19;a++){
  tested16++;
  if(carry(a,r)===z&&digit(a,p)+digit(7+9*p,z)===16)scalar16.push({p,z,r,a,reverse_digit:digit(a,r),contradicts_small:digit(a,r)>3});
 }
 const fifths=[];
 for(let d=0;d<19;d++)for(let u=0;u<2;u++)fifths.push({d,u,y:digit(d,1)+digit(15,u)});
 const bits=[];
 for(let b=0;b<2;b++)for(let e=0;e<2;e++)for(let h=0;h<2;h++){
  bits.push({b,e,h,old_allowed:b+e+h<=2&&b+e>=1,new_allowed:b+e+h<=2&&b+e>=1&&b+h<=1,prefix:[4,9+5*e,15-e,1+4*b+10*e,10*b+Math.floor(Math.max(0,3+9*h-e)/2)]});
 }
 return {schema:"p196.4915516-four-cases.independent-scalar-review.v1",domains:{coefficient:[0,18],all_free_carries:[0,1],growing_outer:[1,18],terminal_reverse_witness:[0,1],scalar16_assignments:tested16},ng4915516:ng([4,9,15,5,16]),ng2417127:ng([2,4,17,12,7]),g128163:growing([1,2,8,16,3]),g4915516:growing([4,9,15,5,16]),g49155:growing([4,9,15,5]),scalar16,scalar16_counterexamples:scalar16.filter(x=>!x.contradicts_small),fifths,possible_fifths:[...new Set(fifths.map(x=>x.y))].sort((a,b)=>a-b),bits,removed:bits.filter(x=>x.old_allowed&&!x.new_allowed),remaining:bits.filter(x=>x.new_allowed),qualification:"Direct bounded original carry/remainder equations only. The growing recursion includes the original OverflowTail.nil reverse-witness condition and every possible positive outer coefficient. No accepted proof or global graph is evaluated. No actual occurrence is asserted.",native_actions:0};
}
