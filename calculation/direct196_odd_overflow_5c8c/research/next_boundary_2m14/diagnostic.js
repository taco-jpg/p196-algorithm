(function nextOddFBoundary(){
  function stepProfile(q){
    let carry=0;const digits=[],carries=[0];
    for(const a of q){const z=a+carry;digits.push(z%10);carry=Math.floor(z/10);carries.push(carry);}
    const overflow=carry;if(carry)digits.push(carry);
    const next=digits.map((a,i)=>a+digits[digits.length-1-i]);
    return {q:next,carry:overflow,digits,carries,palindrome:digits.every((a,i)=>a===digits[digits.length-1-i])};
  }
  const prefix=(q,p)=>p.every((a,i)=>q[i]===a);
  const modValue=(q,k)=>q.reduceRight((r,a)=>(10*r+a)%k,0);
  const m=4,rows=[[5,5,0],[5,14,0],[14,5,0],[14,14,0],[5,9,11]];
  const survivors=[];let checked=0;
  for(let a=0;a<=18;a++)for(let b=0;b<=18;b++)for(let c=0;c<=18;c++){
    checked++;const half=[16,...Array(m+2).fill(9),a,b,c];
    const h=half.concat([...half].reverse());
    const hg=stepProfile(h),gf=stepProfile(hg.q),fe=stepProfile(gf.q),ed=stepProfile(fe.q),dp=stepProfile(ed.q);
    if(hg.carry!==1||gf.carry!==0||fe.carry!==1||ed.carry!==0||dp.carry!==1)continue;
    if(ed.q.length!==2*m+14||!ed.q.every(v=>v===0||v===11))continue;
    const tail=rows.find(([u,v,follow])=>prefix(gf.q,[14,14,...Array(m+1).fill(0),u,v])&&prefix(ed.q,[11,0,11,...Array(m).fill(0),11,follow]));
    if(!tail)continue;
    survivors.push({cap:[a,b,c],tail,hPairedValueMod9:modValue(h,9),hPairedValueMod11:modValue(h,11),
      earlierPalindromes:{g:hg.palindrome,f:gf.palindrome,e:fe.palindrome,d:ed.palindrome},finalPalindrome:dp.palindrome,
      h,g:hg.q,f:gf.q,e:fe.q,d:ed.q,actualDigitsAfterH:[hg.digits,gf.digits,fe.digits,ed.digits,dp.digits]});
  }
  return {schema:"p196.boundary-L2m14-diagnostic.v1",status:"COMPUTATIONAL_EVIDENCE_ONLY_NOT_LEAN_VERIFIED",m,finalWidth:2*m+14,sourceWidth:2*m+12,checked,survivors,actual196MembershipClaim:false,arbitraryMClaim:false,scope:"One previously unevaluated complete-profile boundary, no old inverse census or orbit196 trajectory."};
})