const result = (function boundaryStudy(){
function stepProfile(q){
  let carry=0; const digits=[], carries=[0];
  for(const a of q){const z=a+carry;digits.push(z%10);carry=Math.floor(z/10);carries.push(carry);}
  const overflow=carry;if(carry)digits.push(carry);
  return {q:digits.map((a,i)=>a+digits[digits.length-1-i]),carry:overflow,digits,carries};
}
const reflectHalf=h=>h.concat([...h].reverse());
const reflectOdd=h=>h.concat(h.slice(0,-1).reverse());
const prefix=(q,p)=>p.every((a,i)=>q[i]===a);
const modValue=(q,k)=>q.reduceRight((r,a)=>(10*r+a)%k,0);
const m=4,fBoundary=[];
for(const [a,b,follow] of [[5,5,0],[5,14,0],[14,5,0],[14,14,0],[5,9,11]])for(let x=0;x<=18;x++){
  const f=reflectHalf([14,14,...Array(m+1).fill(0),a,b,x]);
  const fe=stepProfile(f),ed=stepProfile(fe.q),dp=stepProfile(ed.q);
  const target=[11,0,11,...Array(m).fill(0),11,follow];
  if(fe.carry===1&&ed.carry===0&&prefix(ed.q,target)&&ed.q.every(v=>v===0||v===11)){
    fBoundary.push({a,b,follow,x,dCenter:ed.q[m+6],nextMod9:modValue(f,9),d:ed.q,e:fe.q,finalCarry:dp.carry,finalDigitsPalindrome:dp.digits.every((v,i)=>v===dp.digits[dp.digits.length-1-i])});
  }
}
const hBoundary=[];let checked=0;
for(let a=0;a<=18;a++)for(let b=0;b<=18;b++)for(let c=0;c<=18;c+=2){
  checked++;
  const h=reflectOdd([16,...Array(m+2).fill(9),a,b,c]);
  const hg=stepProfile(h),gf=stepProfile(hg.q),fe=stepProfile(gf.q),ed=stepProfile(fe.q),dp=stepProfile(ed.q);
  if(hg.carry!==1||gf.carry!==0||fe.carry!==1||ed.carry!==0)continue;
  const rows=[[5,5,0],[5,14,0],[14,5,0],[14,14,0],[5,9,11]];
  const tail=rows.find(([u,v,follow])=>prefix(gf.q,[14,14,...Array(m+1).fill(0),u,v])&&prefix(ed.q,[11,0,11,...Array(m).fill(0),11,follow]));
  if(!tail||!ed.q.every(v=>v===0||v===11))continue;
  hBoundary.push({a,b,c,tail,fCenter:gf.q[m+5],gTail:hg.q.slice(m+3,m+6),hValueMod11:modValue(h,11),hValueMod9:modValue(h,9),finalCarry:dp.carry,finalDigitsPalindrome:dp.digits.every((v,i)=>v===dp.digits[dp.digits.length-1-i])});
}
return {schema:"p196.new-even-boundary-diagnostic.v1",status:"COMPUTATIONAL_EVIDENCE_ONLY_NOT_LEAN_VERIFIED",m,f_tested:95,fBoundary,h_tested:checked,hBoundary,has_actual196_membership_claim:false,scope:"One new finite central-boundary calculation with complete profile transitions; no trajectory or previous census rerun."};
})();
console.log(JSON.stringify(result,null,2));
