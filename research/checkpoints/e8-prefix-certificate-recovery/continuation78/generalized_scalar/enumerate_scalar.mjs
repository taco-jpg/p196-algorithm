export function enumerateGeneralExceptionalSixth() {
 const rows=[],boundsViolations=[],smallFiberCounterexamples=[];
 for(let W=0;W<=7;W++)for(let E=0;E<=1;E++)for(let ell=0;ell<=1;ell++){
  const T=1+Math.floor((2*W+E+ell)/10)+(2*W+E)%10;
  const actual=[2,4,6].includes(T),expected=([0,1,2].includes(W)&&E===1)||([5,6,7].includes(W)&&E===0);
  if(actual!==expected)smallFiberCounterexamples.push({W,E,ell,T,actual,expected});
 }
 for(const z of [1,10,2,11,3,12])for(let q=0;q<=18;q++)for(let m=0;m<128;m++){
  const [delta,g,h,theta,r,s,ell]=Array.from({length:7},(_,i)=>(m>>i)&1);
  const d=Math.floor((q+delta)/10),y=(z+d)%10+(q+Math.floor(z/10))%10;
  const cl=z<=3?z:z-9,v=6+cl,f=Math.floor((y+g)/10);
  if((cl===1&&f!==1)||(cl===3&&f!==0))continue;
  const U=(y+g)%10+(y+Math.floor((v+1)/10))%10,V=(v+f)%10+(v+1)%10;
  const J=Math.floor((U+h)/10),X=(V+J)%10+(U+Math.floor(V/10))%10;
  const B=3+Math.floor((V+J)/10)+V%10,l=Math.floor((X+theta)/10),W=2*(B-10)+l;
  const U12=(X+theta)%10+(X+1)%10,J12=Math.floor((U12+r)/10);
  const C=W+J12+U12%10,E=Math.floor((C+s)/10);
  const T=1+Math.floor((2*W+E+ell)/10)+(2*W+E)%10;
  if([d,f,J,l,J12,E].some(x=>x<0||x>1)||[y,v,U,V,X,B,W,U12,C,2*W+E,T].some(x=>x<0||x>18)||B<10||B>13||W>7){boundsViolations.push({z,q,m,B,W,C});continue;}
  if(![2,4,6].includes(T))continue;
  rows.push({z,q,delta,d,y,g,v,f,h,U,V,J,X,B,theta,l,W,U12,r,J12,C,s,E,ell,T});
 }
 return {status:"COMPUTATIONAL_NECESSARY_SCALAR_PROJECTION_ONLY_UNFORMALIZED",assessed:14592,rows,boundsViolations,smallFiberCounterexamples};
}
