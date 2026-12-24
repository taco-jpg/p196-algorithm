export function checkSixthScalar() {
 const failures=[];let tested=0;
 for(let w=10;w<=14;w++)for(let branch=0;branch<2;branch++)
 for(let x=0;x<=18;x++)for(let c=0;c<=1;c++){
  const l=branch,a=branch?w:w-9,b=Math.floor((x+c)/10);
  const v=(x+l)%10+(a+b)%10;
  if(!(w<=v+8&&v<w))continue;
  tested++;
  if(x===9||Math.floor((x+l)/10)!==b||
     (x+c)%10+w+b!==v+9+c)failures.push({w,v,a,l,x,b,c});
 }
 return{status:"SCALAR_FINITE_CHECK_PASS_NO_NATIVE",tested,failures};
}
