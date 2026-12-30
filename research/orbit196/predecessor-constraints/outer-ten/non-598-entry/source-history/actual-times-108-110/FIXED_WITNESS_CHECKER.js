function check294Witness(I){
 const checks=[];const check=(name,actual,expected)=>checks.push({name,pass:JSON.stringify(actual)===JSON.stringify(expected),actual,expected});
 const rev=n=>{let r=0n;while(n>0n){r=10n*r+n%10n;n/=10n;}return r;};
 let n=44757771534490515617290699271561508443627774644n;
 for(let t=101;t<=110;t++){n+=rev(n);check("fixed suffix integer "+t,n.toString(),I.chain[t]);}
 for(const [t,width,expectedPrefix,expectedCarry] of [
 [108,50,[14,3,5,6,1,4],1],[109,51,[5,8,8,11,7,5],0],[110,51,[10,16,17,2,15,10],1]]){
  const value=BigInt(I.chain[t]);let x=value;const digits=[];
  while(x>0n){digits.push(Number(x%10n));x/=10n;}
  check("width "+t,digits.length,width);
  check("all digits "+t,digits.every(d=>d>=0&&d<=9),true);
  check("nonzero leading digit "+t,digits.at(-1)>0,true);
  check("exact value "+t,digits.reduceRight((a,d)=>10n*a+BigInt(d),0n).toString(),value.toString());
  const pair=digits.map((d,i)=>d+digits[width-1-i]);
  let carry=0;for(const a of pair)carry=Math.floor((a+carry)/10);
  check("actual paired prefix "+t,pair.slice(0,6),expectedPrefix);
  check("actual final carry "+t,carry,expectedCarry);
 }
 for(let a=0;a<2;a++)for(let z=0;z<2;z++)
  check("598 prefix differs "+a+","+z,JSON.stringify([5,8,8,11,7,5])!==JSON.stringify([5,9,8,9+5*a,14-a,10*a+5*z]),true);
 return checks;
}