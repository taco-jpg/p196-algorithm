function audit(){
 const ten=p=>10n**BigInt(p), rev=(n,p)=>BigInt(n.toString().padStart(p,"0").split("").reverse().join(""));
 const base=[
 [5,61623n,4950n,-29525n],[6,119031n,-110n,3091n],[6,309331n,98890n,-965998n],[6,509762n,87780n,-832095n],[7,1019524n,65560n,-564190n],[7,1204874n,-378840n,3694911n],[7,2399837n,232430n,-2521068n],[7,4798585n,-525250n,4868864n],[7,9487269n,49500n,-272162n],[8,17874549n,-1100n,9355687n],[8,96529939n,988900n,-6096442n]];
 const check=(ok,msg)=>{if(!ok)throw Error(msg)};
 let transitions=0,safety=0,div11=0;
 for(let j=0;j<=100;j++){
  const states=base.map(([p,a,b,c])=>[p+2*j,a*ten(2*j),b*ten(j),c]);
  for(const r of [9+2*j,12+2*j]){
   const x=ten(r);
   for(let t=0;t<states.length;t++){
    const [p,a,b,c]=states[t],d=ten(p),n=a*x*x+b*x+c,m=BigInt(n.toString().split("").reverse().join(""));
    check(n>0n && n.toString().length===2*r+p,"width");
    check(n%11n===0n,"divisibility");div11++;
    check(n!==m,"palindrome");safety++;
    const e=c<0n?1n:0n,f=b<0n?1n:0n,mod=z=>((z%d)+d)%d;
    check(e+f===1n && b!==0n,"opposite sign");
    const u=rev(mod(c),p)+e,v=rev(mod(b-e),p)+f-d*e,w=rev(a-f,p)-d*f;
    check(m===u*x*x+v*x+w,"literal reversal");
    if(t+1<states.length){
     const [q,aa,bb,cc]=states[t+1];
     check(n+m===aa*x*x+bb*x+cc && aa===a+u && bb===b+v && cc===c+w,"actual transition");
     check(q===p+Number(aa-(bb<0n?1n:0n)>=d),"growth");transitions++;
    }
   }
  }
 }
 return {transitions,safety,div11};
}
console.log(audit());
