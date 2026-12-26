function enumerateMirrorEightLocalCarries() {
  const rows=[];
  for(let vn=0;vn<=18;vn++) for(let mask=0;mask<512;mask++) {
    const [gamma,nu,eta,theta,epsilon,rho,xi,beta,delta]=Array.from({length:9},(_,i)=>(mask>>i)&1);
    if(Math.floor((vn+nu)/10)!==gamma)continue;
    const q=vn%10+8+gamma;
    if(q>18||Math.floor((q+eta)/10)!==1)continue;
    const qlow=Math.floor((q+1)/10),p=2*q+1+eta-10*(qlow+1);
    if(p<0||p>18||Math.floor((p+theta)/10)!==beta)continue;
    const plow=Math.floor((p+1)/10),d=2*p+1+theta-10*(plow+beta);
    if(d<0||d>18||Math.floor((d+epsilon)/10)!==delta)continue;
    const dlow=Math.floor((d+1)/10),r=2*d+1+epsilon-10*(dlow+delta),r0=8+2*beta+delta;
    if(r<0||r>18||r0<9||r0>11||Math.floor((r0+rho)/10)!==1||Math.floor((r+xi)/10)!==rho)continue;
    const lowbranch=beta!==0||(delta===1&&rho===1&&plow===0&&dlow===1&&d>=14&&((q===12&&eta===1&&theta===1&&p===6&&d===14&&r===9+epsilon)||(q===13&&p===7+eta&&d===15+2*eta+theta&&r===11+4*eta+2*theta+epsilon)));
    const ninebranch=d!==9||(beta===1&&eta===1&&theta===0&&epsilon===delta&&q===16&&p===14&&plow===1&&dlow===1&&r0===10+delta&&((delta===0&&r===9)||(delta===1&&r===0))&&((gamma===0&&vn===8)||(gamma===1&&vn===17)));
    rows.push({vn,gamma,nu,eta,theta,epsilon,rho,xi,beta,delta,q,p,d,r,r0,qlow,plow,dlow,lowbranch,ninebranch});
  }
  return rows;
}
