function newNeutralSeventhWidth17(){
  function step(q){
    const carry=[0],digits=[];
    for(const x of q){digits.push((x+carry.at(-1))%10);carry.push(Math.floor((x+carry.at(-1))/10));}
    const top=carry.at(-1),extended=top===0?digits:[...digits,top];
    return {carry,top,next:extended.map((x,i)=>x+extended[extended.length-1-i])};
  }
  const rows=[];
  for(const K of [17])for(let p=0;p<2;p++)for(let a=0;a<2;a++)for(let r=0;r<2;r++){
    const first=[10,6+9*p,1+9*a,7+9*r,2,9,11];
    const centers=Array.from({length:19},(_,x)=>Array.from({length:10},(_,y)=>[x,2*y,x])).flat();
    for(const center of centers){
      const S=[...first,...center,...first.slice().reverse()],s=step(S),R=s.next,rr=step(R),P=rr.next,pp=step(P),current=pp.next,n=R.length;
      rows.push({K,p,a,r,center,S,S_carry:s.carry,R,R_carry:rr.carry,P,P_carry:pp.carry,current,modes:[s.top,rr.top,pp.top],R_far7:rr.carry[n-7],P_far7:pp.carry[n-7],current_seventh:current[6]});
    }
  }
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const checks=[
    {name:"complete1520 seeds",pass:rows.length===1520},
    {name:"allS admissible symmetric with even odd center",pass:rows.every(x=>x.S.length===x.K&&x.S.every((q,i)=>q>=0&&q<=18&&q===x.S[x.K-1-i])&&(x.K%2===0||x.S[Math.floor(x.K/2)]%2===0))},
    {name:"all modesG/NG/NG",pass:rows.every(x=>same(x.modes,[1,0,0]))},
    {name:"all actual-map prefixR",pass:rows.every(x=>same(x.R.slice(0,7),[1,7,7,8,9,12,1]))},
    {name:"all actual-map prefixP",pass:rows.every(x=>same(x.P.slice(0,6),[2,14,14,17,9,4]))},
    {name:"all actual-map prefixcurrent",pass:rows.every(x=>same(x.current.slice(0,6),[5,9,10,15,9,9]))},
    {name:"all original source terminal6 ports",pass:rows.every(x=>x.S_carry[6]===0&&x.S_carry[x.K-6]===1)},
    {name:"no originalcurrent seventh9",pass:rows.every(x=>x.current_seventh!==9)},
    {name:"never both actual far7 bits1",pass:rows.every(x=>!(x.R_far7===1&&x.P_far7===1))}
  ];
  return {schema:"p196-new-neutral-S11-width17-v1",status:"NEW_LOCAL_FORWARD_CHECK_ONLY_NOT_LEAN_OR_ORBIT_EXISTENCE",selected_family:"S=[10,6+9p,1+9a,7+9r,2,9,11],p/a/r bits",complete_widths:[17],seed_cap:1520,counts:[17].map(K=>({K,seeds:rows.filter(x=>x.K===K).length,current_sevenths:[...new Set(rows.filter(x=>x.K===K).map(x=>x.current_seventh))].sort((a,b)=>a-b),both_far7_one:rows.filter(x=>x.K===K&&x.R_far7===1&&x.P_far7===1).length})),checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,rows,original_inverse_or_cell_reexecution:0,native_actions:0};
}
