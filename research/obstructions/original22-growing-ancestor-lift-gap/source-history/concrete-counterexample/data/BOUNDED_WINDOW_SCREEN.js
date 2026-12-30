function boundedOriginal22WindowScreen() {
  const carry=q=>{const c=[0];for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));return c;};
  const advance=q=>{const c=carry(q),digits=q.map((x,i)=>(x+c[i])%10);if(c[q.length]!==0)digits.push(c[q.length]);return digits.map((x,i)=>x+digits[digits.length-1-i]);};
  const admissible=q=>q.length>0&&q[0]>0&&q.every((x,i)=>Number.isInteger(x)&&x>=0&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0));
  const rawExit=(rows,cs,W,j)=>{
    const [P,U,T,R,Q]=rows,L=W+1,base=P[j],a=cs[1][L-(j+1)],b=cs[2][L-(j+1)],c=cs[3][L-(j+1)];
    if(!(j+1<W&&[0,1,2,4].includes(base)&&P[j]===base+9*cs[0][W-j]&&cs[0][j+1]===cs[0][W-j]&&cs[0][j+1]===0&&cs[0][W-j]===0&&U[j]===base+10))return false;
    if(!(cs[1][j]===0&&cs[2][j]===1&&cs[3][j]===0&&cs[1][L-j]===1&&cs[2][L-j]===0&&cs[3][L-j]===0&&a<=1&&b<=1&&c<=1))return false;
    if(!(T[j]===U[j]%10+(U[j]+a)%10&&R[j]===(T[j]+1)%10+(T[j]+b)%10&&Q[j]===R[j]%10+(R[j]+c)%10&&Math.floor((U[j]+a)/10)===1&&Math.floor((T[j]+b)/10)===0&&Math.floor((R[j]+c)/10)===0&&cs[1][j+1]===1&&cs[3][j+1]===0))return false;
    if(base<=1)return T[j]+20===2*U[j]+a&&R[j]===2*T[j]+1+b&&Q[j]+78===8*U[j]+4*a+2*b+c&&cs[2][j+1]===0;
    if(base===2)return U[j]===12&&T[j]===4&&R[j]===9&&Q[j]===18&&a===0&&b===0&&c===0&&cs[2][j+1]===0;
    return U[j]===14&&T[j]===9&&R[j]===9&&Q[j]===18&&a===1&&b===0&&c===0&&cs[2][j+1]===1;
  };
  const realize=q=>{const d=Array(q.length).fill(0);for(let i=0;i<Math.ceil(q.length/2);i++){let j=q.length-1-i;if(i===j)d[i]=q[i]/2;else{d[i]=Math.min(9,q[i]);d[j]=q[i]-d[i];}}return d.reduce((sum,x,i)=>sum+BigInt(x)*10n**BigInt(i),0n);};
  const reverse=n=>BigInt(n.toString().split("").reverse().join("")), pal=n=>reverse(n)===n;
  const stats=[],examples=[],exitExamples=[];
  for(let W=2;W<=9;W++){
    const row={W,total:0,admissible_checked:0,carry_window_matches:0,small_D_matches:0,original22_exit_matches:0,full_selected_family_guard_matches:0};
    const q=Array(W).fill(0);q[0]=q[W-1]=10;
    const visit=(p)=>{
      row.total++;if(!admissible(p))throw Error("initial admissibility");row.admissible_checked++;
      const rows=[p.slice()],cs=[];for(let t=0;t<7;t++){cs.push(carry(rows[t]));rows.push(advance(rows[t]));}
      cs.push(carry(rows[7]));
      const flags=cs.slice(0,7).map((c,t)=>c[rows[t].length]);
      if(JSON.stringify(flags)!==JSON.stringify([1,0,0,0,1,0,0]))return;
      row.carry_window_matches++;
      if(!rows[7].every(x=>x<=9))return;
      row.small_D_matches++;
      if(!rows.every(admissible))throw Error("successor admissibility");
      const seed=realize(p),orbit=[seed];for(let t=0;t<8;t++)orbit.push(orbit[t]+reverse(orbit[t]));
      if(!pal(orbit[8]))throw Error("eight-step representation");
      const matches=[];
      for(let j=1;j+1<W;j++)if(rawExit(rows,cs,W,j)){
        matches.push({finish:j-1,exit:j,base:p[j]});row.original22_exit_matches++;
        const i=j-1,Q=rows[4],U=rows[1],fullGuard=p[j]===1&&Q[j]===11&&U[j+1]===9&&Q[i+4]===15&&U[i+5]===5&&Q[i+5]!==0;
        if(fullGuard)row.full_selected_family_guard_matches++;
      }
      const sample={W,P:p.slice(),rows,carry_flags:flags,seed:seed.toString(),orbit:orbit.map(x=>x.toString()),first_palindrome_index:orbit.findIndex(pal),raw_exits:matches};
      if(examples.length<8)examples.push(sample);
      if(matches.length&&exitExamples.length<8)exitExamples.push(sample);
    };
    const fill=i=>{if(i>=Math.ceil(W/2)){visit(q);return;}const center=i===W-1-i;for(let a=0;a<=18;a+=center?2:1){q[i]=q[W-1-i]=a;fill(i+1);}};
    fill(1);stats.push(row);
  }
  return {scope:"All admissible symmetric P rows with P0=10 and width2..9; complete finite half-word enumeration, including even centers. Seven exact successor row updates, no trajectory membership assumption.",stats,examples,exitExamples,actual196_claim:false,absence_claim:"Only the stated finite domain is searched. No unbounded absence or kernel acceptance is inferred.",integer_arithmetic:"All row/carry entries stay exact small integers. Reconstructed integer seeds and complete reverse-add orbits use BigInt."};
}
