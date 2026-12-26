/* Bounded inverses for one fixed numeral or one fixed paired row.
   This does not enumerate widths, prefixes, or a uniform state invariant. */
function fixedSixIncomingChecks(data) {
  const N=BigInt(data.numbers[0]), s=data.rows[0], L=s.length;
  const value=d=>d.reduce((z,x,i)=>z+BigInt(x)*10n**BigInt(i),0n);
  const digits=n=>n.toString().split("").reverse().map(Number);
  const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
  const paired=d=>d.map((x,i)=>x+d[d.length-1-i]);
  const normalize=q=>{let c=0;const ds=[],cs=[0];for(const x of q){ds.push((x+c)%10);c=Math.floor((x+c)/10);cs.push(c);}if(c)ds.push(c);return {digits:ds,number:value(ds).toString(),carry:cs,terminal:c};};
  const realize=q=>{const d=Array(q.length).fill(0);for(let i=0;i<Math.ceil(q.length/2);i++){const j=q.length-1-i;if(i===j){if(q[i]%2)throw Error("odd centre");d[i]=q[i]/2;}else{d[i]=Math.floor(q[i]/2);d[j]=q[i]-d[i];}}if(!d[d.length-1]){if(!q[0])throw Error("zero head");d[d.length-1]=1;d[0]=q[0]-1;}return d;};
  const full=half=>half.concat(half.slice(0,L%2? -1:undefined).reverse());
  function inverseNumeric(){
    const target=digits(N);let current=new Map([["0/0",{lo:0,hi:0,half:[]}]]);const counts=[1];
    for(let i=0;i<Math.floor(L/2);i++){
      const next=new Map();for(const z of current.values())for(let nl=0;nl<2;nl++)for(let nh=0;nh<2;nh++){
        const x=target[i]+10*nl-z.lo,y=target[L-1-i]+10*z.hi-nh;
        if(x!==y||x<0||x>18||(i===0&&x===0))continue;
        const key=nl+"/"+nh;if(!next.has(key))next.set(key,{lo:nl,hi:nh,half:z.half.concat(x)});
      }current=next;counts.push(current.size);
    }
    for(const z of current.values()){
      const x=target[Math.floor(L/2)]+10*z.hi-z.lo;
      if(x<0||x>18||x%2)continue;const q=full(z.half.concat(x)),d=realize(q),n=value(d);
      if(n+reverse(n)!==N||JSON.stringify(paired(d))!==JSON.stringify(q))throw Error("numeric inverse");
      return {exists:true,counts,source_number:n.toString(),source_digits:d,source_row:q,source_mod11:Number(n%11n),source_mod9:Number(n%9n),clock:normalize(q).terminal,target:N.toString()};
    }return {exists:false,counts,target:N.toString(),complete_for_this_fixed_odd_width:true};
  }
  function inverseRow(){
    let current=new Map([["0/0",{lo:0,hi:0,half:[]}]]);const counts=[1],frontiers=[];
    for(let i=0;i<=Math.floor(L/2);i++){
      const centre=i===Math.floor(L/2),next=new Map(),candidates=[],from=[...current.values()];
      for(const z of current.values())for(let x=0;x<=18;x++)for(let nh=0;nh<2;nh++){
        const nl=Math.floor((x+z.lo)/10);
        if(z.hi!==Math.floor((x+nh)/10)||(x+z.lo)%10+(x+nh)%10!==s[i]||(i===0&&x===0))continue;
        const allowed=!centre||(x%2===0&&nl===z.hi&&nh===z.lo);
        candidates.push({from:[z.lo,z.hi],coefficient:x,next:[nl,nh],allowed,parity:x%2,crossing:nl===z.hi&&nh===z.lo});
        if(!allowed)continue;
        const key=nl+"/"+nh;if(!next.has(key))next.set(key,{lo:nl,hi:nh,half:z.half.concat(x)});
      }
      current=next;counts.push(current.size);frontiers.push({i,target:s[i],centre,from,candidates,to:[...next.values()]});
    }
    for(const z of current.values()){
      const q=full(z.half),d=realize(q),n=value(d),nr=normalize(q),reached=BigInt(nr.number);
      if(n+reverse(n)!==reached||JSON.stringify(paired(nr.digits))!==JSON.stringify(s)||reached+reverse(reached)!==BigInt(data.numbers[1]))throw Error("same-row inverse");
      return {exists:true,counts,frontiers,source_number:n.toString(),source_digits:d,source_row:q,source_mod11:Number(n%11n),source_mod9:Number(n%9n),clock:nr.terminal,reached_number:reached.toString(),reached_digits:nr.digits,reached_row:paired(nr.digits),reached_mod11:Number(reached%11n),reached_mod9:Number(reached%9n),same_downstream_number:data.numbers[1]};
    }return {exists:false,counts,frontiers,final_rejected_cells:frontiers[frontiers.length-1].candidates,complete_for_this_fixed_s_row:true};
  }
  return {schema:"p196-fixed-six-row-older-incoming-check-v1",status:"COMPUTATIONAL_ONLY",fixed_width:L,source_s_head:s[0],numeric_seed:N.toString(),fixed_numeric:inverseNumeric(),same_s_row:inverseRow(),growing_numeric_preimage_impossible:N.toString()[0]!=="1",scope:"Two complete bounded inverse problems for this fixed odd55-column object only; no uniform exclusion or actual196 occurrence claim."};
}
