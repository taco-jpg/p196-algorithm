function inspectJointPrefix53to61(leftRows) {
  const norm=(xs,c)=>{const digits=[];for(const x of xs){digits.push((x+c)%10);c=Math.floor((x+c)/10);}return[digits,c];};
  const row=t=>leftRows[t%8], cut=t=>Math.floor((t+3)/4), advance=t=>t%4===0?1:0;
  const low=(t,j)=>{const a=row(t),c=norm(a.concat(a),0)[1];return norm(a.slice(0,j%20),c)[1];};
  const high=(t,j)=>{const a=row(t),b=[...a].reverse(),c=norm(b.concat(b),0)[1];return norm(a.slice(j%20).reverse(),c)[1];};
  const hd=(t,j)=>(row(t)[j%20]+high(t,j+1))%10;
  const heads=t=>t%80===25?[6,8]:t%80===26?[12,17]:t%80===27?[9,14]:t%80===45?[4,9]:[row(t)[cut(t)%20]];
  const next=(t,a,c)=>{
    if(!a.length||a.some(x=>x<0||x>18)||c<0||c>1)return null;
    const lo=norm(a,low(t,cut(t)))[0],hi0=norm([...a].reverse(),c);
    if(hi0[1]!==high(t,cut(t)))return null;
    const hi=hi0[0].reverse(),raw=a.map((_,i)=>lo[i]+(t%2===1?hi[i]:i===0?hd(t,cut(t)+19):hi[i-1]));
    if(advance(t)&&raw[0]!==row((t+1)%240)[cut(t)%20])return null;
    const out=raw.slice(advance(t));if(out.some(x=>x<0||x>18))return null;
    if(out.length&&!heads(t+1).includes(out[0]))return null;return out;
  };
  return [53,133,213].map(start=>{
    let states=[10,14].flatMap(y=>Array.from({length:19},(_,z)=>({word:[12,y,z],root:[y,z],carries:[],words:[[12,y,z]]})));
    const layers=[{time:start,unique_root_prefixes:states.length}];let attempts=0;
    for(let t=start;t<start+8;t++){
      const after=new Map();for(const s of states)for(const c of [0,1]){
        attempts++;const p=next(t,s.word,c);const key=s.root.join(",")+"|"+(p??[]).join(",");
        if(p&&!after.has(key))after.set(key,{word:p,root:s.root,carries:s.carries.concat(c),words:s.words.concat([p])});
      }states=[...after.values()];layers.push({time:t+1,unique_root_prefixes:states.length});
    }
    const surviving_pairs=[...new Map(states.map(s=>[s.root.join(","),s.root])).values()].sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    return {start,scope:"Original eight-edge shared prefix relaxation, second initially10 or14; representative carries are NOT unique",layers,transition_attempts:attempts,surviving_pairs,representative_witnesses:states};
  });
}