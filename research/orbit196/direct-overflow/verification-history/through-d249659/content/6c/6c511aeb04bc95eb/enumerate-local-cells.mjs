export function enumerate() {
  const carry=(x,c)=>Math.floor((x+c)/10),digit=(x,c)=>(x+c)%10;
  const grow=(states,y)=>{
    const out=[];
    for(const s of states)for(let x=0;x<=18;x++)for(let z=0;z<2;z++){
      if(carry(s.prev,z)!==s.hi)continue;
      const value=digit(x,s.lo)+digit(s.prev,z);
      if(y!==null&&value!==y)continue;
      out.push({prev:x,lo:carry(x,s.lo),hi:z,source:s.source.concat(x),
        low:s.low.concat(carry(x,s.lo)),far:s.far.concat(z),output:s.output.concat(value)});
    }return out;
  };
  const growing=[];
  for(let b=0;b<2;b++){
    let states=[{prev:11,lo:1,hi:1,source:[],low:[1],far:[1],output:[]}];
    for(const y of [7,7,5+2*b])states=grow(states,y);
    const first_three=states;
    const fourth_relaxation=grow(states,null);
    const terminal=fourth_relaxation.map(s=>({...s,terminal_bits:[0,1].filter(z=>carry(s.prev,z)===s.hi)})).filter(s=>s.terminal_bits.length);
    const max=Math.max(...fourth_relaxation.map(s=>s.output[3]));
    growing.push({b,bound:13+2*b,first_three,fourth_relaxation,terminal,max,
      terminal_max:Math.max(...terminal.map(s=>s.output[3]))});
  }
  const impossible_growing_second=[];
  for(let a=0;a<=18;a++)for(let z=0;z<2;z++)
    if(carry(13,z)===1&&digit(a,1)+digit(13,z)===14)impossible_growing_second.push({a,z});
  let nongrowing=[{low:0,far:0,source:[],lows:[0],fars:[0]}];
  for(const y of [4,14,14,15,15]){
    const out=[];
    for(const s of nongrowing)for(let x=0;x<=18;x++)for(let z=0;z<2;z++)
      if(carry(x,z)===s.far&&digit(x,s.low)+digit(x,z)===y){
        const l=carry(x,s.low);
        out.push({low:l,far:z,source:s.source.concat(x),lows:s.lows.concat(l),fars:s.fars.concat(z)});
      }
    nongrowing=out;
  }
  const bits=[];
  for(let b=0;b<2;b++)for(let e=0;e<2;e++)for(let h=0;h<2;h++){
    const prefix=[4,9+5*e,15-e,1+4*b+10*e,10*b+Math.floor((3+9*h-e)/2)];
    bits.push({b,e,h,sum:b+e+h,retained:b+e+h<=2,prefix,excluded_head:JSON.stringify(prefix)===JSON.stringify([4,14,14,15,15])});
  }
  return {schema:"p196.low16840.direct_bit.independent_scalar.v1",growing,impossible_growing_second,nongrowing,bits,
    qualification:"Exact finite local carry equations only. The growing relaxation omits the final existential carry condition; the separately recorded terminal subset imposes it. Neither is a full reflected-word lift or actual orbit occurrence. The accepted actual277 predecessor theorem is not recomputed.",
    native_actions:0,accepted_provider_replays:0};
}
