function verifyEarlierIncomingPeer(source,control,data) {
  const identical=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  const literal=(text,name)=>{
    const match=text.match(new RegExp("def "+name+" : Nat → Nat\\n([\\s\\S]*?)(?=\\n\\n)"));
    if(!match)throw Error("Literal missing "+name);
    const entries=[...match[1].matchAll(/\| (\d+) => (\d+)/g)].map(x=>[Number(x[1]),Number(x[2])]);
    if(entries.some((x,i)=>x[0]!==i)||!match[1].includes("| _ => 0"))throw Error("Literal layout "+name);
    return entries.map(x=>x[1]);
  };
  const s=literal(source,"earlierControlS"),seedDigits=literal(source,"earlierSeedDigits"),r=literal(control,"residualR");
  const numeral=digits=>digits.reduceRight((v,d)=>10n*v+BigInt(d),0n);
  const reverse=n=>BigInt(String(n).split("").reverse().join(""));
  const step=n=>n+reverse(n);
  const pair=d=>d.map((x,i)=>x+d[d.length-1-i]);
  const physical=a=>{
    let carry=0;const cuts=[0],digits=[];
    for(const x of a){const n=x+carry;digits.push(n%10);carry=Math.floor(n/10);cuts.push(carry);}
    const extended=carry?[...digits,carry]:digits;
    return {cuts,digits,clock:carry,width:extended.length,next:pair(extended)};
  };
  const admissible=a=>a.length>0&&a[0]>0&&a.every((x,i)=>Number.isInteger(x)&&0<=x&&x<=18&&x===a[a.length-1-i]&&(2*i+1!==a.length||x%2===0));
  const canonical=(n,ds)=>ds.length>0&&ds.every(d=>Number.isInteger(d)&&0<=d&&d<=9)&&ds.at(-1)>0&&numeral(ds)===n;
  const se=physical(s),re=physical(r),S=s.length,R=r.length,seed=209289607901n,reached=318996590803n,old=519999290701n,merged=627092290616n;
  const profile=r[0]===6&&r[1]===1&&r[2]===16&&identical(re.cuts.slice(1,5),[0,0,1,1])&&identical([re.cuts[R-1],re.cuts[R-2],re.cuts[R-3]],[0,1,1])&&((r[3]===9&&re.cuts[R-4]===1)||(r[3]===14&&re.cuts[R-4]===0));
  const outer=(se.clock===0&&S===R&&s[0]===3&&se.cuts[1]===0&&se.cuts[S-1]===0)||(se.clock===1&&R===S+1&&s[0]===15&&se.cuts[1]===1);
  const incoming=se.clock===0&&se.width===S&&S===R&&identical(s.slice(0,3),[3,0,18])&&identical(se.cuts.slice(1,4),[0,0,1])&&identical([se.cuts[S-1],se.cuts[S-2],se.cuts[S-3]],[0,1,0])&&((r[3]===9&&s[3]===4&&se.cuts[4]===0&&se.cuts[S-4]===0)||(r[3]===9&&s[3]===9&&se.cuts[4]===1&&se.cuts[S-4]===0)||(r[3]===14&&s[3]===6&&se.cuts[4]===0&&se.cuts[S-4]===1));
  const fields=[
    ["Admissible12",S===12&&admissible(s)],["terminal0",se.clock===0],["nextWidth12",se.width===12],["full_s_to_r",identical(se.next,r)],
    ["r_profile",profile],["outer_profile",outer],["incoming_profile",incoming],["weighted_value",numeral(s)===reached],
    ["weighted_mod11",numeral(s)%11n===0n],["weighted_mod3",numeral(s)%3n===1n],["canonical_reached",canonical(reached,se.digits)],
    ["reached_pair_is_r",identical(pair(se.digits),r)],["reached_step",step(reached)===merged],["reached_not_old",reached!==old],
    ["canonical_seed",canonical(seed,seedDigits)],["seed_pair_is_s",identical(pair(seedDigits),s)],["seed_step",step(seed)===reached],
    ["seed_mod11",seed%11n===0n],["seed_mod3",seed%3n===2n]
  ].map(([field,pass],i)=>({number:i+1,field,pass}));
  if(fields.some(x=>!x.pass))throw Error("Control field failure");
  const cell=(low,high,y)=>{const out=[];for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){const u=Math.floor((x+low)/10);if(high===Math.floor((x+z)/10)&&y===(x+low)%10+(x+z)%10)out.push({x,u,z});}return out;};
  const local=[
    {input:[0,0,6],solutions:cell(0,0,6)}, {input:[0,0,1],solutions:cell(0,0,1)}, {input:[0,1,16],solutions:cell(0,1,16)},
    {input:[1,0,9],solutions:cell(1,0,9)},{input:[1,0,14],solutions:cell(1,0,14)},
    {input:[0,0,12],solutions:cell(0,0,12)},{input:[0,0,3],solutions:cell(0,0,3)},
    {input:[0,1,4],solutions:cell(0,1,4)},{input:[1,0,0],solutions:cell(1,0,0)},
    {input:[0,1,13],solutions:cell(0,1,13)},{input:[1,1,0],solutions:cell(1,1,0)},{input:[1,1,9],solutions:cell(1,1,9)}
  ];
  function growingStart(y){const states=[];for(let x=1;x<=18;x++)for(let z=0;z<=1;z++)if(Math.floor((x+z)/10)===1&&x%10+1===y)states.push({coeff:[x],low:[0,Math.floor(x/10)],high:[1,z]});return states;}
  function advance(states,y,growing){const out=[];for(const st of states)for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){const l=st.low.at(-1),h=st.high.at(-1);if(Math.floor((x+z)/10)!==h)continue;const digit=(x+l)%10,reflected=growing?(st.coeff.at(-1)+h)%10:(x+z)%10;if(digit+reflected!==y)continue;out.push({coeff:[...st.coeff,x],low:[...st.low,Math.floor((x+l)/10)],high:[...st.high,z]});}return out;}
  let hStates=growingStart(3);for(const y of[6,7,4])hStates=advance(hStates,y,true);
  const normalize=xs=>xs.map(x=>JSON.stringify([x.coeff,x.low,x.high])).sort();
  const oldH=data.input.hGrowing3674States.map(x=>({coeff:x.coeff,low:x.cuts,high:x.reflected}));
  if(!identical(normalize(hStates),normalize(oldH)))throw Error("Ten h-state input mismatch");
  const correspondences=hStates.map(h=>{let rr=[{coeff:[],low:[0],high:[0]}];for(const y of h.coeff)rr=advance(rr,y,false);return{h,r:rr};});
  const joined=correspondences.flatMap(x=>x.r.map(r=>({h:x.h,r})));
  const g6=growingStart(6),g61=advance(g6,1,true);
  const fourthGrowing=[];
  for(const previous of[4,13])for(let x=0;x<=18;x++)for(let h=0;h<=1;h++)for(let z=0;z<=1;z++){const l=previous===4?0:1;if(h===Math.floor((x+z)/10)&&(x+l)%10+(previous+h)%10===4)fourthGrowing.push({previous,x,l,h,z,u:Math.floor((x+l)/10)});}
  const sequence=data.input.sequence.map(BigInt),trajectory=sequence.map((n,i)=>({n:String(n),reverse:String(reverse(n)),step:String(step(n)),mod11:Number(n%11n),mod3:Number(n%3n),edge_exact:i===sequence.length-1||step(n)===sequence[i+1]}));
  if(trajectory.some(x=>!x.edge_exact||x.mod11!==0||x.mod3===0))throw Error("Sequence mismatch");
  return {
    schema:"p196-earlier-incoming-independent-arithmetic-v1",literal_arrays:{s,r,seedDigits},
    literal_data_exact:identical(s,data.input.s)&&identical(r,data.input.r)&&identical(seedDigits,data.input.seedDigits),
    source_edge:se,residual_edge:re,fields,local_cells:local,growing_outer6:g6,growing_6_1:g61,h_fourth_cases:fourthGrowing,
    complete_h_state_count:hStates.length,complete_h_states:hStates,h_input_exact:true,
    h_to_r:correspondences,local_r_alternatives:joined.length,r1_one:joined.filter(x=>x.r.coeff[1]===1).length,r1_six:joined.filter(x=>x.r.coeff[1]===6).length,
    trajectory,distinct_seed_merge:{earlier:String(seed),reached:String(reached),old:String(old),merged:String(merged),earlier_step:String(step(seed)),old_step:String(step(old)),reached_step:String(step(reached)),earlier_does_not_step_to_old:step(seed)!==old},
    scope:"Bounded local-cell verification and literal arithmetic only; no finite full-word inverse search, Lean execution, or actual196 assertion."
  };
}
