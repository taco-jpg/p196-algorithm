// Forward full-row completion probe; seeds are ONLY the saved64 raw prefixes.
// This is not an inverse enumerator or an orbit test.
// A state stores actual incoming low/high carries for G,R,P plus G's delayed digit.
const R=[1,7,7,8,14,14,9],P=[2,14,14,17,9,9,9],C=[5,9,10,15,9,9,9];
function decode(s){return[s&1,(s>>1)&1,(s>>2)&1,(s>>3)&1,(s>>4)&1,(s>>5)&1,Math.floor(s/64)];}
function transitions(state,g){
 const[a,b,c,d,e,f,D]=decode(state),out=[];
 for(let B=0;B<2;B++){
  if(Math.floor((g+B)/10)!==b)continue;
  const r=(g+a)%10+D,A=Math.floor((g+a)/10),N=(g+B)%10;
  for(let E=0;E<2;E++){
   if(Math.floor((r+E)/10)!==d)continue;
   const p=(r+c)%10+(r+E)%10,Q=Math.floor((r+c)/10);
   for(let F=0;F<2;F++){
    if(Math.floor((p+F)/10)!==f)continue;
    const current=(p+e)%10+(p+F)%10,T=Math.floor((p+e)/10);
    out.push({state:A+2*B+4*Q+8*E+16*T+32*F+64*N,g,r,p,current});
   }
  }
 }return out;
}
function seed(raw){
 const reached=new Map();
 raw.forEach((w,index)=>{
  let layer=new Map([[66,{state:66,word:[],states:[66],raw_index:index}]]);
  for(let i=0;i<7;i++){
   const next=new Map();
   for(const path of layer.values())for(const z of transitions(path.state,w[i])){
    if(z.r!==R[i]||z.p!==P[i]||z.current!==C[i])continue;
    if(!next.has(z.state))next.set(z.state,{state:z.state,word:path.word.concat(w[i]),states:path.states.concat(z.state),raw_index:index});
   }layer=next;
  }
  for(const [key,path]of layer)if(!reached.has(key))reached.set(key,path);
 });
 return reached;
}
function evenTerminal(state){
 const[a,b,c,d,e,f,D]=decode(state);
 if(a!==b)return false;
 const r=2*D,p=2*((r+c)%10);
 return d===Math.floor((r+c)/10)&&f===Math.floor((p+e)/10);
}
function step(word){
 let carry=0;const digits=[];
 for(const x of word){digits.push((x+carry)%10);carry=Math.floor((x+carry)/10);}
 if(carry)digits.push(carry);
 return{outer:carry,word:digits.map((x,i)=>x+digits[digits.length-1-i])};
}
function carries(word){const c=[0];for(const x of word)c.push(Math.floor((x+c[c.length-1])/10));return c;}
function solve(raw,value,K,extra){
 if(K%2||K<16)throw Error("even source width>=16 required");
 let layer=seed(raw);const counts=[{processed:7,states:layer.size}];
 for(let i=7;i<K/2;i++){
  const next=new Map();
  for(const path of layer.values())for(let g=0;g<19;g++)for(const z of transitions(path.state,g)){
   if(i===7&&z.r!==value)continue;
   if(extra&&Object.prototype.hasOwnProperty.call(extra,i)&&z.r!==extra[i])continue;
   if(!next.has(z.state))next.set(z.state,{state:z.state,word:path.word.concat(g),states:path.states.concat(z.state),raw_index:path.raw_index});
  }
  layer=next;counts.push({processed:i+1,states:layer.size});
  if(!layer.size)break;
 }
 const end=Array.from(layer.values()).find(p=>p.word.length===K/2&&evenTerminal(p.state));
 if(!end)return{value,K,status:"NO_COMPLETION_AT_THIS_WIDTH",counts,qualification:"Finite width probe only, not an all-width exclusion."};
 const G=end.word.concat(end.word.slice().reverse()),sR=step(G),sP=step(sR.word),sC=step(sP.word),cr=carries(sR.word),cp=carries(sP.word);
 const checks={growing:sR.outer===1,zeroR:sP.outer===0,zeroP:sC.outer===0,Rhead:JSON.stringify(sR.word.slice(0,7))===JSON.stringify(R),Phead:JSON.stringify(sP.word.slice(0,7))===JSON.stringify(P),Chead:JSON.stringify(sC.word.slice(0,7))===JSON.stringify(C),eighth:sR.word[7]===value,cut:cr[7]===1&&cr[sR.word.length-7]===0&&cp[7]===1&&cp[sP.word.length-7]===0};
 return{value,K,status:Object.values(checks).every(Boolean)?"FULL_PHYSICAL_COMPLETION":"INTERNAL_CHECK_FAILED",counts,raw_index:end.raw_index,prefix_states:end.states,G,R:sR.word,P:sP.word,C:sC.word,checks,qualification:"Full admissible symmetric coefficient-row completion only. It is not membership in the actual196 orbit."};
}
return{R,P,C,decode,transitions,seed,evenTerminal,step,carries,solve};
