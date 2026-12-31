 const low=w=>{const a=[0];for(const x of w)a.push(Math.floor((x+a.at(-1))/10));return a;};
 const all=[];for(let x=0;x<=18;x++)for(let h=0;h<=1;h++)if([0,1].some(k=>Math.floor((x+k)/10)===h))all.push({x,h});
 const key=s=>s.x*2+s.h,wordKey=w=>w.join(",");
 function lift(source,target,allowed){
  const g=source[0]===9?(target[0]===10?1:target[0]===18?0:-1):source[0]>=10?1:0;
  if(g<0)throw Error("outer9 does not select a mode");
  const l=low(source),out=new Map();
  for(const state of all)for(let k=0;k<2;k++){
   if(Math.floor((state.x+k)/10)!==state.h)continue;
   const image6=g?(source[6]+l[6])%10+(source[5]+Math.floor((source[6]+state.h)/10))%10:(source[6]+l[6])%10+(source[6]+state.h)%10;
   if(image6!==target[6])continue;
   const image7=g?(state.x+l[7])%10+(source[6]+state.h)%10:(state.x+l[7])%10+(state.x+k)%10;
   if(allowed.some(t=>t.x===image7))out.set(key(state),state);
  }
  return [...out.values()];
 }
