function run() {
 const div=x=>Math.floor(x/10),mod=x=>x%10,bits=[0,1];
 function ng(head) {
  let states=[{source:[],low:[],far:[],lo:0,hi:0}];
  for(const y of head){
   const next=[];
   for(const st of states)for(let x=0;x<=18;x++)for(const far of bits){
    const low=div(x+st.lo);
    if(div(x+far)===st.hi&&mod(x+st.lo)+mod(x+far)===y)
     next.push({source:[...st.source,x],low:[...st.low,low],far:[...st.far,far],lo:low,hi:far});
   }
   states=next;
  }
  return states.map(({source,low,far})=>({source,low,far}));
 }
 function growing(head) {
  let states=[];
  for(let x=1;x<=18;x++)for(const far of bits){
   const low=div(x);
   if(1+mod(x)===head[0]&&div(x+far)===1)
    states.push({source:[x],low:[low],far:[far],lo:low,hi:far,prev:x});
  }
  for(const y of head.slice(1)){
   const next=[];
   for(const st of states)for(let x=0;x<=18;x++)for(const far of bits){
    const low=div(x+st.lo);
    if(div(x+far)===st.hi&&mod(x+st.lo)+mod(st.prev+st.hi)===y)
      next.push({source:[...st.source,x],low:[...st.low,low],far:[...st.far,far],lo:low,hi:far,prev:x});
   }
   states=next;
  }
  return states.map(({source,low,far})=>({source,low,far}));
 }
 function complete(profile,R,mode) {
  const blank=Array(R).fill(null);
  for(let i=0;i<4;i++){
   for(const j of [i,R-1-i]){
    if(j<0||j>=R)return [];
    if(blank[j]!==null&&blank[j]!==profile.source[i])return [];
    blank[j]=profile.source[i];
   }
  }
  const gaps=blank.map((x,i)=>x===null?i:-1).filter(i=>i>=0),out=[];
  function fill(index,row){
   if(index<gaps.length){
    const j=gaps[index],mirror=R-1-j;
    if(row[j]!==null)return fill(index+1,row);
    for(let x=0;x<=18;x++){
     if(j===mirror&&x%2)continue;
     if(row[mirror]!==null&&row[mirror]!==x)continue;
     const n=row.slice();n[j]=x;n[mirror]=x;fill(index+1,n);
    }
    return;
   }
   if(R%2&&row[(R-1)/2]%2)return;
   const c=[0];for(let i=0;i<R;i++)c.push(div(row[i]+c[i]));
   if(c[R]!==mode)return;
   if(!profile.low.every((x,i)=>x===c[i+1]))return;
   if(!profile.far.every((x,i)=>x===c[R-i-1]))return;
   const digit=row.map((x,i)=>mod(x+c[i]));
   if(mode)digit.push(1);
   const folded=digit.map((x,i)=>x+digit[digit.length-1-i]);
   if(JSON.stringify(folded.slice(0,4))!==JSON.stringify([10,3,11,9]))return;
   out.push({R,q:row,carries:c,output:folded,profile});
  }
  fill(0,blank);return out;
 }
 const nongrowing=ng([10,3,11,9]),grow=growing([10,3,11,9]);
 const expectedG=[];
 for(const a of bits)for(const b of bits)for(const f of bits)
  expectedG.push({source:[9,13,7+9*a,2+9*b],low:[0,1,a,b],far:[1,a,b,f]});
 const norm=xs=>xs.map(x=>JSON.stringify(x)).sort();
 const corners=[];
 for(let R=5;R<=9;R++)for(const [name,profiles,mode]of [["NG",nongrowing,0],["G",grow,1]]){
  const rows=profiles.flatMap(p=>complete(p,R,mode));
  corners.push({mode:name,R,count:rows.length,examples:rows.slice(0,12)});
 }
 const cell=[];
 for(let x=0;x<=18;x++)for(const a of bits)for(const b of bits)
  if(a===div(x+1)&&1===div(x+b)&&9+10*(a+1)===2*x+1+b)cell.push({x,a,b});
 return {
  exact_nongrowing:nongrowing,
  exact_growing:grow,
  nongrowing_match:JSON.stringify(nongrowing)===JSON.stringify([{source:[5,1,15,14],low:[0,0,1,1],far:[0,1,1,0]}]),
  growing_match:JSON.stringify(norm(grow))===JSON.stringify(norm(expectedG)),
  ng_one_one_nine:cell,ng_cell_match:JSON.stringify(cell)===JSON.stringify([{x:14,a:1,b:0}]),
  corners,
  qualifications:"Original bounded carry equations only. Symmetric admissible examples are not actual orbit occurrences. No original transition enumeration, certificate replay or Lean action."
 };
}
return run();