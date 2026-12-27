"use strict";
function joinOlderEight(input,forward){
 const div=n=>Math.floor(n/10),ng=(q,l,b,bn)=>2*q+l+bn-10*(div(q+l)+b);
 const rows=[],counts=[],bits=[0,1],range=Array.from({length:19},(_,i)=>i);
 for(const st of input.seventh_states){
  let count=0;
  for(const xb7 of bits)for(const x8 of range)for(const xb9 of bits){
   const x7=st.X_base7+9*xb7,xl8=xb7,xb8=div(x8+xb9),xl9=div(x8+xl8);
   const w8=x8+x7+xl8+xb8-10*(xl9+xb7);if(w8<0||w8>18)continue;
   for(const wb9 of bits){
    if(div(w8+wb9)!==st.back8[0])continue;
    const v8=ng(w8,st.low8[0],st.back8[0],wb9);if(v8<0||v8>18)continue;
    for(const vb9 of bits){
     if(div(v8+vb9)!==st.back8[1])continue;
     const s8=ng(v8,st.low8[1],st.back8[1],vb9);if(s8<0||s8>18)continue;
     for(const sb9 of bits){
      if(div(s8+sb9)!==st.back8[2])continue;
      const m8=ng(s8,st.low8[2],st.back8[2],sb9);if(m8<0||m8>18)continue;
      for(const mb9 of bits){
       const ml8=st.M7===12?1:0,mb8=div(m8+mb9),ml9=div(m8+ml8);
       const k8=m8+st.M7+ml8+mb8-10*(ml9+ml8);if(k8<0||k8>18)continue;
       for(const kb9 of bits){
        if(div(k8+kb9)!==0)continue;const j8=ng(k8,0,0,kb9);if(j8<0||j8>18)continue;
        for(const jb9 of bits){
         if(div(j8+jb9)!==1)continue;const c8=ng(j8,1,1,jb9);if(c8<0||c8>18)continue;
         for(const cb9 of bits){
          if(div(c8+cb9)!==0)continue;const b8=ng(c8,0,0,cb9);if(b8<0||b8>18)continue;
          for(const delta of bits)for(const bb9 of bits){
           if(div(b8+bb9)!==delta)continue;const f8=ng(b8,1,delta,bb9);if(f8<0||f8>18)continue;
           count++;rows.push({M6:st.M6,M7:st.M7,F7:10+delta,
            column7:[x7,...st.WVS7,st.M7,6,13,7,15,10+delta],
            column8:[x8,w8,v8,s8,m8,k8,j8,c8,b8,f8],
            low8:[xl8,...st.low8,ml8,0,1,0,1,1],
            low9:[xl9,div(w8+st.low8[0]),div(v8+st.low8[1]),div(s8+st.low8[2]),ml9,div(k8),div(j8+1),div(c8),div(b8+1),div(f8+1)],
            back8:[xb8,...st.back8,mb8,0,1,0,delta],
            back9:[xb9,wb9,vb9,sb9,mb9,kb9,jb9,cb9,bb9]});
          }
         }
        }
       }
      }
     }
    }
   }
  }
  counts.push({M6:st.M6,M7:st.M7,paths:count});
 }
 const set=a=>[...new Set(a)].sort((a,b)=>a-b),groups=[];
 for(const [F7,Q7]of input.pairs){
  const fs=forward.all_surviving_carry_windows.filter(x=>x.exit===F7&&x.column7[6]===Q7),older=rows.filter(x=>x.F7===F7);
  const allowed=new Set(older.map(x=>x.column8[9])),survive=fs.filter(x=>allowed.has(x.F8));
  const byF8=set(survive.map(x=>x.F8)).map(F8=>({F8,forward_windows:survive.filter(x=>x.F8===F8).length,
    older_paths:older.filter(x=>x.column8[9]===F8).length,older_profiles:[...new Set(older.filter(x=>x.column8[9]===F8).map(x=>JSON.stringify([x.M6,x.M7,...x.column8.slice(1,9)])))].map(x=>JSON.parse(x))}));
  groups.push({F7,Q7,old_forward_windows:fs.length,joined_forward_windows:survive.length,eliminatedF8:set(fs.map(x=>x.F8)).filter(x=>!allowed.has(x)),byF8});
 }
 return {schema:"p196-ten-eleven-older-eight-join-v1",status:"DATA_ONLY_NECESSARY_LOCAL_JOIN",names:["X","W","V","S_old","M","K","J","C","B","F"],
  seventh_states:input.seventh_states,counts,rows,groups,
  qualification:"The four explicit older seventh profiles are necessary rows derived from the held actual group3 columns. This checks only the eighth balance join; exposed later bits and symmetry/finite realization remain unproved. The frozen forward column8 producer is not executed.",
  native_stages:0};
}