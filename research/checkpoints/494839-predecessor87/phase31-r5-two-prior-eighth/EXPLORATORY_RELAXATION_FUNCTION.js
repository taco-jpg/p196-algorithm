const low = xs => xs.reduce((c,x)=>Math.floor((x+c)/10),0);
const fixed={21:1,25:1,27:0,29:1,31:0,33:1,35:0};
const prefixes={21:[9,5,13,6,8,7,9,0],22:[18,11,6,13,16,15,9,0],23:[16,11,8,10,11,13,5,0],24:[14,3,18,1,4,7,12,0],25:[8,12,10,5,11,10,9],26:[17,5,1,12,3,2,0],27:[14,13,6,4,6,5,2],28:[9,7,13,8,12,10,4],29:[17,11,12,11,4,5],30:[15,4,6,3,9,11],31:[8,10,10,9,13,1],32:[18,1,2,0,7,3],33:[10,3,2,7,10],34:[1,7,4,15,1],35:[6,8,11,10,7]};
const all=[];
for(const branch of [[11,3,13,6,0],[13,7,17,15,1]]){
 const rows=JSON.parse(JSON.stringify(prefixes));for(let i=0;i<4;i++)rows[21+i][rows[21+i].length-1]=branch[i];
 const req={...fixed,23:branch[4]};let states=Array.from({length:19},(_,x)=>({x,history:[],required:null}));const counts=[];
 for(let t=21;t<=35;t++){
  const nxt=[],L=low(rows[t]),prev=rows[t].at(-1);
  for(const st of states)for(let d=0;d<=1;d++){
   if(st.required!==null&&d!==st.required)continue;
   const h=Math.floor((st.x+d)/10);if(req[t]!==undefined&&h!==req[t])continue;
   const y=t%2===1?(st.x+L)%10+(st.x+d)%10:(st.x+L)%10+(prev+h)%10;
   if(y>18)continue;
   let required=null;if(t%2===0&&st.x===9){if(L===1&&d===0)required=1;if(L===0&&d===1)required=0;}
   nxt.push({x:y,required,history:st.history.concat([[t,st.x,d,h,L]])});
  }
  states=nxt;counts.push([t,states.length]);
 }
 all.push({branch,counts,survivors:states});
}
return all;