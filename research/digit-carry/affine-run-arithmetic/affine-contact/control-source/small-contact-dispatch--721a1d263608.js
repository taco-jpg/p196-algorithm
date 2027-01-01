// Complete bounded-residue contact rectangle, symbolic in both nine stocks.
const {affineEngine}=require("../affine-run-existence-20261231/affine_run_checker.js");
const data={"P0":[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9],"W0":[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8],"Wr":[8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6],"Wc":[12,13,0,14,9,7,5,15,6,6,16,8,2,0,8,17,10,12,1,7,5,6,10,5,9,16,14,9,14,18,4,18,5,6,18,0,7,17,10,2,0,13,16,16,9,12,7,6,6,4,10],"A139":[5,2,7,12,0,3,14,15,5,9,0,9,3,4,18,11,9,15,9,10,14,10,5,12,0,13,9,9,17,4,0,3,9,17,13,1,13,1,3,4,11,5,11,9,1,9,3,18,18,1,10,18,12,18,11,10,6,4],"M139":[14,10,6,12,18,8,1,5,13,13,16,4,5,14,9,1,10,1,0,0,16,1,4,14,17,16,12,14,2,8,8,11,9,8,3,8,0,7,3,7,11,16,8,8,16,11,7,3,7,0,8,3,8,9,11,8,8,2,14,12,16,17,14,4,1,16,0,0,1,10,1,9,14,5,5,5,4,0,0,8,9,5,4],"S139":[2,4,7,15,13,2,9,1,9,15,17,13,16,17,2,13,18,16,3,4,8,12,9,9,8,16,6,9,11,3,3,2,16,3,8,1,0,3,3,11],"P1":[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2,9],"W1":[16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17],"W1r":[17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,16],"NA0":[2,11,1,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,14,12,14,12,12,11,14],"NB0":[4,7,6,6,4,6,4,12,12,15,7,7,15,6,18,18,16,14,11,6,4,2,18,7,6,18,4,0,6,4,10,14,12,14,12,12,9,14,2,5,6,18,18,15,9,15,4,1,7,17,17,7,16],"NC0":[16,7,17,17,7,1,4,15,9,15,18,18,6,5,2,14,9,12,12,14,12,14,10,4,6,0,4,18,6,7,18,2,4,6,11,14,16,18,18,6,15,7,7,15,12,12,4,6,4,6,6,7,4],"ND0":[14],"NA2":[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12],"NB2":[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8],"NC2":[8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6,10]};
function smallContacts(E,data){
 const build=(H,Z,U=15,V=15)=>{
 const runs=[];const f=q=>E.append(runs,q,[1n,0n,0n]);const a=(q,c,u,v)=>E.append(runs,q,[BigInt(c),BigInt(u),BigInt(v)]);
 data.P0.forEach(f);a(9,U,1,0);data.W0.forEach(f);a(18,H,0,0);data.Wr.forEach(f);a(9,V,0,1);data.Wc.forEach(f);a(0,Z,0,0);return {runs,center:null};
 };
 const find=(r,i)=>{const s=r.runs.filter(([,l])=>l[i+1]!==0n);if(s.length!==1||s[0][1][i+1]!==1n)throw Error("parameter split");return s[0];};
 const known=(row)=>{
   // Lean Word.center is TWICE the literal middle digit. some 2 is digit 1.
   if(row.center!==1)return null;
   const r={runs:[],center:1};const f=q=>E.append(r.runs,q,[1n,0n,0n]);data.A139.forEach(f);E.append(r.runs,18,[48n,1n,0n]);data.M139.forEach(f);E.append(r.runs,0,[50n,0n,1n]);data.S139.forEach(f);
   if(r.runs.length!==row.runs.length)return null;
   const d=[];
   for(let i=0;i<r.runs.length;i++){const [p,k]=r.runs[i],[q,l]=row.runs[i];if(p!==q||k[1]!==l[1]||k[2]!==l[2])return null;
   const diff=l[0]-k[0];if(k[1]!==0n)d[0]=String(diff);else if(k[2]!==0n)d[1]=String(diff);else if(diff!==0n)return null;}
   return d;
 };
 function run(H,Z){
   let row=build(H,Z),g=0,events=[],prior=[9,9],reason="horizon",ret=null,step=0;
   for(;step<=300;step++){
    const s=[find(row,0),find(row,1)],v=s.map(([q])=>q);
    if(v.some((q,i)=>q!==prior[i])){events.push({time:step,digit:row.center,leanCenter:row.center===null?null:2*row.center,g,stocks:s.map(([q,l])=>[q,String(l[0])])});prior=v;}
    const m=known(row);if(m){ret={time:step,offset:m};reason="known recharge cap";break;}
    if(events.length&&v.every(q=>q!==9)&&step>=events[0].time+24){reason="both born";break;}
    if(step===300)break;
    try{const z=E.advance(row);if(!z.safe){reason="unsafe";break;}g+=Number(z.grow);row=z.row;}catch(e){reason=String(e);break;}
   }
   return {H,Z,step,g,reason,events,ret};
 }
 const rows=[];
 for(let h=13;h<19;h++)for(let z=7;z<26;z++)rows.push(run(h,z));
 for(let z=7;z<10;z++)for(let h=19;h<51;h++)rows.push(run(h,z));
 const reference=rows.find(r=>r.H===13&&r.Z===7);if(reference.ret?.time!==187||String(reference.ret.offset)!=="0,0")throw Error("original source calibration failed");
 return rows;
}
console.log(JSON.stringify(smallContacts(affineEngine(),data),null,2));
