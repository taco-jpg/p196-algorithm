// Exact strict-affine forward continuation of asynchronous physical timer faces.
const {affineEngine}=require("../affine-run-existence-20261231/affine_run_checker.js");
const data={"P0":[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9],"W0":[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8],"Wr":[8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6],"Wc":[12,13,0,14,9,7,5,15,6,6,16,8,2,0,8,17,10,12,1,7,5,6,10,5,9,16,14,9,14,18,4,18,5,6,18,0,7,17,10,2,0,13,16,16,9,12,7,6,6,4,10],"A139":[5,2,7,12,0,3,14,15,5,9,0,9,3,4,18,11,9,15,9,10,14,10,5,12,0,13,9,9,17,4,0,3,9,17,13,1,13,1,3,4,11,5,11,9,1,9,3,18,18,1,10,18,12,18,11,10,6,4],"M139":[14,10,6,12,18,8,1,5,13,13,16,4,5,14,9,1,10,1,0,0,16,1,4,14,17,16,12,14,2,8,8,11,9,8,3,8,0,7,3,7,11,16,8,8,16,11,7,3,7,0,8,3,8,9,11,8,8,2,14,12,16,17,14,4,1,16,0,0,1,10,1,9,14,5,5,5,4,0,0,8,9,5,4],"S139":[2,4,7,15,13,2,9,1,9,15,17,13,16,17,2,13,18,16,3,4,8,12,9,9,8,16,6,9,11,3,3,2,16,3,8,1,0,3,3,11],"P1":[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2,9],"W1":[16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17],"W1r":[17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,16],"NA0":[2,11,1,1,11,17,14,3,9,3,0,0,12,13,16,4,9,6,6,4,6,4,8,14,12,18,14,0,12,11,0,16,14,12,7,4,2,0,0,12,3,11,11,3,6,6,14,12,14,12,12,11,14],"NB0":[4,7,6,6,4,6,4,12,12,15,7,7,15,6,18,18,16,14,11,6,4,2,18,7,6,18,4,0,6,4,10,14,12,14,12,12,9,14,2,5,6,18,18,15,9,15,4,1,7,17,17,7,16],"NC0":[16,7,17,17,7,1,4,15,9,15,18,18,6,5,2,14,9,12,12,14,12,14,10,4,6,0,4,18,6,7,18,2,4,6,11,14,16,18,18,6,15,7,7,15,12,12,4,6,4,6,6,7,4],"ND0":[14],"NA2":[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12],"NB2":[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8],"NC2":[8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6,10]};
function contactScout(E,data){
 const mk=(spec,dim=3,center=null)=>{
 const runs=[];const add=(q,l)=>E.append(runs,q,l);for(const s of spec){
 if(Array.isArray(s)){for(const q of s)add(q,[1n,...Array(dim).fill(0n)]);}
 else {const l=[BigInt(s.c),...Array(dim).fill(0n)];if(s.i!==undefined)l[s.i+1]=1n;add(s.q,l);}}
 return {runs,center};};
 const S=(q,c,i)=>({q,c,i});
 const seed=(h,z)=>[data.P0,S(9,320,0),data.W0,h,data.Wr,S(9,320,1),data.Wc,z];
 const inputs=[];
 for(let h=13;h<19;h++)inputs.push({name:`high-first H=${h}`,row:mk(seed(S(18,h),S(0,320,2)))});
 for(let z=7;z<10;z++)inputs.push({name:`zero-first Z=${z}`,row:mk(seed(S(18,320,2),S(0,z)))});
 const targets=[
 ["timer",mk([data.P0,S(9,15,0),data.W0,S(18,13,1),data.Wr,S(9,15,2),data.Wc,S(0,7,3)],4)],
 ["phase1",mk([data.P1,S(9,5,0),data.W1,S(18,5,1),data.W1r,S(9,5,2),[4]])],
 ["selector-high",mk([data.P1,S(9,5,0),data.W1,S(18,5,1),data.W1r,[10],S(9,5,2),[4]])],
 ["selector-low",mk([data.P1,S(9,5,0),data.W1,S(18,5,1),data.W1r,[15],S(9,5,2),[4]])],
 ["neutral",mk([data.NA0,S(9,5,0),data.NB0,S(18,5,1),data.NC0,S(9,5,2),data.ND0])],
 ["recharge-exit",mk([data.A139,S(18,48,0),data.M139,S(0,50,1),data.S139],2,1)]
 ];
 const shape=r=>JSON.stringify([r.center,r.runs.map(([q,l])=>[q,l.slice(1).some(v=>v!==0n)?l.slice(1).map(String):String(l[0])])]);
 const match=(s,t)=>{
 if(s.center!==t.center||s.runs.length!==t.runs.length)return null;
 const map=[];
 for(let i=0;i<s.runs.length;i++){
 let [q,l]=s.runs[i],[p,k]=t.runs[i];if(q!==p)return null;
 const vs=k.slice(1);const index=vs.findIndex(x=>x===1n);
 if(index<0){if(l[0]!==k[0]||l.slice(1).some(x=>x!==0n))return null;}
 else{const diff=[l[0]-k[0],...l.slice(1)];if(diff.some(x=>x<0n))return null;map[index]=diff.map(String);}
 }
 return map;
 };
 const results=[];
 for(const input of inputs){
 let row=input.row,seen=new Map(),g=0,hits=[],cycle=null,stop="horizon",t=0;
 for(;t<=360;t++){
 const k=shape(row);const old=seen.get(k);
 if(old){cycle={from:old.t,to:t,growth:g-old.g,stock:row.runs.flatMap(([q,l],i)=>l.slice(1).some(x=>x!==0n)?[{q,a:l.slice(1).map(String),d:String(l[0]-old.row.runs[i][1][0])}]:[])};stop="shape-cycle";break;}
 seen.set(k,{row,t,g});
 for(const [name,tr] of targets){const m=match(row,tr);if(m&&t>0)hits.push({name,t,map:m});}
 if(t===360)break;
 try{const z=E.advance(row);if(!z.safe){stop="palindrome";break;}g+=Number(z.grow);row=z.row;}catch(e){stop=String(e);break;}
 }
 results.push({name:input.name,t,g,stop,hits:hits.slice(0,5),hitsCount:hits.length,cycle,runs:row.runs.length,stocks:row.runs.flatMap(([q,l])=>l.slice(1).some(x=>x!==0n)?[{q,l:l.map(String)}]:[])});
 }
 return results;
}
console.log(JSON.stringify(contactScout(affineEngine(),data),null,2));
