((input) => {
"use strict";
if(input.schema!==1||input.badFive.length!==5||input.support71.length!==71)throw Error("Frozen scope");
const D=n=>Math.floor(n/10),M=n=>n%10,key=x=>x.join(",");
function low(p){const a=[0];for(const n of p)a.push(D(n+a[a.length-1]));return a;}
function high(p,b){const a=Array(p.length+1);a[p.length]=b;for(let i=p.length-1;i>=0;i--)a[i]=D(p[i]+a[i+1]);return a;}
function step(p,b,g){const l=low(p),h=high(p,b);return p.map((v,i)=>M(v+l[i])+(g?(i===0?1:M(p[i-1]+h[i])):M(v+h[i+1])));}
const eq=(a,b)=>key(a)===key(b),badOne=new Set(input.badFive.slice(1).map(key));
const oneTest=(t,w)=>eq(t,[8,8,7])?w>=5:eq(t,[8,9,4])?w<=12:eq(t,[8,16,14])?w>=4:eq(t,[9,9,6])?w<=15:true;
const twoTest=(t,w)=>!eq(t,[0,9,9])||w===9||w>=15;
const futureTest=(t,w)=>eq(t,[0,9,9])?w>=10&&w<=12:eq(t,[8,8,7])?w<=4:eq(t,[8,9,4])?w>=15:eq(t,[8,16,14])?w<=1:eq(t,[9,9,6])?w>=17:true;
const rows=[],counts={one_outer:0,one_guard:0,one_leaf:0,two_outer:0,two_guard:0,two_leaf:0,future:0,small_future:0,port_projection_checks:0},violations=[];
for(let x=0;x<19;x++){
 let checked=0;
 for(let y=0;y<19;y++)for(let z=0;z<19;z++)for(let a=0;a<2;a++){
  counts.one_outer++;const p9=[10,6,9,1,17,10,x,y,z],u9=step(p9,a,true),t=u9.slice(6,9);
  if(!badOne.has(key(t)))continue;counts.one_guard++;
  for(let w=0;w<19;w++)for(let aa=0;aa<2;aa++){
   if(D(w+aa)!==a)continue;counts.one_leaf++;checked++;
   const u10=step([...p9,w],aa,true);if(!eq(u10.slice(0,9),u9))throw Error("One head projection");
   counts.port_projection_checks++;
   if(!oneTest(t,u10[9]))violations.push({kind:"one",x,y,z,w,a,aa,u10});
  }
 }
 rows.push({kind:"one",x,matching_leaves:checked,all_true:!violations.some(v=>v.kind==="one"&&v.x===x)});
}
for(let i=0;i<2;i++)for(let x=0;x<19;x++){
 let checked=0;
 for(let y=0;y<19;y++)for(let z=0;z<19;z++)for(let a=0;a<2;a++)for(let b=0;b<2;b++){
  counts.two_outer++;const p9=[9,16,11,9,7,i===0?3:12,x,y,z],q9=step(p9,a,true),u9=step(q9,b,true),t=u9.slice(6,9);
  if(!eq(t,[0,9,9]))continue;counts.two_guard++;
  for(let w=0;w<19;w++)for(let aa=0;aa<2;aa++){
   if(D(w+aa)!==a)continue;const q10=step([...p9,w],aa,true);
   if(!eq(q10.slice(0,9),q9))throw Error("Two first head projection");
   for(let bb=0;bb<2;bb++){
    if(D(q10[9]+bb)!==b)continue;counts.two_leaf++;checked++;
    const u10=step(q10,bb,true);if(!eq(u10.slice(0,9),u9))throw Error("Two second head projection");
    counts.port_projection_checks++;
    if(!twoTest(t,u10[9]))violations.push({kind:"two",i,x,y,z,w,a,b,aa,bb,u10});
   }
  }
 }
 rows.push({kind:"two",i,x,matching_leaves:checked,all_true:!violations.some(v=>v.kind==="two"&&v.i===i&&v.x===x)});
}
for(const t of input.badFive){
 let checked=0;
 for(let w=0;w<19;w++)for(let mask=0;mask<64;mask++){
  counts.future++;let p=[1,7,15,10,9,9,...t,w];
  for(let i=0;i<6;i++)p=step(p,(mask>>i)&1,i===3);
  if(!p.every(x=>x<=9))continue;counts.small_future++;checked++;
  if(!futureTest(t,w))violations.push({kind:"future",t,w,mask,terminal:p});
 }
 rows.push({kind:"future",triple:t,matching_leaves:checked,all_true:!violations.some(v=>v.kind==="future"&&eq(v.t,t))});
}
const expected=input.prior76.filter(t=>!input.badFive.some(b=>eq(t,b)));
if(JSON.stringify(expected)!==JSON.stringify(input.support71))throw Error("Literal71 filter");
return{schema:1,status:violations.length===0?"PASS_COMPUTATIONAL_MIRROR_ONLY_NOT_LEAN_ACCEPTANCE":"FAIL_COMPUTATIONAL_MIRROR",source_bindings:input.sources,certificate_rows:rows,counts,violations,conditional_guard_semantics:"Exactly the closed Bool row predicates in the frozen source; no current-prefix, global-clock, Q-prefix or predecessor filter is added.",Lean_compilation:false,checker:false,provider_acquisition:false,ref_action:false};
})
