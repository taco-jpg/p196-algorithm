function future33Search(leftRows,u,v,x,options={}) {
 const N=19**4,T=128,checks=[];
 const eq=(a,b)=>a.length>=b.length&&b.every((y,i)=>a[i]===y);
 function norm(q,c){const ds=[];for(const y of q){ds.push((y+c)%10);c=Math.floor((y+c)/10);}return{ds,c};}
 const C={};for(let t=33;t<=52;t++){const r=leftRows[t%8],cut=Math.floor((t+3)/4),rev=r.slice().reverse(),hi=j=>norm(r.slice(j%20).reverse(),norm(rev.concat(rev),0).c).c;C[t]={lo:norm(r.slice(0,cut%20),norm(r.concat(r),0).c).c,border:(r[(cut+19)%20]+hi(cut+20))%10};}
 function step(t,q,c){const lo=norm(q,C[t].lo).ds,hi=norm(q.slice().reverse(),c).ds.reverse(),out=lo.map((y,i)=>y+(t%2?hi[i]:i?hi[i-1]:C[t].border));return t%4===0?out.slice(1):out;}
 function cut(q,c,j){if(j>q.length)throw Error("cut outside finite prefix");return norm(q.slice(j).reverse(),c).c;}
 function pack(q){let n=0;for(let i=q.length-1;i>=0;i--)n=19*n+q[i];return n;}
 function unpack(n,len){const q=[];for(let i=0;i<len;i++){q.push(n%19);n=Math.floor(n/19);}if(n)throw Error("packing overflow");return q;}
 const tails=[
 {v:0,c:0,h:0,q35:[6,4,6],q36:[13,8,12],q37:[12,11],h36:1},
 {v:0,c:0,h:1,q35:[6,4,8],q36:[13,8,16],q37:[12,15],h36:1},
 {v:1,c:1,h:0,q35:[6,8,11],q36:[13,17,3],q37:[12,11],h36:0},
 {v:1,c:1,h:1,q35:[6,8,13],q36:[13,17,7],q37:[12,15],h36:0},
 {v:1,c:0,h:0,q35:[6,8,16],q36:[13,17,12],q37:[12,11],h36:1}];
 function arm33(a){if(v===0){if((x===10*u+1&&a===1)||(x===10*u+6&&a===0))return 0;if((x===10*u+2&&a===1)||(x===10*u+7&&a===0))return 1;}
 if(v===1){if((x===10*u+2&&a===0)||(x===10*u+6&&a===1))return 2;if((x===10*u+3&&a===0)||(x===10*u+7&&a===1))return 3;if(u===0&&((x===4&&a===1)||(x===9&&a===0)))return 4;}return -1;}
 function gate(t,qs,cs,tag){
 const hc=(j,k)=>cut(qs[j],cs[j],k),arm=tag%8,param=Math.floor(tag/8);
 if(t===33){const a=hc(0,3),a33=arm33(a),s=tails[a33];if(!s||hc(0,2)!==u||(u===1&&v===1&&x===16))return -1;
 if(!eq(qs[1],[1,3+9*u+4*v,x%10+(x+a)%10])||hc(2,2)!==v||hc(2,3)!==s.c||hc(3,2)!==s.h36||!eq(qs[2],s.q35)||!eq(qs[3],s.q36)||!eq(qs[4],s.q37))return -1;return a33;}
 if(t===37){const s=tails[arm],u37=hc(0,2),xx=qs[0][2],a=hc(0,3),b=hc(1,3),c=hc(2,3);if(u37!==s.h||hc(2,2)!==1||!eq(qs[1],[6,3+9*u37,(xx+1)%10+(xx+a)%10]))return -1;
 let uu=-1;if(((xx===10*u37+3&&a===1)||(xx===10*u37+8&&a===0))&&eq(qs[2],[10,9,11])&&eq(qs[3],[2,0,3+c])&&eq(qs[4],[2,3+c]))uu=0;
 if(u37===0&&(xx===4||xx===9)&&a===0&&b===1&&eq(qs[2],[10,9,13])&&eq(qs[3],[2,0,7+c])&&eq(qs[4],[2,7+c]))uu=1;
 if(uu<0||(uu===1&&c===1))return -1;return arm+8*(uu+2*c);}
 if(t===41){const uu=param%2,w=Math.floor(param/2),xx=qs[0][2],a=hc(0,3),b=hc(1,3),c=hc(2,3);if(hc(0,2)!==uu||hc(2,2)!==w||!eq(qs[0],[2,3+4*uu+w,xx])||!eq(qs[1],[4,6+9*uu+2*w,xx%10+(xx+a)%10]))return -1;
 let r=-1;if(w===0&&c===0&&((xx===10*uu&&a===0)||(uu===1&&b===1&&a===1&&(xx===9||xx===14)))&&eq(qs[2],[11,10,6])&&eq(qs[3],[3,1,13])&&eq(qs[4],[4,5]))r=0;
 if(w===0&&c===0&&((xx===10*uu&&a===1)||(xx===10*uu+5&&a===0))&&eq(qs[2],[11,10,7])&&eq(qs[3],[3,1,15])&&eq(qs[4],[4,7]))r=1;
 if(uu===0&&w===1&&((xx===1+2*c&&a===0)||(xx===5+2*c&&a===1))&&eq(qs[2],[11,12,10+4*c])&&eq(qs[3],[3,6,1+9*c])&&eq(qs[4],[9,7]))r=1;
 if(r<0||eq(qs[4],[9,7,4]))return -1;return arm+8*(w+2*r);}
 if(t===45){const j=param%2,r=Math.floor(param/2),xx=qs[0][2],a=hc(0,3),b=hc(1,3),c=hc(2,3),y=xx+10*j;if(hc(0,2)!==1-j||hc(2,2)!==r||!eq(qs[0],[4+5*j,5+2*r,xx])||!eq(qs[1],[9,11+4*r,xx%10+(xx+a)%10])||eq(qs[0],[9,7,4]))return -1;
 let p=-1;if(j===0&&r===0&&c===1&&(((xx===9||xx===14)&&a===1&&b===1)||(xx===10&&a===0))&&eq(qs[2],[13,1,2])&&eq(qs[3],[7,3,5])&&eq(qs[4],[10,8]))p=0;
 if(j===0&&r===0&&c===0&&((xx===12&&a===1)||(xx===17&&a===0))&&eq(qs[2],[13,1,7])&&eq(qs[3],[7,3,14])&&eq(qs[4],[10,8]))p=0;
 if(r===1&&c===1&&((y===13&&a===0)||(y===17&&a===1))&&eq(qs[2],[13,5,12])&&eq(qs[3],[7,12,5])&&eq(qs[4],[10,8]))p=0;
 if(r===1&&c===1&&((y===11&&a===1)||(y===16&&a===0))&&eq(qs[2],[13,5,9])&&eq(qs[3],[7,12,9])&&eq(qs[4],[10,3]))p=1;
 if(r===1&&c===0&&((y===12&&a===0)||(y===16&&a===1))&&eq(qs[2],[13,5,10])&&eq(qs[3],[7,12,0])&&eq(qs[4],[10,3]))p=1;
 if(r===1&&c===1&&((y===14&&a===0)||(y===18&&a===1))&&eq(qs[2],[13,5,14])&&eq(qs[3],[7,12,9])&&eq(qs[4],[10,3]))p=1;
 if(p<0||![6,7,8,9].includes(qs[4][2])||(p===1&&qs[4][2]!==9))return -1;return arm+8*p;}
 if(t===49){const p=param,xx=qs[0][2],a=hc(0,3),b=hc(1,3),c=hc(2,3);if(hc(0,2)!==p||hc(2,2)!==1||!eq(qs[0],[10,8-5*p,xx])||!eq(qs[1],[0,17-9*p,xx%10+(xx+a)%10]))return -1;
 let h=-1;if(c===0&&((xx===10*p+1&&a===1)||(xx===10*p+6&&a===0))&&eq(qs[2],[6,8,11])&&eq(qs[3],[13,17,2])&&eq(qs[4],[12,10]))h=0;
 if(c===1&&((xx===10*p+3&&a===1)||(xx===10*p+8&&a===0))&&eq(qs[2],[6,8,15])&&eq(qs[3],[13,17,11])&&eq(qs[4],[12,10]))h=0;
 if(c===0&&((xx===10*p+2&&a===1)||(xx===10*p+7&&a===0))&&eq(qs[2],[6,8,13])&&eq(qs[3],[13,17,6])&&eq(qs[4],[12,14]))h=1;
 if(c===1&&((p===0&&xx===9&&a===0)||(p===1&&(xx===9||xx===14)&&a===1&&b===0))&&eq(qs[2],[6,8,17])&&eq(qs[3],[13,17,15])&&eq(qs[4],[12,14]))h=1;
 if(h<0)return -1;return arm+8*(p+2*h);}
 throw Error("unknown phase");
 }
 let states=new Map();for(let n=0;n<N;n++)states.set(pack([10,1+4*u+2*v,x,...unpack(n,4)])*T,n);
 const levels=[];let len=7;
 for(let t=33;t<=49;t+=4){const next=new Map();let inputs=0,passing=0;
 for(const[key,witness]of states){const tag=key%T,q=unpack(Math.floor(key/T),len);for(let bits=0;bits<16;bits++){inputs++;const qs=[q],cs=[];for(let j=0;j<4;j++){const c=(bits>>j)&1;cs.push(c);qs.push(step(t+j,qs[j],c));}
 const nt=gate(t,qs,cs,tag);if(nt<0)continue;passing++;const k=pack(qs[4])*T+nt;if(!next.has(k))next.set(k,witness+N*bits*2**(t-33));}}
 states=next;len--;levels.push({from:t,to:t+4,inputs,passing,distinct:states.size});if(states.size===0)break;
 }
 const terminal=[];for(const[key,witness]of states){const tag=key%T,seed=witness%N,bits=Math.floor(witness/N),qs=[[10,1+4*u+2*v,x,...unpack(seed,4)]],cs=[];for(let j=0;j<20;j++){const c=Math.floor(bits/2**j)%2;cs.push(c);qs.push(step(33+j,qs[j],c));}
 for(let b=0;b<5;b++){const tg=gate(33+4*b,qs.slice(4*b,4*b+5),cs.slice(4*b,4*b+4),b===0?0:checks[b-1]);checks[b]=tg;if(tg<0)throw Error("retained witness gate");}
 if(checks[4]!==tag||!eq(qs[20],unpack(Math.floor(key/T),len)))throw Error("witness identity");
 terminal.push({row:unpack(Math.floor(key/T),len),tag,arm:tag%8,phase49_cut2:Math.floor(tag/8)%2,phase53_cut2:Math.floor(tag/16),seed,carry_bits:bits,initial:qs[0],inlets:cs,rows:qs,cuts:qs.slice(0,20).map((q,j)=>({phase:33+j,cut2:cut(q,cs[j],2),cut3:cut(q,cs[j],3)}))});}
 return{schema:"P196_THIRD8_PHASE33_TO53_CORRELATED_FINITE_DIAGNOSTIC_V1",status:"COMPUTATIONAL_ONLY",initial_prefix:[10,1+4*u+2*v,x],u,v,x,width:7,initial_rows:N,boundary_inlets:20,levels,terminal,qualification:"Finite left-prefix relaxation. Every initial four free coefficients and every independent binary boundary inlet is retained; merges preserve the exact row and future-relevant carry tag. Complete accepted33/37/41/45/49 profile restrictions, low49-six exclusion, nine-seven-four exclusion and same physical cut joins are imposed. Witnesses are finite prefix paths, not full capsB trajectories or a P196 counterexample."};
}
