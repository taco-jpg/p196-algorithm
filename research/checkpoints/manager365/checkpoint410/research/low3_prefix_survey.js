function residualPrefixSurvey(){
 const values=[1,2,3,4,7,8,9,10,11,12,13,16,17,18],counts={},samples={},profiles={};
 const carryLow=q=>{const c=[0];for(const a of q)c.push(Math.floor((a+c.at(-1))/10));return c;};
 const high=(q,last)=>{const c=Array(q.length+1);c[q.length]=last;for(let j=q.length-1;j>=0;j--)c[j]=Math.floor((q[j]+c[j+1])/10);return c;};
 const flat=(q,l,h)=>q.map((a,j)=>(a+l[j])%10+(a+h[j+1])%10);
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 let tested=0,endpoint=0,guarded=0;
 for(const a of values){counts[a]={endpoint:0,guarded:0};profiles[a]=new Set();
 for(let bits=0;bits<2048;bits++){
 tested++;const b=Array.from({length:11},(_,j)=>(bits>>j)&1),[an,un,vn,xn,yn,sn,pn,rn,qn,bn,cn]=b;
 const ah=Math.floor((a+an)/10),u=a%10+(3+ah)%10,uh=Math.floor((u+un)/10),v=(u+1)%10+(11+uh)%10;
 if(v<3||v>9||Math.floor((v+vn)/10)!==0)continue;
 const x=2*v+vn,xh=Math.floor((x+xn)/10),y=(x+1)%10+(x+xn)%10,yh=Math.floor((y+yn)/10);
 const s2=15+2*xh+yh,s3=(y+1)%10+(y+yn)%10,sh=Math.floor((s3+sn)/10);
 if(![7,8,9,16,17,18].includes(s2))continue;
 const p2=s2+7+Math.floor((s2+sh)/10)-10*Math.floor(s2/10),p3=(s3+Math.floor(s2/10))%10+(s2+sh)%10;
 if(p2<14||p2>17)continue;
 const P=[2,9,p2,p3],pl=carryLow(P),ph=high(P,pn);
 if(ph[0]!==0||ph[1]!==1||ph[2]!==1||pl[2]!==0)continue;
 const R=flat(P,pl,ph),rl=carryLow(R),rh=high(R,rn);
 if(R[0]!==5||R[1]!==9||R[2]<9||rh[0]!==0||rh[1]!==1||rh[2]!==1||rl[2]!==0)continue;
 const Q=flat(R,rl,rh),ql=carryLow(Q),qh=high(Q,qn);
 if(Q[0]!==11||Q[1]!==9||Q[2]>11||Q[2]===3||Q[2]===8||qh[0]!==1||ql[2]!==1)continue;
 if(p2===15&&ph[3]+rh[3]>1)continue;
 if(p2===17)continue;
 const B=[2,(Q[1]+ql[1])%10+(Q[0]+qh[1])%10,(Q[2]+ql[2])%10+(Q[1]+qh[2])%10,(Q[3]+ql[3])%10+(Q[2]+qh[3])%10];
 const bl=carryLow(B),bh=high(B,bn);if(bh[0]!==0)continue;
 const C=flat(B,bl,bh),cl=carryLow(C),ch=high(C,cn);
 endpoint++;counts[a].endpoint++;
 if(!B.every((z,j)=>guard(z,bl[j]+bh[j+1],cl[j]+ch[j+1])))continue;
 guarded++;counts[a].guarded++;
 profiles[a].add(JSON.stringify({S:[s2,s3],P:P.slice(2),R:R.slice(2),Q:Q.slice(2),B:B.slice(2)}));
 if(!samples[a])samples[a]={A3:a,bits:b,U3:u,V3:v,X3:x,Y3:y,S:[s2,s3],P,R,Q,B,C,bl,bh,cl,ch};
 }}
 return{schema:"ACTUAL_LOW3_PREFIX_NECESSARY_SCALAR_SURVEY_V1",tested,endpoint,guarded,counts,samples,profile_counts:Object.fromEntries(Object.entries(profiles).map(([a,s])=>[a,s.size])),scope:"Necessary four-column scalar constraints from actual C12/ReturnRows and full DoubleLowGuard. Surviving tuples are not physical rows, actual orbits, or existence witnesses. Empty modes are candidate implications only until Lean formalization.",execution:{native:0,lean:0,provider:0}};
}