const ten=k=>10n**BigInt(k),len=x=>String(x<0n?-x:x).length,rv=x=>BigInt(String(x).split("").reverse().join("")),ck=(p,s)=>{if(!p)throw Error(s)};
function norm(c,d){while(d>0&&c.every(x=>x%10n===0n)){c=c.map(x=>x/10n);d--}return {c,d}}
function eq(a,b){let d=Math.max(a.d,b.d);return a.c.every((x,i)=>x*ten(d-a.d)===b.c[i]*ten(d-b.d))}
function rep(x,e){return e>=0?{n:x*ten(e),d:0}:{n:x,d:-e}}
function plus(x,y){let d=Math.max(x.d,y.d);return {n:x.n*ten(d-x.d)+y.n*ten(d-y.d),d}}
function reverse(P){let [C,B,A]=P.c,cneg=C<0n,b=B-(cneg?1n:0n),bneg=b<0n,E=A-(bneg?1n:0n);ck(E>0n,"leading");
 let w=len(E),M=ten(w);
 function block(x){let neg=x<0n,z=neg?-x-1n:x,v=rep(rv(z),w-len(z));return neg?[plus({n:M,d:0},{n:-v.n,d:v.d}),-M]:[v,0n]}
 let [r0,k0]=block(C),[r1,k1]=block(b),x0={n:k1+rv(E),d:0},x1=plus(r1,{n:k0,d:0}),x2=r0,d=Math.max(x0.d,x1.d,x2.d);
 return norm([x0.n*ten(d-x0.d),x1.n*ten(d-x1.d),x2.n*ten(d-x2.d)],d)
}
function next(P,R){let d=Math.max(P.d,R.d);return norm(P.c.map((x,i)=>x*ten(d-P.d)+R.c[i]*ten(d-R.d)),d)}
function bound(P){return Math.max(P.d+1,...P.c.map(len))+3}
function val(P,p){let Q=ten(p),n=P.c[0]+P.c[1]*Q+P.c[2]*Q*Q;ck(n%ten(P.d)===0n,"integer");return n/ten(P.d)}
function ser(P){return {c:P.c.map(String),d:P.d}}
let log=[],hits=[],checks=0,unknown=0,unsafe=0,maxT=0;
for(let h=1;h<=9;h++)for(let a=0;a<=9;a++){let A=BigInt(h+a+1),B=BigInt(9-2*a),C=BigInt(h+a-10),P=norm([C,B,A],0),target=norm([C,10n*B,100n*A],0),hist=[P],safe=true,reason="",minP=10,t=0;
 while(true){let R=reverse(P);minP=Math.max(minP,bound(P),bound(R));ck(P.c[0]%ten(P.d)===0n,"c0 integer");if(eq(P,R)){safe=false;unsafe++;reason="pal";break}if(t>0&&eq(P,target)){hits.push({h,a,t,minP});reason="hit";break}if(P.c[2]>100n*A*ten(P.d)){let d=Math.max(P.d,target.d),dif=P.c.map((x,i)=>x*ten(d-P.d)-target.c[i]*ten(d-target.d));ck(dif[2]>0n,"leading cross");let sum=(dif[0]<0n?-dif[0]:dif[0])+(dif[1]<0n?-dif[1]:dif[1])+1n;minP=Math.max(minP,len(sum)+1);ck(ten(minP)>sum,"dominance");reason="cross";break}if(t>=100){unknown++;reason="cap";break}P=next(P,R);hist.push(P);t++}
 maxT=Math.max(maxT,t);let p=minP+3,n=val(hist[0],p),Q=ten(p),pa=(ten(p-1)-1n)*2n/9n,D=10n*pa+BigInt(a),N=BigInt(h)*Q*Q+(Q-1n-D)*Q+D;ck(N+rv(N)===n,"actual source encoding");let Q1=10n*Q,pa1=(ten(p)-1n)*2n/9n,D1=10n*pa1+BigInt(a),N1=BigInt(h)*Q1*Q1+(Q1-1n-D1)*Q1+D1;ck(N1+rv(N1)===val(target,p),"actual target encoding");for(let i=0;i<hist.length;i++){ck(n===val(hist[i],p),"literal recurrence");let R=reverse(hist[i]);ck(rv(n)===val(R,p),"literal reverse");if(i<hist.length-1)ck(n!==rv(n),"safe precontact");n+=rv(n);checks++}
 log.push({h,a,t,minP,reason,final:ser(P),...(reason==="hit"?{hist:hist.map(ser)}:{})})}
console.log(JSON.stringify({hits,checks,unknown,unsafe,maxT,reasons:log.reduce((a,x)=>(a[x.reason]=(a[x.reason]??0)+1,a),{}),log}));
