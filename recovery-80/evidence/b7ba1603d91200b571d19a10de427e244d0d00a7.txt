
const assert=(p,s)=>{if(!p)throw Error(s)};
const rev=n=>BigInt([...String(n)].reverse().join('')),f=n=>n+rev(n),ten=n=>10n**BigInt(n);
function raw(n){let s=String(n),a=[...s].map(Number),q=[];for(let i=0;i<a.length>>1;i++)q.push(a[i]+a[a.length-1-i]);return{q,c:a.length%2?2*a[a.length>>1]:null,width:a.length}}
function rep(q){let hi=q.map(x=>Math.min(x,9)),lo=q.map(x=>x-Math.min(x,9)).reverse();return BigInt(hi.join('')+lo.join(''))}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(r,h,gp,kind){
 assert(r>=2&&r%2===0&&h>=0&&gp>=1&&gp%2===1,'parameters');
 let a=2*r-1,m=2*(r+h),w=3*r+gp,g=w-a-1,L=2*w+2*m,u=L-a,k=(a-3)/4;
 let Bs='10'.repeat((a-1)/2)+'1',B=BigInt(Bs),A=5n*B,R=ten(m);
 let dh=Array.from({length:m/2},(_,i)=>String(1+(kind*(i+1)+i)%8)).join(''),ds=dh+[...dh].reverse().join(''),c=BigInt(ds)+1n;
 assert(c<R&&rev(c-1n)===c-1n,'inner pal source');
 let N=A*(ten(u)+1n)+c*ten(w)*(R-1n),Y=10n*B*(ten(u)+1n)+ten(w)*(R*R-1n);
 assert(f(N)===Y,'actual rank birth equality');
 let P1h=Bs+'0'.repeat(w-a)+'9'.repeat(m),P1=BigInt(P1h+[...P1h].reverse().join('')),M=10n*P1;
 let Xq=[...Array.from(Bs,b=>11*+b),...Array(g).fill(0),10,8,...Array(m-1).fill(18)],Xa=[...Array.from(Bs,b=>11*+b),...Array(g).fill(9),10,8,...Array(m-1).fill(9)],X=rep(Xq),Xalt=rep(Xa);
 assert(eq(raw(Y),raw(M)),'Pal1 samefold');
 assert(f(X)===f(Y)&&String(X).length===L&&String(N).length===L&&String(Y).length===L+1,'short same-next true widths');
 assert(eq(raw(f(Xalt)),raw(f(X)))&&f(f(Xalt))===f(f(X)),'G shadow common second');
 let H='5500'.repeat(k)+'550'+'45'.repeat((g-1)/2)+'9'+'58'+'63'.repeat((m-2)/2)+'1';
 assert(H.length===w+m,'Pal5 half length');
 let P5=BigInt(H+[...H.slice(0,-1)].reverse().join('')),V=10n*P5,V1=f(V),V2=f(V1),V3=f(V2),N2=f(Y),N3=f(N2);
 assert(String(V).length===L&&String(V1).length===L,'actual F width');
 assert(eq(raw(V1),{q:Xa,c:null,width:L}),'exact F image Xalt folded');
 assert(V2===f(Xalt)&&V3===N3,'common third actual numeric');
 for(let z of [N,Y,N2,N3,M,X,f(X),Xalt,f(Xalt),V,V1,V2,V3])assert(z>0n&&z!==rev(z),'all relevant actual and virtual roots nonpal');
 return {r,h,gp,m,a,w,L,Nwidth:String(N).length,Ywidth:String(Y).length,Vwidth:String(V).length,aliasWidth:String(X).length,commonWidth:String(V3).length,half:H.length,rootPrefix:Bs.slice(0,12)}
}
const cases=[[2,0,1,0],[2,1,3,1],[4,0,1,2],[4,3,7,3],[8,2,1,4],[10,4,9,5],[20,8,17,6],[50,7,21,7]];
console.log(JSON.stringify(cases.map(x=>check(...x))));
