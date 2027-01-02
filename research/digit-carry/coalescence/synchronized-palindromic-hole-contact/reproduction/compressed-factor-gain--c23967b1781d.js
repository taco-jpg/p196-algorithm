// Constructive signed residue pairs. No unbounded search.
const rev=n=>BigInt([...String(n)].reverse().join(""));
const mod=(x,m)=>((x%m)+m)%m;
function construct(s){
 const Q=10n**BigInt(s),R=Q*Q,C=R+1n,P=4*s;
 const T=s%2?Q+6n*C:Q,c=s%2?2:50,J=(T-BigInt(c)*(1n+Q))/99n;
 if(T-BigInt(c)*(1n+Q)!==99n*J)throw Error("nonintegral coefficient");
 let residues=[];
 function add(r,e){if(e<0){r+=2*s;e=-e}for(let i=0;i<e;i++)residues.push(((r%P)+P)%P)}
 add(0,c);
 let a=J<0n?-J:J,j=0,sgn=J<0n?-1:1;
 while(a){let d=Number(a%10n)*sgn,r=s-j-1;add(r,10*d);add(r+1,-d);a/=10n;j++}
 let qs=[],last=0;for(let r of residues){let x=last+6*s;x+=((r-x)%P+P)%P;qs.push(x);last=x}
 let W=2*last+7*s;W+=((2*s-W)%P+P)%P;
 let starts=qs.concat(qs.map(q=>W-s-q).reverse());let S=starts.reduce((z,q)=>z+10n**BigInt(q),0n),X=10n**BigInt(W)-1n;
 if(mod(S,C)!==Q)throw Error("bad constructed residue");
 let N=(Q+1n)*(X-(Q-1n)*S),N1=N+rev(N),N2=N1+rev(N1);
 if(N%(R-1n)||N%(R*R-1n)===0n||N1%(R*R-1n)||N2%(R*R-1n)===0n||N===rev(N)||N1===rev(N1)||N2===rev(N2)||N1!==11n*Q*X-11n*(R-1n)*S||N2!==11n*(Q+9n)*X-110n*(R-1n)*S)throw Error("actual gain/loss check failed");
 return {s,pairs:qs.length,width:W,bound:50+99*(2*s+1),gain:true,immediateLoss:true,safe:true};
}
for(let s=2;s<=9;s++)console.log(construct(s));
